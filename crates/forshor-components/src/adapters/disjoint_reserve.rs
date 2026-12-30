//! Disjoint reserve allocator (`DisjointReserve<M: ModMulSlot>`) behind `ModMulSlot`.
//!
//! Enforces that the reserve register set is non-empty, internally duplicate-free,
//! and disjoint from the active registers across every step (`guard::active_reserve_disjoint`),
//! and charges `|reserve|` (+4 at the reference geometry) unconditionally in live qubits
//! (`ΔQ = |reserve|`, `ΔT = 0`, `Δε = 0`).
#![forbid(unsafe_code)]

use crate::modmul_slot::{ModMulEvalOutput, ModMulEvalRequest, ModMulSlot};
use forshor_schema::geometry::OrderFindingGeometry;
use forshor_schema::{Refusal, RefusalClass};

/// Validated disjoint active + reserve register layout.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegisterSet {
    pub active: Vec<u64>,
    pub reserve: Vec<u64>,
}

impl RegisterSet {
    pub fn reserve_width(&self) -> u64 {
        self.reserve.len() as u64
    }
}

/// Generic adapter wrapping any `M: ModMulSlot` with a disjoint reserve register set.
#[derive(Clone, Debug)]
pub struct DisjointReserve<M: ModMulSlot> {
    pub inner: M,
    pub active_registers: Vec<u64>,
    pub reserve_registers: Vec<u64>,
    /// Other steps' register IDs that must not alias the reserve.
    pub other_step_registers: Vec<u64>,
    /// True if a caller attempts to reuse a reserve wire before it is released.
    pub reused_before_release: bool,
}

impl<M: ModMulSlot> DisjointReserve<M> {
    /// Reference 4-qubit disjoint reserve (`active = [1, 2]`, `reserve = [3, 4, 5, 6]`).
    pub fn with_reference_reserve(inner: M) -> Self {
        Self {
            inner,
            active_registers: vec![1, 2],
            reserve_registers: vec![3, 4, 5, 6],
            other_step_registers: Vec::new(),
            reused_before_release: false,
        }
    }

    pub fn new(inner: M, active_registers: Vec<u64>, reserve_registers: Vec<u64>) -> Self {
        Self {
            inner,
            active_registers,
            reserve_registers,
            other_step_registers: Vec::new(),
            reused_before_release: false,
        }
    }

    /// Validate and return the disjoint `RegisterSet` at `geom`.
    /// Also consumed by `TrimAdapter` (Task 6) when an aliased window slice allocates from the reserve.
    pub fn reserve(&self, _geom: &OrderFindingGeometry) -> Result<RegisterSet, Refusal> {
        if self.reused_before_release {
            return Err(Refusal::new(
                "reserve_reused_before_release",
                RefusalClass::Rejection,
                "rule: a reserve register was reused before the prior step released it. Fix: release the reserve register before allocating it to another step",
            ));
        }
        if !guard::active_reserve_disjoint(&self.active_registers, &self.reserve_registers) {
            return Err(Refusal::new(
                "reserve_register_alias",
                RefusalClass::Rejection,
                "rule: the reserve register set is empty or aliases an active target register. Fix: give `reserve` distinct register IDs disjoint from `active`",
            ));
        }
        if !self.other_step_registers.is_empty()
            && !guard::active_reserve_disjoint(&self.other_step_registers, &self.reserve_registers)
        {
            return Err(Refusal::new(
                "reserve_register_alias",
                RefusalClass::Rejection,
                "rule: the reserve register set aliases a register held by another step. Fix: choose reserve register IDs disjoint from every step's active registers",
            ));
        }
        Ok(RegisterSet {
            active: self.active_registers.clone(),
            reserve: self.reserve_registers.clone(),
        })
    }
}

impl<M: ModMulSlot> ModMulSlot for DisjointReserve<M> {
    fn slot_id(&self) -> &'static str {
        "modmul_disjoint_reserve"
    }

    fn supports_variant(&self, variant: forshor_schema::IpModMulVariant) -> bool {
        self.inner.supports_variant(variant)
    }

    fn evaluate_modmul(&self, req: &ModMulEvalRequest) -> Result<ModMulEvalOutput, Refusal> {
        let n_u32 = u32::try_from(req.spec.operand_width_n).map_err(|_| {
            Refusal::new(
                "E:ip-modmul-width-range",
                RefusalClass::Rejection,
                "operand_width_n out of u32 range",
            )
        })?;
        let geom = OrderFindingGeometry::for_n(n_u32).map_err(|e| {
            Refusal::new(e.code(), RefusalClass::Rejection, e.to_string())
        })?;
        let reg_set = self.reserve(&geom)?;
        if !guard::active_reserve_disjoint(&req.spec.ext_reg.active, &req.spec.ext_reg.reserve) {
            return Err(Refusal::new(
                "reserve_register_alias",
                RefusalClass::Rejection,
                "rule: request ExtReg.reserve is empty or aliases ExtReg.active",
            ));
        }
        let mut out = self.inner.evaluate_modmul(req)?;
        let delta_q = reg_set.reserve_width();
        // Reserve qubits are ALWAYS added to live_q and disjoint_q (+4 at reference geometry),
        // ΔT = 0, Δε = 0.
        out.live_q = out.live_q.checked_add(delta_q).ok_or_else(|| {
            Refusal::new(
                "E:cost-qubit-invariant",
                RefusalClass::Limit,
                "live_q overflow adding disjoint reserve",
            )
        })?;
        out.disjoint_q = out.disjoint_q.checked_add(delta_q).ok_or_else(|| {
            Refusal::new(
                "E:cost-qubit-invariant",
                RefusalClass::Limit,
                "disjoint_q overflow adding disjoint reserve",
            )
        })?;
        out.cert.ty.cost.live_q = out.live_q;
        out.cert.ty.cost.disjoint_q = out.disjoint_q;
        out.cert.ty.cost.forward_extent_q = out.live_q;
        out.cert.ty.ancilla.clean_peak = out
            .cert
            .ty
            .ancilla
            .clean_peak
            .checked_add(delta_q)
            .ok_or_else(|| {
                Refusal::new(
                    "E:cost-qubit-invariant",
                    RefusalClass::Limit,
                    "clean_peak overflow adding disjoint reserve",
                )
            })?;
        out.cert.ty.ancilla.clean_disjoint = out.cert.ty.ancilla.clean_peak;
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::{
        AncillaDiscipline, AssuranceCert, AssuranceGrade, ContextAlgebra, CostAlgebra, CostBasis,
        ErrorChannel, ExactRat, ExtReg, IpModMulSpec, IpModMulVariant, MetricBasis, MetricBasisVec,
        PhaseVerifierKind, RegisterEncoding, RegisterPin, RegisterSig, SubroutineCert, SubroutineTy,
        WirePolarity, IP_MODMUL_SCHEMA,
    };

    struct StubModMul;

    impl ModMulSlot for StubModMul {
        fn slot_id(&self) -> &'static str {
            "stub_modmul"
        }

        fn supports_variant(&self, _v: IpModMulVariant) -> bool {
            true
        }

        fn evaluate_modmul(&self, req: &ModMulEvalRequest) -> Result<ModMulEvalOutput, Refusal> {
            let n = req.spec.operand_width_n;
            let live_q = 2 * n;
            let ty = SubroutineTy {
                domain: RegisterSig {
                    pins: vec![RegisterPin {
                        name: "x".into(),
                        encoding: RegisterEncoding::CanonicalMod { modulus_bits: n },
                        width: n,
                        polarity: WirePolarity::InPlace,
                    }],
                },
                codomain: RegisterSig {
                    pins: vec![RegisterPin {
                        name: "x_out".into(),
                        encoding: RegisterEncoding::CanonicalMod { modulus_bits: n },
                        width: n,
                        polarity: WirePolarity::InPlace,
                    }],
                },
                context: ContextAlgebra {
                    supports_coherent_control: true,
                    global_phase_exact: true,
                    supports_adjoint: true,
                    uses_midcircuit_mx: false,
                    phase_verifier: PhaseVerifierKind::None,
                },
                ancilla: AncillaDiscipline {
                    clean_peak: n,
                    clean_disjoint: n,
                    dirty_borrowed: 0,
                    catalytic_resident: 0,
                    measured_scratch: 0,
                    restoration_verified: true,
                },
                error: ErrorChannel::exact_zero(),
                cost: CostAlgebra {
                    and_pairs: 100,
                    toffoli_ccx: 0,
                    t_single: 0,
                    rotations: 0,
                    t_rot_num: "0".into(),
                    t_rot_den: "1".into(),
                    clifford_1q: 0,
                    clifford_2q: 200,
                    meas_mx: 0,
                    live_q,
                    disjoint_q: live_q,
                    forward_extent_q: live_q,
                    c_post: "UNPRICED".into(),
                    bases: MetricBasisVec {
                        t_arith: MetricBasis::Basis(CostBasis::Exact),
                        t_rot: MetricBasis::Unpriced,
                        live_q: MetricBasis::Basis(CostBasis::Exact),
                        disjoint_q: MetricBasis::Basis(CostBasis::Exact),
                        clifford_2q: MetricBasis::Basis(CostBasis::Exact),
                        err: MetricBasis::Basis(CostBasis::Exact),
                        p_keep: MetricBasis::Basis(CostBasis::Exact),
                        c_post: MetricBasis::Unpriced,
                    },
                },
                cert: AssuranceCert {
                    grade: AssuranceGrade::S4,
                    ceiling: AssuranceGrade::S4,
                    used_fallback: false,
                    kernel_crate: "stub".into(),
                    binding_sha256: "0".repeat(64),
                },
            };
            Ok(ModMulEvalOutput {
                provider_id: "stub".into(),
                variant: req.spec.variant,
                width_bits: n,
                live_q,
                disjoint_q: live_q,
                and_pairs: 100,
                toffoli_ccx: 0,
                rotations: 0,
                effective_error: ExactRat::zero(),
                cert: SubroutineCert {
                    schema: crate::SUBROUTINE_CERT_SCHEMA.into(),
                    provider_id: "stub".into(),
                    implementation_rev: "v1".into(),
                    variant: "dialog_exact".into(),
                    ty,
                    plan_sha256: "1".repeat(64),
                    notes: vec![],
                },
                tree: None,
            })
        }
    }

    fn base_req() -> ModMulEvalRequest {
        ModMulEvalRequest {
            spec: IpModMulSpec {
                schema: IP_MODMUL_SCHEMA.into(),
                variant: IpModMulVariant::DialogExact,
                operand_width_n: 2048,
                ext_reg: ExtReg {
                    active: vec![1, 2],
                    reserve: vec![3, 4, 5, 6],
                },
                error_budget: ExactRat::zero(),
                under_coherent_control: true,
                under_adjoint: false,
                uses_midcircuit_mx: false,
                global_phase_exact: true,
                dirty_ancilla_restored: true,
                cost_basis: CostBasis::Exact,
                claimed_assurance: AssuranceGrade::S4,
            },
            multiplier_is_unit: true,
            claimed_assurance: AssuranceGrade::S4,
        }
    }

    #[test]
    fn reserve_always_in_live_q() {
        let base_out = StubModMul.evaluate_modmul(&base_req()).unwrap();
        let adapter = DisjointReserve::with_reference_reserve(StubModMul);
        let out = adapter.evaluate_modmul(&base_req()).unwrap();
        assert_eq!(out.live_q, base_out.live_q + 4);
        assert_eq!(out.disjoint_q, base_out.disjoint_q + 4);
        assert_eq!(out.and_pairs, base_out.and_pairs);
        assert_eq!(out.effective_error, ExactRat::zero());
    }

    #[test]
    fn reserve_aliases_target_refused() {
        let adapter = DisjointReserve::new(StubModMul, vec![1, 2], vec![2, 3, 4, 5]);
        let r = adapter.evaluate_modmul(&base_req()).unwrap_err();
        assert_eq!(r.code, "reserve_register_alias");
    }

    #[test]
    fn reserve_aliases_other_step_refused() {
        let mut adapter = DisjointReserve::with_reference_reserve(StubModMul);
        adapter.other_step_registers = vec![5, 9];
        let r = adapter.evaluate_modmul(&base_req()).unwrap_err();
        assert_eq!(r.code, "reserve_register_alias");
    }

    #[test]
    fn reserve_reused_before_release_refused() {
        let mut adapter = DisjointReserve::with_reference_reserve(StubModMul);
        adapter.reused_before_release = true;
        let r = adapter.evaluate_modmul(&base_req()).unwrap_err();
        assert_eq!(r.code, "reserve_reused_before_release");
    }
}
