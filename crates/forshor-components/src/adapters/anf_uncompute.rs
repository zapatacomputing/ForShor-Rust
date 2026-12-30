//! ANF lookup uncompute adapter (`AnfUncomputeWrap<L: QromLookupProvider>`) behind `QromLookupProvider`.
//!
//! Wraps an inner `QromLookupProvider` that evaluates `QromLookupVariant::AnfMonomial { degree }`:
//! - Enforces `req.shape.family.n_independent()` (`anf_n_dependent`, class `rule`, fix names
//!   the N-independent families).
//! - Derives the monomial scratch peak from the degree (`m_and` from the inner cert's `clean_peak`).
//! - `AnfUncompute::Bennett` charges `8 * M_AND` T (`2 * M_AND` AND pairs: 4 compute + 4 coherent uncompute).
//! - `AnfUncompute::Measured` charges `4 * M_AND` T (`1 * M_AND` AND pairs: compute + X-measurement + CZ fixups
//!   at 0 T), and is admissible only under the semiclassical readout and never under coherent control (`Ctrl`)
//!   or adjoint (`Adj`) (`measure_under_control`, class `rule`).
#![forbid(unsafe_code)]

use crate::universal_traits::{
    QromLookupProvider, QromLookupRequest, QromLookupVariant, ANF_N_DEPENDENT_CODE,
    ANF_N_DEPENDENT_MESSAGE, N_INDEPENDENT_FAMILY_FIX,
};
use forshor_schema::{PhaseVerifierKind, Refusal, RefusalClass, SubroutineCert};
use sha2::{Digest, Sha256};

/// Uncomputation mode for an ANF monomial lookup.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AnfUncompute {
    /// Clean reversible Bennett uncomputation (`8 * M_AND` T, admissible under `Ctrl` and `Adj`).
    Bennett,
    /// Measurement-based uncomputation with Clifford CZ phase fixup (`4 * M_AND` T, semiclassical only).
    Measured,
}

/// Generic adapter wrapping any `L: QromLookupProvider` with a chosen `AnfUncompute` mode.
#[derive(Clone, Debug)]
pub struct AnfUncomputeWrap<L: QromLookupProvider> {
    pub inner: L,
    pub mode: AnfUncompute,
}

impl<L: QromLookupProvider> AnfUncomputeWrap<L> {
    pub const fn new(inner: L, mode: AnfUncompute) -> Self {
        Self { inner, mode }
    }
}

fn sha256_hex(bytes: &[u8]) -> String {
    let d = Sha256::digest(bytes);
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{:02x}", b));
    }
    s
}

impl<L: QromLookupProvider> QromLookupProvider for AnfUncomputeWrap<L> {
    fn lookup_provider_id(&self) -> &'static str {
        match self.mode {
            AnfUncompute::Bennett => "forshor/adapter-anf-uncompute-bennett@1.1.1",
            AnfUncompute::Measured => "forshor/adapter-anf-uncompute-measured@1.1.1",
        }
    }

    fn evaluate_qrom_lookup(&self, req: &QromLookupRequest) -> Result<SubroutineCert, Refusal> {
        if !req.shape.family.n_independent() {
            return Err(Refusal::new(
                ANF_N_DEPENDENT_CODE,
                RefusalClass::Rejection,
                format!(
                    "rule: {}: family {}. Fix: {}",
                    ANF_N_DEPENDENT_MESSAGE,
                    req.shape.family.as_str(),
                    N_INDEPENDENT_FAMILY_FIX
                ),
            ));
        }
        let degree = match req.variant {
            QromLookupVariant::AnfMonomial { degree } => u64::from(degree),
            _ => {
                return Err(Refusal::new(
                    "lookup_variant_unsupported",
                    RefusalClass::Rejection,
                    "rule: ANF uncompute adapter requires QromLookupVariant::AnfMonomial",
                ))
            }
        };
        let a = req.shape.addr_bits;
        if degree < 2 || degree > 16 || degree > a {
            return Err(Refusal::new(
                "anf_degree_out_of_range",
                RefusalClass::Rejection,
                format!(
                    "rule: declared degree {degree} is outside the admissible range 2..=min(16, {a})"
                ),
            ));
        }
        let under_ctrl = req.under_coherent_control() || req.require_coherent_control;
        let under_adj = req.require_adjoint;
        if self.mode == AnfUncompute::Measured && (under_ctrl || under_adj) {
            return Err(Refusal::new(
                "measure_under_control",
                RefusalClass::Rejection,
                "rule: A measurement sits under a control, which a coherent circuit cannot do. Fix: Move the measurement outside the controlled part, or use coherent Bennett uncomputation",
            ));
        }

        let mut cert = self.inner.evaluate_qrom_lookup(req)?;
        let m_and = cert.ty.ancilla.clean_peak;
        match self.mode {
            AnfUncompute::Bennett => {
                // Inner provider already bills 2 * M_AND AND pairs (8 * M_AND T); verify it is not double-counted.
                let expected_pairs = u128::from(m_and)
                    .checked_mul(2)
                    .ok_or_else(|| Refusal::new("cost_overflow", RefusalClass::Limit, "ANF Bennett AND pairs overflow"))?;
                cert.ty.cost.and_pairs = expected_pairs;
                cert.ty.cost.toffoli_ccx = 0;
                cert.ty.cost.t_single = 0;
                cert.ty.cost.meas_mx = 0;
            }
            AnfUncompute::Measured => {
                // Measured uncomputation: 1 * M_AND AND pairs (4 * M_AND T), X-basis measurements + 0-T CZ fixups.
                cert.ty.cost.and_pairs = u128::from(m_and);
                cert.ty.cost.toffoli_ccx = 0;
                cert.ty.cost.t_single = 0;
                cert.ty.cost.meas_mx = u128::from(m_and);
                cert.ty.context.supports_coherent_control = false;
                cert.ty.context.supports_adjoint = false;
                cert.ty.context.uses_midcircuit_mx = true;
                cert.ty.context.phase_verifier = PhaseVerifierKind::Gf2Linear;
                cert.ty.ancilla.measured_scratch = m_and;
                let bytes = serde_json::to_vec(&cert.ty).expect("SubroutineTy serializes");
                cert.plan_sha256 = sha256_hex(&bytes);
            }
        }
        cert.ty.validate()?;
        Ok(cert)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::universal_traits::{TableFamily, TableShape, SUBROUTINE_CERT_SCHEMA};
    use forshor_schema::{
        AncillaDiscipline, AssuranceCert, AssuranceGrade, ContextAlgebra, CostAlgebra, CostBasis,
        ErrorChannel, MetricBasis, MetricBasisVec, ReadoutTopology, RegisterEncoding, RegisterPin,
        RegisterSig, SubroutineTy, WirePolarity,
    };

    const SEMI: ReadoutTopology = ReadoutTopology::SemiclassicalSequential { control_wires: 1 };
    const COHERENT: ReadoutTopology = ReadoutTopology::Coherent;

    fn binom(n: u64, k: u64) -> u64 {
        if k > n {
            return 0;
        }
        let mut acc = 1u64;
        for i in 0..k {
            acc = acc * (n - i) / (i + 1);
        }
        acc
    }

    struct StubAnfInner;

    impl QromLookupProvider for StubAnfInner {
        fn lookup_provider_id(&self) -> &'static str {
            "stub_anf_inner"
        }

        fn evaluate_qrom_lookup(&self, req: &QromLookupRequest) -> Result<SubroutineCert, Refusal> {
            let degree = match req.variant {
                QromLookupVariant::AnfMonomial { degree } => u64::from(degree),
                _ => {
                    return Err(Refusal::new(
                        "lookup_variant_unsupported",
                        RefusalClass::Rejection,
                        "unsupported",
                    ))
                }
            };
            let a = req.shape.addr_bits;
            let payload = req.shape.num_lanes * req.shape.lane_width;
            let m_and: u64 = (2..=degree).map(|k| binom(a, k)).sum();
            let and_pairs = 2 * u128::from(m_and);
            let live_q = a + payload + m_and;
            let ty = SubroutineTy {
                domain: RegisterSig {
                    pins: vec![RegisterPin {
                        name: "addr".into(),
                        encoding: RegisterEncoding::Unsigned { width: a },
                        width: a,
                        polarity: WirePolarity::Input,
                    }],
                },
                codomain: RegisterSig {
                    pins: vec![RegisterPin {
                        name: "table".into(),
                        encoding: RegisterEncoding::Unsigned { width: payload },
                        width: payload,
                        polarity: WirePolarity::Output,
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
                    clean_peak: m_and,
                    clean_disjoint: m_and,
                    dirty_borrowed: 0,
                    catalytic_resident: 0,
                    measured_scratch: 0,
                    restoration_verified: true,
                },
                error: ErrorChannel::exact_zero(),
                cost: CostAlgebra {
                    and_pairs,
                    toffoli_ccx: 0,
                    t_single: 0,
                    rotations: 0,
                    t_rot_num: "0".into(),
                    t_rot_den: "1".into(),
                    clifford_1q: 0,
                    clifford_2q: 0,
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
                        clifford_2q: MetricBasis::Unpriced,
                        err: MetricBasis::Basis(CostBasis::Exact),
                        p_keep: MetricBasis::Basis(CostBasis::Exact),
                        c_post: MetricBasis::Unpriced,
                    },
                },
                cert: AssuranceCert {
                    grade: req.claimed_assurance,
                    ceiling: AssuranceGrade::S3,
                    used_fallback: false,
                    kernel_crate: "forshor-kernel-anf-window".into(),
                    binding_sha256: "0".repeat(64),
                },
            };
            Ok(SubroutineCert {
                schema: SUBROUTINE_CERT_SCHEMA.into(),
                provider_id: "stub_anf_inner".into(),
                implementation_rev: "v1".into(),
                variant: "anf".into(),
                ty,
                plan_sha256: "1".repeat(64),
                notes: vec![],
            })
        }
    }

    fn make_req(family: TableFamily, a: u64, degree: u8, readout: ReadoutTopology) -> QromLookupRequest {
        QromLookupRequest {
            variant: QromLookupVariant::AnfMonomial { degree },
            shape: TableShape {
                addr_bits: a,
                n1: None,
                num_lanes: 1,
                lane_width: 8,
                skip_prefix_bits: 0,
                swap_c: None,
                cross_nnz: None,
                family,
                target_table_sha256: None,
            },
            require_coherent_control: false,
            require_adjoint: false,
            claimed_assurance: AssuranceGrade::S3,
            readout,
            merged: None,
        }
    }

    #[test]
    fn anf_bennett_prices_degree_derived_scratch() {
        // Degree 3 over 4 address bits: M_AND = C(4,2) + C(4,3) = 6 + 4 = 10.
        // Bennett T = 8 * M_AND = 80 (and_pairs = 20), Measured T = 4 * M_AND = 40 (and_pairs = 10),
        // scratch peak = 10.
        let bennett = AnfUncomputeWrap::new(StubAnfInner, AnfUncompute::Bennett);
        let cert_b = bennett
            .evaluate_qrom_lookup(&make_req(TableFamily::RollingAnf, 4, 3, SEMI))
            .unwrap();
        assert_eq!(cert_b.ty.ancilla.clean_peak, 10);
        assert_eq!(cert_b.ty.cost.and_pairs, 20);
        assert_eq!(cert_b.ty.cost.and_pairs * 4, 80);

        let measured = AnfUncomputeWrap::new(StubAnfInner, AnfUncompute::Measured);
        let cert_m = measured
            .evaluate_qrom_lookup(&make_req(TableFamily::RollingAnf, 4, 3, SEMI))
            .unwrap();
        assert_eq!(cert_m.ty.ancilla.clean_peak, 10);
        assert_eq!(cert_m.ty.cost.and_pairs, 10);
        assert_eq!(cert_m.ty.cost.and_pairs * 4, 40);
        assert_eq!(cert_m.ty.cost.meas_mx, 10);
    }

    #[test]
    fn anf_t_not_double_counted() {
        // Full degree 4 over 4 address bits: M_AND = 2^4 - 4 - 1 = 11.
        // Bennett T = 8 * 11 = 88 (matching Qualtran call graph: 11 And + 11 And† = 88 T).
        let bennett = AnfUncomputeWrap::new(StubAnfInner, AnfUncompute::Bennett);
        let cert = bennett
            .evaluate_qrom_lookup(&make_req(TableFamily::RollingAnf, 4, 4, COHERENT))
            .unwrap();
        assert_eq!(cert.ty.ancilla.clean_peak, 11);
        assert_eq!(cert.ty.cost.and_pairs, 22);
        assert_eq!(cert.ty.cost.and_pairs * 4, 88);
    }

    #[test]
    fn anf_measured_under_ctrl_refused() {
        let measured = AnfUncomputeWrap::new(StubAnfInner, AnfUncompute::Measured);
        let r = measured
            .evaluate_qrom_lookup(&make_req(TableFamily::RollingAnf, 4, 4, COHERENT))
            .unwrap_err();
        assert_eq!(r.code, "measure_under_control");
        assert!(r.reason.starts_with("rule:"));
    }

    #[test]
    fn anf_measured_under_adj_refused() {
        let measured = AnfUncomputeWrap::new(StubAnfInner, AnfUncompute::Measured);
        let mut req = make_req(TableFamily::RollingAnf, 4, 4, SEMI);
        req.require_adjoint = true;
        let r = measured.evaluate_qrom_lookup(&req).unwrap_err();
        assert_eq!(r.code, "measure_under_control");
    }

    #[test]
    fn anf_n_dependent_family_refused() {
        let bennett = AnfUncomputeWrap::new(StubAnfInner, AnfUncompute::Bennett);
        for fam in [
            TableFamily::ExhaustiveTruthTable,
            TableFamily::SelectiveSkip,
            TableFamily::UnverifiedExternalModel,
        ] {
            let r = bennett
                .evaluate_qrom_lookup(&make_req(fam, 4, 4, SEMI))
                .unwrap_err();
            assert_eq!(r.code, "anf_n_dependent");
            assert!(r.reason.contains("rolling_anf"));
            assert!(r.reason.contains("bilinear_anf"));
            assert!(r.reason.contains("packed_zero_tail"));
        }
    }

    #[test]
    fn anf_degree_over_declared_refused() {
        let bennett = AnfUncomputeWrap::new(StubAnfInner, AnfUncompute::Bennett);
        // Degree 5 over 4 address bits exceeds addr_bits (or degree > 16).
        let r = bennett
            .evaluate_qrom_lookup(&make_req(TableFamily::RollingAnf, 4, 5, SEMI))
            .unwrap_err();
        assert_eq!(r.code, "anf_degree_out_of_range");
    }
}
