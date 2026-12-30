//! Layer-2 Isolated Leaf Provider for In-Place Modular Multiplication
//! `|x> -> |a * x mod N>` in `(Z/NZ)^x`.
//!
//! Implements `ModMulSlot` and `QuantumSubroutineProvider`, backed LIVE by the standalone
//! Layer-1 Verus kernel `forshor-kernel-ip-modmul` for admissibility and priced by folding
//! its `DesignTree` of `AdderSlot` nodes.
//!
//! Hard invariants:
//!   - `#![forbid(unsafe_code)]`, ZERO `f32`/`f64` floats, ZERO sibling-provider dependencies.
//!   - Strict math-first `(Z/NZ)^x` order-finding framing across `n in [2, 16384]`.
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate self as forshor_provider_ip_modmul;

use std::collections::BTreeMap;

use num_bigint::BigUint;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

use forshor_components::adder_choice::{AdderChoice, AdderChoiceSlot};
use forshor_components::{
    validate_modmul_contract_with_small_witness, validate_modmul_request_with_small_witness,
    AdderSlot, AdderSlotOutput, ControlMode, Ctx, ElementaryGate, ModMulEvalOutput,
    ModMulEvalRequest, ModMulSlot, NodeCostProvider, NodePrice, NodeShape,
    QuantumSubroutineProvider, Registry, SubroutineDirection, SubroutineKind, SubroutinePlan,
    SubroutineRefusal, SubroutineRequest, SUBROUTINE_CERT_SCHEMA,
};
use forshor_kernel_ip_modmul::{
    b2_bridge_cost_checked, b2_dirty_adder_bridge_ok, beauregard_pair_costs_checked,
    disjoint_reserve_allocator_cost, extreg_reserve_disjoint_ok, extreg_touched_qubits_checked,
    ip_modmul_admissible, ip_modmul_max_assurance_and_basis, ip_modmul_width_ok,
    small_unit_coprime_witness_ok, ADDER_CUCCARO_CLEAN, ADDER_GIDNEY_MX, ADDER_QFT_DRAPER,
    BASIS_BOUND, BASIS_EXACT, BASIS_MODEL, ERR_ASSURANCE_PROMOTION, ERR_COHERENT_CONTROL_UNSAFE,
    ERR_DIRTY_GARBAGE_LEAK, ERR_EXACTNESS_MISMATCH, ERR_GLOBAL_PHASE_MINUS_I,
    ERR_MULTIPLIER_NOT_UNIT, ERR_NON_CANONICAL_MOD, ERR_OK, ERR_PARAM_RANGE, ERR_VARIANT_INVALID,
    ERR_WIDTH_RANGE, ERR_ZERO_APPROX_ERROR, VARIANT_BEAUREGARD_PAIR, VARIANT_DIALOG_APPROX,
    VARIANT_DIALOG_EXACT,
};
use forshor_schema::{
    price_rotations, AncillaDiscipline, AssuranceCert, AssuranceGrade, Connector, ContextAlgebra,
    CostAlgebra, CostBasis, DesignTree, ErrorChannel, ErrorUnit, ExactRat, IpModMulVariant,
    MetricBasis, MetricBasisVec, Node, OrderFindingGeometry, PhaseVerifierKind, QuantumOpKind,
    Rational, Refusal, RefusalClass, RegisterEncoding, RegisterPin, RegisterSig,
    RotationPricingMode, SubroutineCert, SubroutineTy, Tree, WirePolarity, DESIGN_TREE_SCHEMA,
};

pub const IP_MODMUL_PROVIDER_ID: &str = "forshor/provider-ip-modmul@1.0.0";
pub const IP_MODMUL_IMPL_REV: &str = "verus_ip_modmul_v1";
pub const NODE_IP_MODMUL_ADDER: &str = "ip_modmul.adder";
pub const NODE_IP_MODMUL_ERR: &str = "ip_modmul.dialog_approx_error";

fn sha256_hex(bytes: &[u8]) -> String {
    let d = Sha256::digest(bytes);
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{:02x}", b));
    }
    s
}

/// Built-in Cuccaro 2004 ripple-carry `AdderSlot` (`2W - 3` Toffoli, `1` clean ancilla).
#[derive(Clone, Copy, Debug, Default)]
pub struct CuccaroAdderSlot;

impl AdderSlot for CuccaroAdderSlot {
    fn slot_id(&self) -> &'static str {
        "cuccaro"
    }

    fn evaluate_adder(
        &self,
        width_bits: u64,
        _is_controlled: bool,
    ) -> Result<AdderSlotOutput, Refusal> {
        if width_bits == 0 || width_bits > 65_536 {
            return Err(Refusal::new(
                "E:ip-modmul-width-range",
                RefusalClass::Limit,
                format!("cuccaro adder width {width_bits} out of range"),
            ));
        }
        let (tof, anc) = if width_bits < 2 {
            (0, 0)
        } else {
            (width_bits.saturating_mul(2).saturating_sub(3), 1)
        };
        Ok(AdderSlotOutput {
            op_kind: QuantumOpKind::CuccaroAdd,
            toffoli_and_per_add: tof,
            ancilla_qubits: anc,
            borrowed_dirty_qubits: 0,
            toffoli_variant: None,
            rotations_per_add: 0,
            rot_t_per_rot: 0,
        })
    }
}

/// Built-in Gidney 2018 measurement-uncomputed `AdderSlot` (`W - 1` ANDs, `W - 1` clean ancillas).
#[derive(Clone, Copy, Debug, Default)]
pub struct GidneyAdderSlot;

impl AdderSlot for GidneyAdderSlot {
    fn slot_id(&self) -> &'static str {
        "gidney"
    }

    fn evaluate_adder(
        &self,
        width_bits: u64,
        is_controlled: bool,
    ) -> Result<AdderSlotOutput, Refusal> {
        if is_controlled {
            return Err(Refusal::new(
                "modmul_control_incompatible",
                RefusalClass::Rejection,
                "Gidney measurement-based adder cannot run under coherent control",
            ));
        }
        if width_bits == 0 || width_bits > 65_536 {
            return Err(Refusal::new(
                "E:ip-modmul-width-range",
                RefusalClass::Limit,
                format!("gidney adder width {width_bits} out of range"),
            ));
        }
        let (ands, anc) = if width_bits < 2 {
            (0, 0)
        } else {
            (width_bits - 1, width_bits - 1)
        };
        Ok(AdderSlotOutput {
            op_kind: QuantumOpKind::GidneyAdd,
            toffoli_and_per_add: ands,
            ancilla_qubits: anc,
            borrowed_dirty_qubits: 0,
            toffoli_variant: None,
            rotations_per_add: 0,
            rot_t_per_rot: 0,
        })
    }
}

pub static CUCCARO_ADDER_SLOT: CuccaroAdderSlot = CuccaroAdderSlot;
pub static GIDNEY_ADDER_SLOT: GidneyAdderSlot = GidneyAdderSlot;

/// Resolve an `AdderChoice` to its registered `AdderSlot`.
pub fn resolve_adder_slot(choice: AdderChoice) -> Result<&'static dyn AdderSlot, Refusal> {
    choice.slot(&|id| match id {
        "cuccaro" => Some(&CUCCARO_ADDER_SLOT as &dyn AdderSlot),
        "gidney" => Some(&GIDNEY_ADDER_SLOT as &dyn AdderSlot),
        _ => None,
    })
}

/// Optional adder & bridge parameters for `IpModMulProvider::evaluate_detailed`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IpModMulOptions {
    /// Use Draper QFT adder for `BeauregardPair` (`false` selects Cuccaro / Gidney).
    #[serde(default)]
    pub use_qft_draper: bool,
    /// True when certified rotation synthesis bounds accompany `QftDraper`.
    #[serde(default)]
    pub has_certified_synthesis_bound: bool,
    /// Enable 3-to-5 carry compression in `DialogExact` / `DialogApprox`.
    #[serde(default)]
    pub compress_3to5: bool,
    /// Available dirty ancillas for `BeauregardPair` (`0..=n-1`).
    #[serde(default)]
    pub avail_dirty: u64,
    /// Optional explicit iteration count for `DialogApprox` (default `2 * n`).
    #[serde(default)]
    pub dialog_iterations: Option<u64>,
    /// Optional padding bits for `DialogApprox` (default `16`).
    #[serde(default)]
    pub dialog_u_pad: Option<u64>,
    /// Optional MSB comparison bits for `DialogApprox` (default `min(32, n)`).
    #[serde(default)]
    pub dialog_cmp_msb_bits: Option<u64>,
    /// True if modulus is pseudo-Mersenne in `DialogApprox`.
    #[serde(default)]
    pub is_pseudo_mersenne: bool,
    /// Apply explicit disjoint reserve extra qubits (`+reserve_extra`, e.g. `+4`).
    #[serde(default)]
    pub b10_reserve_extra: u64,
    /// Apply explicit 3-step dirty-adder bridge (`+1 Q`, Bennett + canonical + `S` `-i` fixup).
    #[serde(default)]
    pub apply_b2_bridge: bool,
    /// Optional bridge primitive T-cost parameters when `apply_b2_bridge == true`.
    #[serde(default)]
    pub b2_t_prim: u128,
    #[serde(default)]
    pub b2_t_copy_cnot: u128,
    #[serde(default)]
    pub b2_t_compare_sub_mod: u128,
    /// Explicit bridge flag attesting Bennett dirty-adder wrap sits inside outer `.ctrl`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub b2_inside_outer_ctrl: Option<bool>,
    /// Explicit bridge flag attesting canonical reduction mod `N`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub b2_output_canonical_mod_n: Option<bool>,
    /// Explicit Jones/Selinger catalyzed 4-T CCX ancilla (`+1` clean resident catalyst qubit).
    #[serde(default)]
    pub use_catalyzed_ccx_ancilla: bool,
    /// Allow small-witness widths (`2..=127`) verified through `ip_modmul_width_ok(n, true)`.
    #[serde(default)]
    pub allow_small_witness: bool,
}

#[allow(clippy::derivable_impls)]
impl Default for IpModMulOptions {
    fn default() -> Self {
        Self {
            use_qft_draper: false,
            has_certified_synthesis_bound: false,
            compress_3to5: false,
            avail_dirty: 0,
            dialog_iterations: None,
            dialog_u_pad: None,
            dialog_cmp_msb_bits: None,
            is_pseudo_mersenne: false,
            b10_reserve_extra: 0,
            apply_b2_bridge: false,
            b2_t_prim: 0,
            b2_t_copy_cnot: 0,
            b2_t_compare_sub_mod: 0,
            b2_inside_outer_ctrl: None,
            b2_output_canonical_mod_n: None,
            use_catalyzed_ccx_ancilla: false,
            allow_small_witness: false,
        }
    }
}

/// Rich evaluation report for `ip_modmul` CLI board and windowed composition.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IpModMulDetailedOutput {
    pub output: ModMulEvalOutput,
    pub ancilla_q: u64,
    pub b2_delta_q: u64,
    pub b2_delta_t: u128,
    pub b10_delta_q: u64,
    pub touched_extreg_qubits: u64,
    pub total_t_per_shot: u128,
    pub honest_max_assurance: AssuranceGrade,
    pub honest_cost_basis: CostBasis,
    pub verus_guards_invoked: Vec<String>,
}

/// Complete decoded in-place ModMul design (`DesignTree`, `Registry`, and evaluation output).
pub struct IpModMulDesign {
    pub tree: DesignTree,
    pub registry: Registry,
    pub detailed: IpModMulDetailedOutput,
}

impl std::fmt::Debug for IpModMulDesign {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("IpModMulDesign")
            .field("tree", &self.tree)
            .field("detailed", &self.detailed)
            .finish()
    }
}

struct PricedNode {
    id: &'static str,
    price: NodePrice,
}

impl NodeCostProvider for PricedNode {
    fn id(&self) -> &'static str {
        self.id
    }

    fn shape(&self, _node: &Node) -> Result<NodeShape, Refusal> {
        Ok(NodeShape::default())
    }

    fn price(&self, _node: &Node, _ctx: &Ctx) -> Result<NodePrice, Refusal> {
        Ok(self.price.clone())
    }
}

fn units60(r: &Rational) -> BigUint {
    let scaled = r.num() * BigUint::from(10u32).pow(60);
    (scaled + r.den() - BigUint::from(1u32)) / r.den()
}

/// Independently recount the total Toffoli/AND gates across all adder nodes in a `DesignTree`.
pub fn recount_tree_adders(tree: &DesignTree) -> u128 {
    fn walk(t: &Tree) -> u128 {
        match t {
            Tree::Node(n) => {
                if n.provider == NODE_IP_MODMUL_ADDER {
                    let tof = n.params.get("toffoli").and_then(Value::as_u64).unwrap_or(0);
                    let ands = n.params.get("and").and_then(Value::as_u64).unwrap_or(0);
                    u128::from(tof) + u128::from(ands)
                } else {
                    0
                }
            }
            Tree::Conn { conn, children } => {
                let sum: u128 = children.iter().map(walk).sum();
                match conn {
                    Connector::Repeat { count } | Connector::WindowStep { windows: count } => {
                        sum.saturating_mul(u128::from(*count))
                    }
                    _ => sum,
                }
            }
        }
    }
    walk(&tree.root)
}

fn build_adder_design_tree(
    n: u64,
    variant: IpModMulVariant,
    adder_slot: &dyn AdderSlot,
    under_coherent_control: bool,
    resident_q: u64,
    peak_q: u64,
    adder_out: &AdderSlotOutput,
    error_budget: &ExactRat,
) -> Result<(DesignTree, Registry, u128), Refusal> {
    let w = n.checked_add(1).ok_or_else(|| {
        Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            "adder width n + 1 overflow",
        )
    })?;
    let is_gidney = adder_out.op_kind == QuantumOpKind::GidneyAdd;
    let units = adder_out.toffoli_and_per_add;
    let mut params = BTreeMap::new();
    params.insert("width".to_string(), json!(w));
    params.insert("adder".to_string(), json!(adder_slot.slot_id()));
    params.insert("live_q".to_string(), json!(resident_q));
    params.insert("peak_q".to_string(), json!(peak_q));
    params.insert("toffoli".to_string(), json!(if is_gidney { 0 } else { units }));
    params.insert("and".to_string(), json!(if is_gidney { units } else { 0 }));

    let adder_leaf = Tree::Node(Node {
        provider: NODE_IP_MODMUL_ADDER.to_string(),
        params,
        coherent: !is_gidney,
        adjointable: !is_gidney,
    });

    let adders_per_stage = match variant {
        IpModMulVariant::BeauregardPair | IpModMulVariant::DialogApprox => 5usize,
        IpModMulVariant::DialogExact => 7usize,
    };
    let stage = Tree::Conn {
        conn: Connector::Seq,
        children: vec![adder_leaf.clone(); adders_per_stage],
    };
    let fwd_pass = Tree::Conn {
        conn: Connector::Repeat { count: n },
        children: vec![stage.clone()],
    };
    let rev_pass = Tree::Conn {
        conn: Connector::Repeat { count: n },
        children: vec![stage],
    };

    let mut root_children = vec![fwd_pass, rev_pass];
    let mut reg = Registry::new();
    let unit_t = u128::from(units).checked_mul(4).ok_or_else(|| {
        Refusal::new(
            "E:arithmetic-overflow",
            RefusalClass::Limit,
            "adder T-cost overflow",
        )
    })?;
    reg.register(Box::new(PricedNode {
        id: NODE_IP_MODMUL_ADDER,
        price: NodePrice {
            t: Rational::from_int(unit_t),
            toffoli: u128::from(units),
            peak: peak_q,
            live: resident_q,
            errors: vec![],
            leaf: None,
        },
    }))
    .expect("NODE_IP_MODMUL_ADDER registered once");

    if variant == IpModMulVariant::DialogApprox {
        let mut err_params = BTreeMap::new();
        err_params.insert("live_q".to_string(), json!(resident_q));
        err_params.insert("peak_q".to_string(), json!(resident_q));
        err_params.insert("width".to_string(), json!(w));
        let err_leaf = Tree::Node(Node {
            provider: NODE_IP_MODMUL_ERR.to_string(),
            params: err_params,
            coherent: false,
            adjointable: false,
        });
        let eps_rat = Rational::parse(&format!("{}/{}", error_budget.num, error_budget.den))
            .map_err(|_| {
                Refusal::new(
                    "E:ip-modmul-error-invalid",
                    RefusalClass::Rejection,
                    "invalid dialog_approx error_budget rational",
                )
            })?;
        let mut errors = Vec::new();
        if eps_rat.num() != &BigUint::from(0u32) {
            errors.push((
                "ip_modmul.dialog_approx".to_string(),
                ErrorUnit::OperatorNorm,
                units60(&eps_rat),
            ));
        }
        reg.register(Box::new(PricedNode {
            id: NODE_IP_MODMUL_ERR,
            price: NodePrice {
                t: Rational::from_int(0),
                toffoli: 0,
                peak: resident_q,
                live: resident_q,
                errors,
                leaf: None,
            },
        }))
        .expect("NODE_IP_MODMUL_ERR registered once");
        root_children.push(adder_leaf.clone());
        root_children.push(adder_leaf);
        root_children.push(err_leaf);
    }

    let mut root = Tree::Conn {
        conn: Connector::Seq,
        children: root_children,
    };
    if under_coherent_control && !is_gidney {
        root = Tree::Conn {
            conn: Connector::Ctrl { controls: 1 },
            children: vec![root],
        };
    }

    let geom_n = u32::try_from(n.clamp(128, 16_384)).unwrap_or(2048);
    let tree = DesignTree {
        schema: DESIGN_TREE_SCHEMA.to_string(),
        geometry: OrderFindingGeometry::for_n(geom_n).ok(),
        root,
    };
    let total_units = recount_tree_adders(&tree);
    Ok((tree, reg, total_units))
}

fn map_variant(v: IpModMulVariant) -> u8 {
    match v {
        IpModMulVariant::BeauregardPair => VARIANT_BEAUREGARD_PAIR,
        IpModMulVariant::DialogExact => VARIANT_DIALOG_EXACT,
        IpModMulVariant::DialogApprox => VARIANT_DIALOG_APPROX,
    }
}

fn map_kernel_grade(g: u8) -> AssuranceGrade {
    match g {
        0 => AssuranceGrade::S0,
        1 => AssuranceGrade::S1,
        2 => AssuranceGrade::S2,
        3 => AssuranceGrade::S3,
        4 => AssuranceGrade::S4,
        5 => AssuranceGrade::S5,
        _ => AssuranceGrade::S0,
    }
}

fn map_kernel_basis(b: u8) -> CostBasis {
    match b {
        BASIS_EXACT => CostBasis::Exact,
        BASIS_BOUND => CostBasis::Bound,
        BASIS_MODEL => CostBasis::Model,
        _ => CostBasis::Empirical,
    }
}

/// Isolated Layer-2 `ModMulSlot` provider backed live by `forshor-kernel-ip-modmul`.
#[derive(Clone, Copy, Debug, Default)]
pub struct IpModMulProvider;

impl IpModMulProvider {
    pub const fn new() -> Self {
        Self
    }

    /// Verify a small concrete unit-group witness `a * a_inv == 1 (mod N)` via Verus.
    pub fn check_small_unit_witness(n_val: u64, a_val: u64, a_inv_val: u64) -> bool {
        small_unit_coprime_witness_ok(n_val, a_val, a_inv_val)
    }

    /// Check coprimality `gcd(a, N) == 1` and verify the concrete inverse in `(Z/NZ)^x` via Verus.
    pub fn check_unit_multiplier(n_val: u64, a_val: u64) -> Result<u64, Refusal> {
        if n_val < 3 || (n_val % 2) == 0 || a_val < 1 || a_val >= n_val {
            return Err(Refusal::new(
                "modmul_nonunit_multiplier",
                RefusalClass::Rejection,
                format!("multiplier a={a_val} is not a unit modulo N={n_val}"),
            ));
        }
        // Extended Euclidean algorithm in signed i128
        let (mut old_r, mut r) = (a_val as i128, n_val as i128);
        let (mut old_s, mut s) = (1i128, 0i128);
        while r != 0 {
            let q = old_r / r;
            (old_r, r) = (r, old_r - q * r);
            (old_s, s) = (s, old_s - q * s);
        }
        if old_r != 1 {
            return Err(Refusal::new(
                "modmul_nonunit_multiplier",
                RefusalClass::Rejection,
                format!("gcd(a={a_val}, N={n_val}) = {old_r} != 1"),
            ));
        }
        let a_inv = old_s.rem_euclid(n_val as i128) as u64;
        if !small_unit_coprime_witness_ok(n_val, a_val, a_inv) {
            return Err(Refusal::new(
                "modmul_nonunit_multiplier",
                RefusalClass::Rejection,
                format!("Verus small_unit_coprime_witness_ok rejected (N={n_val}, a={a_val})"),
            ));
        }
        Ok(a_inv)
    }

    /// Evaluate an in-place modular multiplication request with an explicit `AdderSlot`
    /// and return its `DesignTree`, `Registry`, and `IpModMulDetailedOutput`.
    pub fn evaluate_with_adder(
        &self,
        req: &ModMulEvalRequest,
        adder_slot: &dyn AdderSlot,
        opts: IpModMulOptions,
    ) -> Result<IpModMulDesign, Refusal> {
        let is_small = opts.allow_small_witness && req.spec.operand_width_n < 128;
        validate_modmul_request_with_small_witness(req, is_small)?;
        let spec = &req.spec;
        let n = spec.operand_width_n;
        let mut guards: Vec<String> = Vec::new();

        // 1. Live Verus width check (`2..=127` for small witness or `128..=16_384` for production).
        if !ip_modmul_width_ok(n, is_small) {
            return Err(Refusal::new(
                "E:ip-modmul-width-range",
                RefusalClass::Limit,
                format!("Verus ip_modmul_width_ok refused n={n}"),
            ));
        }
        guards.push("forshor_kernel_ip_modmul::ip_modmul_width_ok".into());

        // 2. Live Verus (`ExtReg.reserve` disjointness).
        let max_ext_id = spec
            .ext_reg
            .active
            .iter()
            .chain(spec.ext_reg.reserve.iter())
            .copied()
            .max()
            .unwrap_or(1);
        let ctrl_slot = max_ext_id + 1;
        let touched_total: u64 = if spec.ext_reg.reserve.is_empty() {
            for &act in &spec.ext_reg.active {
                let synth_res = ctrl_slot + 1;
                let code = extreg_reserve_disjoint_ok(act, 1, synth_res, 1, ctrl_slot, 1);
                if code != ERR_OK {
                    return Err(Refusal::new(
                        "E:reserve-register-alias",
                        RefusalClass::Rejection,
                        "Verus extreg_reserve_disjoint_ok refused register layout",
                    ));
                }
            }
            (spec.ext_reg.active.len() as u64).saturating_add(1)
        } else {
            for &act in &spec.ext_reg.active {
                for &res in &spec.ext_reg.reserve {
                    let code = extreg_reserve_disjoint_ok(act, 1, res, 1, ctrl_slot, 1);
                    if code != ERR_OK {
                        return Err(Refusal::new(
                            "E:reserve-register-alias",
                            RefusalClass::Rejection,
                            format!(
                                "Verus reserve-disjointness refusal: ExtReg.reserve {res} aliases active {act}"
                            ),
                        ));
                    }
                    let (ok_t, _) = extreg_touched_qubits_checked(act, 1, res, 1, ctrl_slot, 1);
                    if !ok_t {
                        return Err(Refusal::new(
                            "E:reserve-register-alias",
                            RefusalClass::Rejection,
                            "Verus extreg_touched_qubits_checked failed",
                        ));
                    }
                }
            }
            (spec.ext_reg.active.len() as u64)
                .saturating_add(spec.ext_reg.reserve.len() as u64)
                .saturating_add(1)
        };
        guards.push("forshor_kernel_ip_modmul::extreg_reserve_disjoint_ok".into());
        guards.push("forshor_kernel_ip_modmul::extreg_touched_qubits_checked".into());

        // 3. Live Verus dirty-adder bridge check.
        if opts.apply_b2_bridge
            || opts.b2_inside_outer_ctrl.is_some()
            || opts.b2_output_canonical_mod_n.is_some()
        {
            let inside_outer_ctrl = opts.b2_inside_outer_ctrl.unwrap_or(false);
            let output_canonical_mod_n = opts.b2_output_canonical_mod_n.unwrap_or(false);
            let b2_code = b2_dirty_adder_bridge_ok(
                spec.dirty_ancilla_restored,
                inside_outer_ctrl,
                output_canonical_mod_n,
                spec.global_phase_exact,
                spec.under_coherent_control,
            );
            guards.push("forshor_kernel_ip_modmul::b2_dirty_adder_bridge_ok".into());
            if b2_code != ERR_OK {
                let err_code = match b2_code {
                    ERR_DIRTY_GARBAGE_LEAK => "E:dirty-garbage-leak",
                    ERR_NON_CANONICAL_MOD => "E:encoding-mismatch",
                    ERR_GLOBAL_PHASE_MINUS_I => "E:global-phase-minus-i",
                    _ => "E:ip-modmul-param-range",
                };
                return Err(Refusal::new(
                    err_code,
                    RefusalClass::Rejection,
                    format!("Verus dirty-adder bridge check refused (code={b2_code})"),
                ));
            }
        }

        // 4. Resolve variant & adder backend and run Verus admissibility.
        let variant_u8 = map_variant(spec.variant);
        let is_gidney_slot = adder_slot.slot_id() == "gidney" || spec.uses_midcircuit_mx;
        let adder_u8 = if opts.use_qft_draper && spec.variant == IpModMulVariant::BeauregardPair {
            ADDER_QFT_DRAPER
        } else if is_gidney_slot {
            ADDER_GIDNEY_MX
        } else {
            ADDER_CUCCARO_CLEAN
        };

        let (va_ok, max_a_u8, basis_u8) = ip_modmul_max_assurance_and_basis(
            variant_u8,
            adder_u8,
            opts.has_certified_synthesis_bound,
        );
        guards.push("forshor_kernel_ip_modmul::ip_modmul_max_assurance_and_basis".into());
        if !va_ok {
            return Err(Refusal::new(
                "E:ip-modmul-variant-invalid",
                RefusalClass::Rejection,
                "Verus ip_modmul_max_assurance_and_basis rejected variant/adder pair",
            ));
        }

        let iterations = opts.dialog_iterations.unwrap_or_else(|| n.saturating_mul(2));
        let u_pad = opts.dialog_u_pad.unwrap_or(16);
        let cmp_msb = opts
            .dialog_cmp_msb_bits
            .unwrap_or_else(|| if is_small { n } else { n.min(32) });
        let eps_rat = spec.error_budget.to_bigrat()?;
        let eps_nonzero = eps_rat.is_positive();
        let eps_valid = !eps_rat.is_negative();
        let require_worst_case_exact = spec.variant == IpModMulVariant::DialogExact;

        let adm_code = ip_modmul_admissible(
            n,
            is_small,
            n,
            variant_u8,
            adder_u8,
            true,
            req.multiplier_is_unit,
            iterations,
            u_pad,
            cmp_msb,
            eps_valid,
            eps_nonzero,
            require_worst_case_exact,
            spec.under_coherent_control,
            spec.global_phase_exact,
            opts.has_certified_synthesis_bound,
            req.claimed_assurance.rank(),
        );
        guards.push("forshor_kernel_ip_modmul::ip_modmul_admissible".into());
        if adm_code != ERR_OK {
            let (code, detail) = match adm_code {
                ERR_WIDTH_RANGE => (
                    "E:ip-modmul-width-range",
                    "Verus ip_modmul_admissible refused modulus width",
                ),
                ERR_VARIANT_INVALID => (
                    "E:ip-modmul-variant-invalid",
                    "Verus ip_modmul_admissible refused variant/adder pair",
                ),
                ERR_MULTIPLIER_NOT_UNIT => (
                    "modmul_nonunit_multiplier",
                    "Verus ip_modmul_admissible refused non-unit multiplier",
                ),
                ERR_EXACTNESS_MISMATCH | ERR_ZERO_APPROX_ERROR => (
                    "E:ip-modmul-error-invalid",
                    "Verus ip_modmul_admissible refused invalid approx error",
                ),
                ERR_COHERENT_CONTROL_UNSAFE => {
                    if !spec.global_phase_exact {
                        (
                            "E:global-phase-minus-i",
                            "Verus ip_modmul_admissible refused non-exact global phase under coherent control",
                        )
                    } else {
                        (
                            "modmul_control_incompatible",
                            "Verus ip_modmul_admissible refused approximate or measurement-based variant under coherent control",
                        )
                    }
                }
                ERR_ASSURANCE_PROMOTION => (
                    "E:assurance-promotion",
                    "Verus ip_modmul_admissible refused assurance overclaim",
                ),
                ERR_PARAM_RANGE => (
                    "E:ip-modmul-param-range",
                    "Verus ip_modmul_admissible refused out-of-range parameters",
                ),
                _ => (
                    "E:ip-modmul-param-range",
                    "Verus ip_modmul_admissible refused specification",
                ),
            };
            return Err(Refusal::new(code, RefusalClass::Rejection, detail));
        }

        // 5. Evaluate adder slot or Draper QFT path, and build the DesignTree.
        let adder_out = adder_slot.evaluate_adder(n + 1, spec.under_coherent_control)?;
        let base_resident_q = 4 * n
            + if spec.variant == IpModMulVariant::DialogExact {
                5
            } else {
                4
            };
        let mut live_q = if adder_u8 == ADDER_QFT_DRAPER {
            2 * n + 3
        } else {
            base_resident_q
        };

        // 6. Optional explicit disjoint reserve allocator billing (additive, NEVER `.max()`!).
        let b10_delta_q = if opts.b10_reserve_extra > 0 {
            let (ok_r, new_q) = disjoint_reserve_allocator_cost(live_q, opts.b10_reserve_extra);
            guards.push("forshor_kernel_ip_modmul::disjoint_reserve_allocator_cost".into());
            if !ok_r {
                return Err(Refusal::new(
                    "E:cost-qubit-invariant",
                    RefusalClass::Limit,
                    "Verus disjoint_reserve_allocator_cost overflow",
                ));
            }
            live_q = new_q;
            opts.b10_reserve_extra
        } else {
            0
        };

        // 7. Optional explicit dirty-adder bridge billing (`+1 Q`, `2*t_prim + t_copy + t_cmp` T).
        let (b2_delta_q, b2_delta_t) = if opts.apply_b2_bridge {
            let (ok_b2, new_q, dt) = b2_bridge_cost_checked(
                opts.b2_t_prim,
                opts.b2_t_copy_cnot,
                opts.b2_t_compare_sub_mod,
                live_q,
            );
            guards.push("forshor_kernel_ip_modmul::b2_bridge_cost_checked".into());
            if !ok_b2 {
                return Err(Refusal::new(
                    "E:arithmetic-overflow",
                    RefusalClass::Limit,
                    "Verus b2_bridge_cost_checked overflow",
                ));
            }
            live_q = new_q;
            (1u64, dt)
        } else {
            (0u64, 0u128)
        };

        let cat_ccx_q: u64 = if adder_u8 == ADDER_CUCCARO_CLEAN && opts.use_catalyzed_ccx_ancilla {
            1
        } else {
            0
        };
        if cat_ccx_q > 0 {
            live_q = live_q.checked_add(cat_ccx_q).ok_or_else(|| {
                Refusal::new(
                    "E:cost-qubit-invariant",
                    RefusalClass::Limit,
                    "live_q overflow adding catalyzed CCX ancilla",
                )
            })?;
        }

        let ancilla_q = if adder_u8 == ADDER_QFT_DRAPER {
            3
        } else {
            adder_out.ancilla_qubits
        };
        let peak_q = if adder_u8 == ADDER_QFT_DRAPER {
            live_q
        } else {
            live_q.checked_add(ancilla_q).ok_or_else(|| {
                Refusal::new(
                    "E:cost-qubit-invariant",
                    RefusalClass::Limit,
                    "peak_q overflow adding adder ancillas",
                )
            })?
        };

        let (tree, registry, tree_units) = build_adder_design_tree(
            n,
            spec.variant,
            adder_slot,
            spec.under_coherent_control,
            live_q,
            peak_q,
            &adder_out,
            &spec.error_budget,
        )?;

        let (tofs_or_ands, rots) = if adder_u8 == ADDER_QFT_DRAPER {
            guards.push("forshor_kernel_ip_modmul::beauregard_pair_costs_checked".into());
            let (ok_c, _, _, t_a, r) =
                beauregard_pair_costs_checked(n, n, adder_u8, opts.avail_dirty, is_small);
            if !ok_c {
                return Err(Refusal::new(
                    "E:ip-modmul-param-range",
                    RefusalClass::Limit,
                    "Verus beauregard_pair_costs_checked rejected parameters",
                ));
            }
            (t_a, r)
        } else {
            (tree_units, 0u128)
        };

        let honest_max = map_kernel_grade(max_a_u8);
        let kernel_basis = map_kernel_basis(basis_u8);
        let eff_basis = CostBasis::weakest(spec.cost_basis, kernel_basis);
        let eff_grade = if req.claimed_assurance.rank() <= honest_max.rank() {
            req.claimed_assurance
        } else {
            return Err(Refusal::new(
                "E:assurance-promotion",
                RefusalClass::Rejection,
                "claimed_assurance exceeds honest Verus ceiling",
            ));
        };

        let (and_pairs, toffoli_ccx) = if adder_u8 == ADDER_GIDNEY_MX {
            (tofs_or_ands, 0u128)
        } else {
            (0u128, tofs_or_ands)
        };
        let toffoli_to_t: u128 = if adder_u8 == ADDER_QFT_DRAPER {
            0
        } else {
            4
        };
        let arith_t = tofs_or_ands
            .checked_mul(toffoli_to_t)
            .and_then(|v| v.checked_add(b2_delta_t))
            .ok_or_else(|| {
                Refusal::new(
                    "E:arithmetic-overflow",
                    RefusalClass::Limit,
                    "ip_modmul arithmetic T-count overflow",
                )
            })?;

        let (t_rot_tot, t_rot_basis, eps_rot_exact) = if rots > 0 {
            if opts.has_certified_synthesis_bound {
                if !eps_rat.is_positive() {
                    return Err(Refusal::new(
                        "E:ip-modmul-error-invalid",
                        RefusalClass::Rejection,
                        "rotation-pricing refusal: BeauregardPair QftDraper with certified synthesis bound requires error_budget > 0",
                    ));
                }
                let eps_per_rot = eps_rat.div_u128(rots)?;
                let rot_price = price_rotations(
                    RotationPricingMode::ConstructiveBound4Log10,
                    rots,
                    eps_per_rot.num.magnitude(),
                    &eps_per_rot.den,
                )?;
                if rot_price.total_t_ceil == 0 {
                    return Err(Refusal::new(
                        "E:rot-pricing-zero-t",
                        RefusalClass::Rejection,
                        "certified QftDraper rotation synthesis produced 0 T-gates",
                    ));
                }
                (
                    rot_price.total_t_ceil,
                    MetricBasis::Basis(eff_basis),
                    ExactRat::from_bigrat(&eps_per_rot),
                )
            } else {
                (0u128, MetricBasis::Unpriced, ExactRat::zero())
            }
        } else {
            (0u128, MetricBasis::Unpriced, ExactRat::zero())
        };
        let total_t_per_shot = arith_t.checked_add(t_rot_tot).ok_or_else(|| {
            Refusal::new(
                "E:arithmetic-overflow",
                RefusalClass::Limit,
                "ip_modmul total_t_per_shot overflow",
            )
        })?;

        let binding_sha = sha256_hex(serde_json::to_string(spec).unwrap_or_default().as_bytes());
        let clean_anc_total = ancilla_q
            .saturating_add(b10_delta_q)
            .saturating_add(b2_delta_q);

        let ty = SubroutineTy {
            domain: RegisterSig {
                pins: vec![RegisterPin {
                    name: "x".to_string(),
                    encoding: RegisterEncoding::CanonicalMod { modulus_bits: n },
                    width: n,
                    polarity: WirePolarity::InPlace,
                }],
            },
            codomain: RegisterSig {
                pins: vec![RegisterPin {
                    name: "x_out".to_string(),
                    encoding: RegisterEncoding::CanonicalMod { modulus_bits: n },
                    width: n,
                    polarity: WirePolarity::InPlace,
                }],
            },
            context: ContextAlgebra {
                supports_coherent_control: !is_gidney_slot
                    && spec.variant != IpModMulVariant::DialogApprox
                    && spec.global_phase_exact,
                global_phase_exact: spec.global_phase_exact,
                supports_adjoint: !is_gidney_slot,
                uses_midcircuit_mx: is_gidney_slot,
                phase_verifier: if is_gidney_slot {
                    PhaseVerifierKind::F2SymbolicAll2M
                } else {
                    PhaseVerifierKind::None
                },
            },
            ancilla: AncillaDiscipline {
                clean_peak: clean_anc_total,
                clean_disjoint: clean_anc_total,
                dirty_borrowed: opts.avail_dirty,
                catalytic_resident: cat_ccx_q,
                measured_scratch: if is_gidney_slot { ancilla_q } else { 0 },
                restoration_verified: spec.dirty_ancilla_restored,
            },
            error: ErrorChannel {
                theta_op: spec.error_budget.clone(),
                rot_count: rots,
                eps_rot: eps_rot_exact,
                ..ErrorChannel::exact_zero()
            },
            cost: CostAlgebra {
                and_pairs,
                toffoli_ccx,
                t_single: b2_delta_t,
                rotations: rots,
                t_rot_num: t_rot_tot.to_string(),
                t_rot_den: "1".to_string(),
                clifford_1q: 0,
                clifford_2q: tofs_or_ands.saturating_mul(2),
                meas_mx: if is_gidney_slot { tofs_or_ands } else { 0 },
                live_q,
                disjoint_q: peak_q,
                forward_extent_q: peak_q,
                c_post: "UNPRICED".to_string(),
                bases: MetricBasisVec {
                    t_arith: MetricBasis::Basis(eff_basis),
                    t_rot: t_rot_basis,
                    live_q: MetricBasis::Basis(eff_basis),
                    disjoint_q: MetricBasis::Basis(eff_basis),
                    clifford_2q: MetricBasis::Basis(eff_basis),
                    err: MetricBasis::Basis(eff_basis),
                    p_keep: MetricBasis::Basis(eff_basis),
                    c_post: MetricBasis::Unpriced,
                },
            },
            cert: AssuranceCert {
                grade: eff_grade,
                ceiling: honest_max,
                used_fallback: false,
                kernel_crate: "forshor-kernel-ip-modmul".to_string(),
                binding_sha256: binding_sha,
            },
        };
        ty.validate()?;

        let variant_name = match spec.variant {
            IpModMulVariant::BeauregardPair => "beauregard_pair",
            IpModMulVariant::DialogExact => "dialog_exact",
            IpModMulVariant::DialogApprox => "dialog_approx",
        };
        let plan_sha = sha256_hex(&serde_json::to_vec(&ty).expect("SubroutineTy serializes"));
        let output = ModMulEvalOutput {
            provider_id: IP_MODMUL_PROVIDER_ID.to_string(),
            variant: spec.variant,
            width_bits: n,
            live_q,
            disjoint_q: peak_q,
            and_pairs,
            toffoli_ccx,
            rotations: rots,
            effective_error: spec.error_budget.clone(),
            cert: SubroutineCert {
                schema: SUBROUTINE_CERT_SCHEMA.to_string(),
                provider_id: IP_MODMUL_PROVIDER_ID.to_string(),
                implementation_rev: IP_MODMUL_IMPL_REV.to_string(),
                variant: variant_name.to_string(),
                ty,
                plan_sha256: plan_sha,
                notes: guards.clone(),
            },
            tree: Some(tree.clone()),
        };
        validate_modmul_contract_with_small_witness(req, &output, is_small)?;

        Ok(IpModMulDesign {
            tree,
            registry,
            detailed: IpModMulDetailedOutput {
                output,
                ancilla_q,
                b2_delta_q,
                b2_delta_t,
                b10_delta_q,
                touched_extreg_qubits: touched_total,
                total_t_per_shot,
                honest_max_assurance: honest_max,
                honest_cost_basis: eff_basis,
                verus_guards_invoked: guards,
            },
        })
    }

    /// Evaluate an in-place modular multiplication request through ALL live Layer-1 Verus checks
    /// and the default `AdderSlot` (`GidneyAdderSlot` when `uses_midcircuit_mx`, else `CuccaroAdderSlot`).
    pub fn evaluate_detailed(
        &self,
        req: &ModMulEvalRequest,
        opts: IpModMulOptions,
    ) -> Result<IpModMulDetailedOutput, Refusal> {
        let slot: &dyn AdderSlot = if req.spec.uses_midcircuit_mx {
            &GIDNEY_ADDER_SLOT
        } else {
            &CUCCARO_ADDER_SLOT
        };
        Ok(self.evaluate_with_adder(req, slot, opts)?.detailed)
    }
}

impl ModMulSlot for IpModMulProvider {
    fn slot_id(&self) -> &'static str {
        "ip_modmul_slot"
    }

    fn supports_variant(&self, _variant: IpModMulVariant) -> bool {
        true
    }

    fn evaluate_modmul(&self, req: &ModMulEvalRequest) -> Result<ModMulEvalOutput, Refusal> {
        Ok(self
            .evaluate_detailed(req, IpModMulOptions::default())?
            .output)
    }
}

// --- QuantumSubroutineProvider implementation for generic consumer compatibility ---

fn emit_single_phase(gates: &mut Vec<ElementaryGate>, wire: u32, num: i128, mut den_exp: u32) {
    if den_exp == 0 {
        return;
    }
    let m = 1i128 << den_exp;
    let mut r = num.rem_euclid(m);
    if r == 0 {
        return;
    }
    while den_exp > 0 && (r & 1) == 0 {
        r >>= 1;
        den_exp -= 1;
    }
    if den_exp == 0 || r == 0 {
        return;
    }
    if den_exp == 1 {
        gates.push(ElementaryGate::Z(wire));
    } else if den_exp == 2 {
        if r == 1 {
            gates.push(ElementaryGate::S(wire));
        } else if r == 3 {
            gates.push(ElementaryGate::Sdg(wire));
        }
    } else if den_exp == 3 {
        match r {
            1 => gates.push(ElementaryGate::T(wire)),
            3 => {
                gates.push(ElementaryGate::S(wire));
                gates.push(ElementaryGate::T(wire));
            }
            5 => {
                gates.push(ElementaryGate::Z(wire));
                gates.push(ElementaryGate::T(wire));
            }
            7 => gates.push(ElementaryGate::Tdg(wire)),
            _ => {}
        }
    } else {
        gates.push(ElementaryGate::PhaseDyadic {
            wire,
            num: r as i64,
            den_exp,
        });
    }
}

fn emit_cphase(gates: &mut Vec<ElementaryGate>, ctrl: u32, target: u32, num: i128, den_exp: u32) {
    if den_exp == 0 || num.rem_euclid(1i128 << den_exp) == 0 {
        return;
    }
    let half_d = den_exp + 1;
    emit_single_phase(gates, ctrl, num, half_d);
    emit_single_phase(gates, target, num, half_d);
    gates.push(ElementaryGate::Cx { ctrl, target });
    emit_single_phase(gates, target, -num, half_d);
    gates.push(ElementaryGate::Cx { ctrl, target });
}

fn emit_ccphase(
    gates: &mut Vec<ElementaryGate>,
    ctrl: u32,
    xw: u32,
    zw: u32,
    num: i128,
    den_exp: u32,
) {
    if den_exp == 0 || num.rem_euclid(1i128 << den_exp) == 0 {
        return;
    }
    let half_d = den_exp + 1;
    emit_cphase(gates, ctrl, xw, num, half_d);
    emit_single_phase(gates, zw, num, half_d);
    gates.push(ElementaryGate::Ccx {
        ctrl0: ctrl,
        ctrl1: xw,
        target: zw,
    });
    emit_single_phase(gates, zw, -num, half_d);
    gates.push(ElementaryGate::Ccx {
        ctrl0: ctrl,
        ctrl1: xw,
        target: zw,
    });
}

impl QuantumSubroutineProvider for IpModMulProvider {
    fn key(&self) -> &'static str {
        "ip_modmul"
    }

    fn provider_id(&self) -> &'static str {
        IP_MODMUL_PROVIDER_ID
    }

    fn implementation_rev(&self) -> &'static str {
        IP_MODMUL_IMPL_REV
    }

    fn supports(&self, kind: SubroutineKind) -> bool {
        matches!(kind, SubroutineKind::ControlledModMulStep)
    }

    fn synthesize(&self, req: &SubroutineRequest) -> Result<SubroutinePlan, SubroutineRefusal> {
        if !self.supports(req.kind) {
            return Err(SubroutineRefusal::UnsupportedKind {
                key: self.key().to_string(),
                kind: req.kind,
            });
        }
        let _ = req.validate()?;
        if req.modulus >= 3 && (req.modulus % 2) == 1 && req.multiplier > 0 && req.multiplier < req.modulus {
            if Self::check_unit_multiplier(req.modulus, req.multiplier).is_err() {
                return Err(SubroutineRefusal::InvalidRequest {
                    reason: "modmul_nonunit_multiplier".to_string(),
                });
            }
        }
        let eff_num: i128 = match req.direction {
            SubroutineDirection::Forward => req.angle_num as i128,
            SubroutineDirection::Adjoint => -(req.angle_num as i128),
        };
        let mut gates = Vec::new();
        for (i, &xw) in req.target_wires.iter().enumerate() {
            for (j, &zw) in req.work_wires.iter().enumerate() {
                let shift = (i + j) as u32;
                if shift >= req.angle_den_exp {
                    continue;
                }
                let eff_d = req.angle_den_exp - shift;
                match (req.control, req.ancilla_wires.first().copied()) {
                    (ControlMode::Uncontrolled, Some(anc)) => {
                        gates.push(ElementaryGate::Ccx {
                            ctrl0: xw,
                            ctrl1: zw,
                            target: anc,
                        });
                        emit_single_phase(&mut gates, anc, eff_num, eff_d);
                        gates.push(ElementaryGate::Ccx {
                            ctrl0: xw,
                            ctrl1: zw,
                            target: anc,
                        });
                    }
                    (ControlMode::Uncontrolled, None) => {
                        emit_cphase(&mut gates, xw, zw, eff_num, eff_d);
                    }
                    (ControlMode::CoherentControl { ctrl_wire }, Some(anc)) => {
                        gates.push(ElementaryGate::Ccx {
                            ctrl0: xw,
                            ctrl1: zw,
                            target: anc,
                        });
                        emit_cphase(&mut gates, ctrl_wire, anc, eff_num, eff_d);
                        gates.push(ElementaryGate::Ccx {
                            ctrl0: xw,
                            ctrl1: zw,
                            target: anc,
                        });
                    }
                    (ControlMode::CoherentControl { ctrl_wire }, None) => {
                        emit_ccphase(&mut gates, ctrl_wire, xw, zw, eff_num, eff_d);
                    }
                }
            }
        }
        let mut plan = SubroutinePlan {
            provider_id: self.provider_id(),
            implementation_rev: self.implementation_rev(),
            direction: req.direction,
            control: req.control,
            gates,
            live_q: 0,
            disjoint_q: 0,
            ancilla_used: 0,
            t_exact: 0,
            toffoli_count: 0,
            rotation_count: 0,
            clifford_count: 0,
            error_units_2_128: 0,
        };
        let rec = plan.recount(req)?;
        plan.live_q = rec.live_q;
        plan.disjoint_q = rec.disjoint_q;
        plan.ancilla_used = rec.ancilla_used;
        plan.t_exact = rec.t_exact;
        plan.toffoli_count = rec.toffoli_count;
        plan.rotation_count = rec.rotation_count;
        plan.clifford_count = rec.clifford_count;
        Ok(plan)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use forshor_schema::{ExtReg, IpModMulSpec, IP_MODMUL_SCHEMA};

    fn dialog_exact_req(n: u64) -> ModMulEvalRequest {
        ModMulEvalRequest {
            spec: IpModMulSpec {
                schema: IP_MODMUL_SCHEMA.to_string(),
                variant: IpModMulVariant::DialogExact,
                operand_width_n: n,
                ext_reg: ExtReg {
                    active: vec![1, 2],
                    reserve: vec![3, 4],
                },
                error_budget: ExactRat::zero(),
                under_coherent_control: true,
                under_adjoint: false,
                uses_midcircuit_mx: false,
                global_phase_exact: true,
                dirty_ancilla_restored: true,
                cost_basis: CostBasis::Exact,
                claimed_assurance: AssuranceGrade::S5,
            },
            multiplier_is_unit: true,
            claimed_assurance: AssuranceGrade::S5,
        }
    }

    #[test]
    fn pc_a8_dialog_exact_approx_beauregard_and_bridges() {
        let p = IpModMulProvider::new();
        assert!(IpModMulProvider::check_small_unit_witness(15, 7, 13));
        assert!(!IpModMulProvider::check_small_unit_witness(15, 5, 3));

        for n in [128u64, 2048, 16_384] {
            let out = p.evaluate_modmul(&dialog_exact_req(n)).unwrap();
            assert_eq!(out.width_bits, n);
            assert_eq!(out.live_q, 4 * n + 5);
            assert_eq!(out.disjoint_q, 4 * n + 6);
            assert_eq!(
                out.toffoli_ccx,
                14u128 * u128::from(n) * (2u128 * u128::from(n) - 1)
            );
            assert_eq!(recount_tree_adders(out.tree.as_ref().unwrap()), out.toffoli_ccx);
        }

        // reserve (+4 Q) + dirty-adder bridge (+1 Q) additive billing check (with explicit non-tautological bridge flags)!
        let det = p
            .evaluate_detailed(
                &dialog_exact_req(2048),
                IpModMulOptions {
                    b10_reserve_extra: 4,
                    apply_b2_bridge: true,
                    b2_t_prim: 100,
                    b2_t_copy_cnot: 0,
                    b2_t_compare_sub_mod: 40,
                    b2_inside_outer_ctrl: Some(true),
                    b2_output_canonical_mod_n: Some(true),
                    ..Default::default()
                },
            )
            .unwrap();
        assert_eq!(det.b10_delta_q, 4);
        assert_eq!(det.b2_delta_q, 1);
        assert_eq!(det.b2_delta_t, 240);
        assert_eq!(det.output.live_q, 4 * 2048 + 5 + 4 + 1);
        assert_eq!(det.total_t_per_shot, 4 * det.output.toffoli_ccx + 240);

        // DialogApprox (uncontrolled, Cuccaro -> S4/BOUND) & BeauregardPair (QFT Draper, S4/BOUND)
        let mut approx = dialog_exact_req(2048);
        approx.spec.variant = IpModMulVariant::DialogApprox;
        approx.spec.under_coherent_control = false;
        approx.spec.error_budget = ExactRat::from_u128(1, 100_000).unwrap();
        approx.spec.cost_basis = CostBasis::Bound;
        approx.spec.claimed_assurance = AssuranceGrade::S4;
        approx.claimed_assurance = AssuranceGrade::S4;
        assert!(p.evaluate_modmul(&approx).is_ok());

        let mut beau = dialog_exact_req(2048);
        beau.spec.variant = IpModMulVariant::BeauregardPair;
        beau.spec.error_budget = ExactRat::from_u128(1, 1000).unwrap();
        beau.spec.cost_basis = CostBasis::Bound;
        beau.spec.claimed_assurance = AssuranceGrade::S4;
        beau.claimed_assurance = AssuranceGrade::S4;
        let det_b = p
            .evaluate_detailed(
                &beau,
                IpModMulOptions {
                    use_qft_draper: true,
                    has_certified_synthesis_bound: true,
                    ..Default::default()
                },
            )
            .unwrap();
        assert_eq!(det_b.output.live_q, 2 * 2048 + 3);
        assert!(det_b.output.rotations > 0);
        assert!(det_b.total_t_per_shot > det_b.output.rotations * 14);
        assert_ne!(det_b.output.cert.ty.cost.t_rot_num, "0");
    }

    #[test]
    fn nc_a8_b10_b2_refused_fail_closed() {
        let p = IpModMulProvider::new();
        let mut aliased = dialog_exact_req(2048);
        aliased.spec.ext_reg.reserve.push(1);
        assert_eq!(
            p.evaluate_modmul(&aliased).unwrap_err().code,
            "E:reserve-register-alias"
        );

        let mut bad_w = dialog_exact_req(127);
        assert_eq!(
            p.evaluate_modmul(&bad_w).unwrap_err().code,
            "E:ip-modmul-width-range"
        );
        bad_w.spec.operand_width_n = 16_385;
        assert_eq!(
            p.evaluate_modmul(&bad_w).unwrap_err().code,
            "E:ip-modmul-width-range"
        );

        let mut minus_i = dialog_exact_req(2048);
        minus_i.spec.global_phase_exact = false;
        assert_eq!(
            p.evaluate_modmul(&minus_i).unwrap_err().code,
            "E:global-phase-minus-i"
        );
    }

    #[test]
    fn nc_l1_c05_h02_m02_m07_ip_modmul_regressions() {
        let p = IpModMulProvider::new();

        assert_eq!(map_kernel_grade(5), AssuranceGrade::S5);
        assert_eq!(map_kernel_grade(6), AssuranceGrade::S0);
        assert_eq!(map_kernel_grade(255), AssuranceGrade::S0);

        let req = dialog_exact_req(2048);
        assert_eq!(
            p.evaluate_detailed(
                &req,
                IpModMulOptions {
                    apply_b2_bridge: true,
                    b2_output_canonical_mod_n: Some(true),
                    ..Default::default()
                },
            )
            .unwrap_err()
            .code,
            "E:dirty-garbage-leak"
        );
        assert_eq!(
            p.evaluate_detailed(
                &req,
                IpModMulOptions {
                    apply_b2_bridge: true,
                    b2_inside_outer_ctrl: Some(true),
                    ..Default::default()
                },
            )
            .unwrap_err()
            .code,
            "E:encoding-mismatch"
        );

        let mut approx_mx = dialog_exact_req(2048);
        approx_mx.spec.variant = IpModMulVariant::DialogApprox;
        approx_mx.spec.under_coherent_control = false;
        approx_mx.spec.uses_midcircuit_mx = true;
        approx_mx.spec.error_budget = ExactRat::from_u128(1, 100_000).unwrap();
        approx_mx.spec.cost_basis = CostBasis::Bound;
        approx_mx.spec.claimed_assurance = AssuranceGrade::S4;
        approx_mx.claimed_assurance = AssuranceGrade::S4;
        assert_eq!(
            p.evaluate_modmul(&approx_mx).unwrap_err().code,
            "E:assurance-promotion"
        );
        approx_mx.spec.cost_basis = CostBasis::Model;
        approx_mx.spec.claimed_assurance = AssuranceGrade::S2;
        approx_mx.claimed_assurance = AssuranceGrade::S2;
        let det_mx = p
            .evaluate_detailed(&approx_mx, IpModMulOptions::default())
            .unwrap();
        assert_eq!(det_mx.output.live_q, 4 * 2048 + 4);
        assert_eq!(det_mx.output.disjoint_q, 5 * 2048 + 4);
        assert_eq!(det_mx.honest_max_assurance, AssuranceGrade::S2);
        assert_eq!(det_mx.honest_cost_basis, CostBasis::Model);

        let mut beau_zero = dialog_exact_req(2048);
        beau_zero.spec.variant = IpModMulVariant::BeauregardPair;
        beau_zero.spec.error_budget = ExactRat::zero();
        beau_zero.spec.cost_basis = CostBasis::Bound;
        beau_zero.spec.claimed_assurance = AssuranceGrade::S4;
        beau_zero.claimed_assurance = AssuranceGrade::S4;
        assert_eq!(
            p.evaluate_detailed(
                &beau_zero,
                IpModMulOptions {
                    use_qft_draper: true,
                    has_certified_synthesis_bound: true,
                    ..Default::default()
                },
            )
            .unwrap_err()
            .code,
            "E:ip-modmul-error-invalid"
        );

        let det_clean = p
            .evaluate_detailed(&req, IpModMulOptions::default())
            .unwrap();
        let det_cat = p
            .evaluate_detailed(
                &req,
                IpModMulOptions {
                    use_catalyzed_ccx_ancilla: true,
                    ..Default::default()
                },
            )
            .unwrap();
        assert_eq!(det_clean.total_t_per_shot, 4 * det_clean.output.toffoli_ccx);
        assert_eq!(det_cat.total_t_per_shot, 4 * det_cat.output.toffoli_ccx);
        assert_eq!(det_cat.output.live_q, det_clean.output.live_q + 1);
    }
}

#[cfg(test)]
mod oracle_parity_tests;
