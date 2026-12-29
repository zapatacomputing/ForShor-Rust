//! Layer-2 provider: dirty-borrow Takahashi/HRS in-place modular constant adder
//! (`takahashi_dirty` behind `AdderSlot` and `NodeCostProvider`).
//!
//! Prices the HRS dirty-borrow controlled modular constant adder using the single
//! verified census kernel `dirty_adder::ctrl_mod_add_ub` and the single T-per-Toffoli
//! pricer `forshor_cost::toffoli::toffoli_cost`.
//!
//! Hard invariants:
//!   - `#![forbid(unsafe_code)]`, zero floats, zero sibling-provider dependencies.
//!   - No self-declared delta fields (`b2_t_*`, `b3_bridge_delta_q`, etc. refused).
//!   - `dirty_target_toffoli` is mandatory (`clean_helper_4t` or `ancilla_free_7t`); no default.
//!   - Price depends on modulus bit-width `n` alone (`128 <= n <= 16384`), never on `N`.
//!   - No S/S† phase fixup: the HRS/TTK dirty-borrow adder is a phase-free permutation.
#![forbid(unsafe_code)]

use dirty_adder::{ctrl_mod_add_ub, offset_ub};
use forshor_components::{
    AdderSlot, AdderSlotOutput, Ctx, NodeCostProvider, NodePrice, NodeShape,
};
use forshor_schema::cost::Cost;
use forshor_schema::toffoli::{toffoli_cost, ToffoliVariant};
use forshor_schema::{
    Node, OrderFindingGeometry, QuantumOpKind, Rational, Refusal, RefusalClass, VerdictClass,
};
use serde_json::Value;
use std::collections::BTreeMap;

/// Provider and option identifier registered in the design tree and rule table.
pub const TAKAHASHI_DIRTY_OPTION_ID: &str = "adder.takahashi_dirty";
/// Slot identifier returned by `AdderSlot::slot_id`.
pub const TAKAHASHI_DIRTY_SLOT_ID: &str = "takahashi_dirty";

/// Refusal emitted by `price_ctrl_mod_add` and node evaluation, carrying `code`, `class`, and `fix`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TakahashiDirtyRefusal {
    pub code: String,
    pub class: String,
    pub message: String,
    pub fix: String,
}

impl TakahashiDirtyRefusal {
    pub fn rule(code: impl Into<String>, message: impl Into<String>, fix: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            class: VerdictClass::Rule.as_str().to_string(),
            message: message.into(),
            fix: fix.into(),
        }
    }

    pub fn limit(code: impl Into<String>, message: impl Into<String>, fix: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            class: VerdictClass::Limit.as_str().to_string(),
            message: message.into(),
            fix: fix.into(),
        }
    }

    pub fn into_refusal(self) -> Refusal {
        let rc = if self.class == "limit" {
            RefusalClass::Limit
        } else {
            RefusalClass::Rejection
        };
        Refusal::new(self.code, rc, format!("{}: {}. Fix: {}", self.class, self.message, self.fix))
    }
}

/// Price one controlled modular constant addition at `geom` under dirty-target Toffoli
/// variant `v`, given `idle_borrowable` idle qubits at that point in the design fold.
///
/// - Toffoli count comes from `dirty_adder::ctrl_mod_add_ub(geom.n)`.
/// - T count and transient clean helper come from `forshor_cost::toffoli::toffoli_cost`.
/// - `peak_qubits` is `+1` clean comparison flag plus `helper_clean` (the transient clean
///   helper live during one Toffoli). The `n` borrowed dirty qubits are already live in the
///   enclosing circuit (`0` extra live qubits).
/// - `error_items` is empty (`Δε = 0`, exact reversible permutation).
pub fn price_ctrl_mod_add(
    geom: &OrderFindingGeometry,
    v: ToffoliVariant,
    idle_borrowable: u64,
) -> Result<Cost, TakahashiDirtyRefusal> {
    let n = u64::from(geom.n);
    if idle_borrowable < n {
        return Err(TakahashiDirtyRefusal::rule(
            "dirty_borrow_short",
            "the dirty-borrow adder needs at least n idle qubits to borrow at this point of the design",
            format!(
                "takahashi_dirty at n = {n} needs {n} idle qubits to borrow; {idle_borrowable} are idle (shortfall {}). Choose an adder that needs no dirty borrow (`cuccaro` or `gidney`) or widen the idle register pool",
                n - idle_borrowable
            ),
        ));
    }
    let toffoli = ctrl_mod_add_ub(u128::from(geom.n)).ok_or_else(|| {
        TakahashiDirtyRefusal::limit(
            "E:cost-overflow",
            "dirty-borrow adder Toffoli census overflowed 128 bits",
            "lower the operand width `n` so the Toffoli census fits in 128 bits",
        )
    })?;
    let tc = toffoli_cost(toffoli, v).ok_or_else(|| {
        TakahashiDirtyRefusal::limit(
            "E:cost-overflow",
            "dirty-borrow adder T count overflowed 128 bits",
            "lower the operand width `n` so the T count fits in 128 bits",
        )
    })?;
    let peak_qubits = 1u64.checked_add(tc.helper_clean).ok_or_else(|| {
        TakahashiDirtyRefusal::limit(
            "E:cost-overflow",
            "dirty-borrow adder qubit peak overflowed 64 bits",
            "lower the operand width `n`",
        )
    })?;
    Ok(Cost {
        t_exact: Rational::from_int(tc.t),
        toffoli,
        peak_qubits,
        error_items: Vec::new(),
        leaf_items: Vec::new(),
    })
}

/// Parse a `takahashi_dirty` adder node JSON object, enforcing:
/// - no unknown / self-declared delta fields (`unknown_field`),
/// - explicit `dirty_target_toffoli` (`toffoli_variant_required`),
/// - no register aliasing (`register_alias`),
/// - dirty ancilla restoration (`dirty_garbage_leak`),
/// - canonical mod-N output (`encoding_mismatch`).
pub fn parse_adder_node_json(
    obj: &serde_json::Map<String, Value>,
) -> Result<ToffoliVariant, TakahashiDirtyRefusal> {
    const ALLOWED_KEYS: &[&str] = &[
        "adder",
        "dirty_target_toffoli",
        "width",
        "idle_borrowable",
        "restore",
        "borrowed_aliases_target",
        "borrowed_aliases_flag",
        "output_canonical_mod_n",
        "modulus",
    ];
    for k in obj.keys() {
        if !ALLOWED_KEYS.contains(&k.as_str()) {
            return Err(TakahashiDirtyRefusal::rule(
                "unknown_field",
                format!("unknown or self-declared field `{k}` on takahashi_dirty adder node"),
                format!("remove `{k}`; bridge costs are derived from geometry and never self-declared"),
            ));
        }
    }
    if let Some(adder_str) = obj.get("adder").and_then(Value::as_str) {
        if adder_str == "gidney" {
            return Err(TakahashiDirtyRefusal::rule(
                "measure_under_control",
                "a measurement sits under a control, which a coherent circuit cannot do",
                "move the measurement outside the controlled part, or use `takahashi_dirty` or `cuccaro` under coherent control",
            ));
        }
        if adder_str != TAKAHASHI_DIRTY_SLOT_ID && adder_str != TAKAHASHI_DIRTY_OPTION_ID {
            return Err(TakahashiDirtyRefusal::rule(
                "adder_unavailable",
                format!("unknown adder `{adder_str}` on takahashi_dirty provider"),
                "set `adder` to `takahashi_dirty`",
            ));
        }
    }
    if obj.get("borrowed_aliases_target") == Some(&Value::Bool(true))
        || obj.get("borrowed_aliases_flag") == Some(&Value::Bool(true))
    {
        return Err(TakahashiDirtyRefusal::rule(
            "register_alias",
            "the borrowed dirty register aliases the target register or the comparison flag",
            "borrow only idle registers that are disjoint from both the target register `x` and the comparison flag",
        ));
    }
    if obj.get("restore") == Some(&Value::Bool(false)) {
        return Err(TakahashiDirtyRefusal::rule(
            "dirty_garbage_leak",
            "a borrowed-ancilla adder must restore every borrowed dirty qubit to its initial state",
            "set `restore` to `true` (or omit it) so both carry sweeps and both offset halves restore the borrowed register",
        ));
    }
    if obj.get("output_canonical_mod_n") == Some(&Value::Bool(false)) {
        return Err(TakahashiDirtyRefusal::rule(
            "encoding_mismatch",
            "the modular adder leaves its output outside the canonical `[0, N)` range",
            "keep the full four-step HRS modular reduction so the output is reduced modulo `N`",
        ));
    }
    let var_val = obj.get("dirty_target_toffoli").ok_or_else(|| {
        TakahashiDirtyRefusal::rule(
            "toffoli_variant_required",
            "the dirty-target adder requires an explicit `dirty_target_toffoli` variant (`clean_helper_4t` or `ancilla_free_7t`)",
            "add `\"dirty_target_toffoli\": \"clean_helper_4t\"` or `\"dirty_target_toffoli\": \"ancilla_free_7t\"` to the adder node",
        )
    })?;
    serde_json::from_value::<ToffoliVariant>(var_val.clone()).map_err(|_| {
        TakahashiDirtyRefusal::rule(
            "toffoli_variant_required",
            "the `dirty_target_toffoli` value is not a recognized dirty-target Toffoli variant",
            "set `dirty_target_toffoli` to `\"clean_helper_4t\"` or `\"ancilla_free_7t\"`",
        )
    })
}

/// Price a JSON adder node at geometry `geom` and idle borrowable qubits `idle_borrowable`.
/// Notice that any `modulus` key in the JSON is ignored for pricing: the price depends on
/// `geom.n` alone.
pub fn price_adder_node_json(
    node_json: &Value,
    geom: &OrderFindingGeometry,
    idle_borrowable: u64,
) -> Result<Cost, TakahashiDirtyRefusal> {
    let obj = node_json.as_object().ok_or_else(|| {
        TakahashiDirtyRefusal::rule(
            "object_required",
            "adder node must be a JSON object",
            "write the adder node as `{\"adder\": \"takahashi_dirty\", \"dirty_target_toffoli\": ...}`",
        )
    })?;
    let variant = parse_adder_node_json(obj)?;
    price_ctrl_mod_add(geom, variant, idle_borrowable)
}

/// `TakahashiDirtyAdder` implements `AdderSlot` and `NodeCostProvider`.
#[derive(Clone, Copy, Debug)]
pub struct TakahashiDirtyAdder {
    pub variant: ToffoliVariant,
}

impl TakahashiDirtyAdder {
    pub const fn new(variant: ToffoliVariant) -> Self {
        Self { variant }
    }
}

impl Default for TakahashiDirtyAdder {
    fn default() -> Self {
        Self {
            variant: ToffoliVariant::CleanHelper4T,
        }
    }
}

impl AdderSlot for TakahashiDirtyAdder {
    fn slot_id(&self) -> &'static str {
        TAKAHASHI_DIRTY_SLOT_ID
    }

    fn evaluate_adder(
        &self,
        width_bits: u64,
        is_controlled: bool,
    ) -> Result<AdderSlotOutput, Refusal> {
        if width_bits == 0 {
            return Err(TakahashiDirtyRefusal::rule(
                "width_out_of_range",
                "adder width_bits must be positive",
                "pass a positive operand width",
            )
            .into_refusal());
        }
        let tof_u128 = if is_controlled {
            ctrl_mod_add_ub(u128::from(width_bits))
        } else {
            offset_ub(u128::from(width_bits), false)
        }
        .ok_or_else(|| {
            TakahashiDirtyRefusal::limit(
                "E:cost-overflow",
                "dirty-borrow adder Toffoli count overflowed",
                "lower `width_bits`",
            )
            .into_refusal()
        })?;
        let tof_u64 = u64::try_from(tof_u128).map_err(|_| {
            TakahashiDirtyRefusal::limit(
                "E:cost-overflow",
                "dirty-borrow adder Toffoli count exceeds u64",
                "lower `width_bits`",
            )
            .into_refusal()
        })?;
        let tc = toffoli_cost(tof_u128, self.variant).ok_or_else(|| {
            TakahashiDirtyRefusal::limit(
                "E:cost-overflow",
                "dirty-borrow adder T count overflowed",
                "lower `width_bits`",
            )
            .into_refusal()
        })?;
        let ancilla = (if is_controlled { 1u64 } else { 0u64 })
            .checked_add(tc.helper_clean)
            .ok_or_else(|| {
                TakahashiDirtyRefusal::limit(
                    "E:cost-overflow",
                    "dirty-borrow adder ancilla count overflowed",
                    "lower `width_bits`",
                )
                .into_refusal()
            })?;
        Ok(AdderSlotOutput {
            op_kind: QuantumOpKind::CuccaroAdd,
            toffoli_and_per_add: tof_u64,
            ancilla_qubits: ancilla,
            borrowed_dirty_qubits: width_bits,
            toffoli_variant: Some(self.variant),
            rotations_per_add: 0,
            rot_t_per_rot: 0,
        })
    }
}

impl NodeCostProvider for TakahashiDirtyAdder {
    fn id(&self) -> &'static str {
        TAKAHASHI_DIRTY_OPTION_ID
    }

    fn shape(&self, node: &Node) -> Result<NodeShape, Refusal> {
        let map: serde_json::Map<String, Value> =
            node.params.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
        let _ = parse_adder_node_json(&map).map_err(TakahashiDirtyRefusal::into_refusal)?;
        let n = node
            .params
            .get("width")
            .and_then(Value::as_u64)
            .unwrap_or(2048);
        let tof = ctrl_mod_add_ub(u128::from(n)).ok_or_else(|| {
            TakahashiDirtyRefusal::limit(
                "E:cost-overflow",
                "dirty-borrow adder Toffoli census overflowed",
                "lower `width`",
            )
            .into_refusal()
        })?;
        Ok(NodeShape {
            rotations: 0,
            group: None,
            counts: BTreeMap::from([("toffoli".to_string(), tof)]),
        })
    }

    fn price(&self, node: &Node, ctx: &Ctx) -> Result<NodePrice, Refusal> {
        let map: serde_json::Map<String, Value> =
            node.params.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
        let variant =
            parse_adder_node_json(&map).map_err(TakahashiDirtyRefusal::into_refusal)?;
        let geom = match ctx.geometry {
            Some(g) => g,
            None => {
                let n = node
                    .params
                    .get("width")
                    .and_then(Value::as_u64)
                    .and_then(|w| u32::try_from(w).ok())
                    .unwrap_or(2048);
                OrderFindingGeometry::for_n(n).map_err(|e| {
                    Refusal::new(e.code(), RefusalClass::Rejection, e.to_string())
                })?
            }
        };
        // Idle borrowable qubits come from the fold/geometry register pool (or an explicit
        // fold-supplied idle_borrowable parameter in node.params for isolated node tests).
        let idle = node
            .params
            .get("idle_borrowable")
            .and_then(Value::as_u64)
            .unwrap_or(geom.work_w);
        let cost = price_ctrl_mod_add(&geom, variant, idle)
            .map_err(TakahashiDirtyRefusal::into_refusal)?;
        Ok(NodePrice {
            t: cost.t_exact,
            toffoli: cost.toffoli,
            peak: cost.peak_qubits,
            live: 1, // +1 clean comparison flag; helper_clean is transient during one Toffoli
            errors: Vec::new(),
            leaf: None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn takahashi_dirty_prices_n2048_both_variants() {
        let g = OrderFindingGeometry::for_n(2048).unwrap();
        let c7 = price_ctrl_mod_add(&g, ToffoliVariant::AncillaFree7T, 2048).unwrap();
        assert_eq!(
            (c7.toffoli, c7.t_exact.to_string(), c7.peak_qubits),
            (356_354, "2494478/1".into(), 1)
        );
        let c4 = price_ctrl_mod_add(&g, ToffoliVariant::CleanHelper4T, 2048).unwrap();
        assert_eq!(c4.t_exact.to_string(), "1425416/1");
        assert_eq!(c4.peak_qubits, 2); // +1 flag + 1 transient clean helper
        assert!(c4.error_items.is_empty());
    }

    #[test]
    fn takahashi_dirty_prices_at_width_bounds() {
        for (n, tof) in [(128u32, 14_082u128), (16384, 3_637_250)] {
            let g = OrderFindingGeometry::for_n(n).unwrap();
            assert_eq!(
                price_ctrl_mod_add(&g, ToffoliVariant::AncillaFree7T, n as u64)
                    .unwrap()
                    .toffoli,
                tof
            );
        }
    }

    #[test]
    fn takahashi_dirty_borrow_short_refuses_with_fix() {
        let g = OrderFindingGeometry::for_n(128).unwrap();
        let r = price_ctrl_mod_add(&g, ToffoliVariant::AncillaFree7T, 127).unwrap_err();
        assert_eq!((r.code.as_str(), r.class.as_str()), ("dirty_borrow_short", "rule"));
        assert!(r.fix.contains("needs 128 idle qubits to borrow; 127 are idle"));
    }

    #[test]
    fn takahashi_dirty_requires_variant() {
        let g = OrderFindingGeometry::for_n(2048).unwrap();
        let node = json!({"adder": "takahashi_dirty"});
        let r = price_adder_node_json(&node, &g, 2048).unwrap_err();
        assert_eq!((r.code.as_str(), r.class.as_str()), ("toffoli_variant_required", "rule"));
    }

    #[test]
    fn takahashi_dirty_refuses_self_declared_delta() {
        let g = OrderFindingGeometry::for_n(2048).unwrap();
        for bad_key in [
            "b2_t_prim",
            "b3_bridge_delta_q",
            "f2_phase_fixup_ands",
            "b10_reserve_extra",
            "uses_disjoint_reserve",
            "claimed_workspace_peak",
        ] {
            let node = json!({
                "adder": "takahashi_dirty",
                "dirty_target_toffoli": "clean_helper_4t",
                bad_key: 100
            });
            let r = price_adder_node_json(&node, &g, 2048).unwrap_err();
            assert_eq!((r.code.as_str(), r.class.as_str()), ("unknown_field", "rule"));
        }
    }

    #[test]
    fn bridge_price_independent_of_modulus() {
        let g = OrderFindingGeometry::for_n(2048).unwrap();
        let n1 = json!({
            "adder": "takahashi_dirty",
            "dirty_target_toffoli": "ancilla_free_7t",
            "modulus": "32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448283120630877367300996091750197750389652106796057638384067568276792218642619756161838094338476170470581645852036305042887575891541065808607552399123930385521914333389668342420684974786564569494856176035326322058077805659331026192708460314150258592864177116725943603718461857357598351152301645904403697613233287231227125684710820209725157101726931323469678542580656697935045997268352998638215525166389437335543602135433229604645318478604952148193555853611059596230659"
        });
        let n2 = json!({
            "adder": "takahashi_dirty",
            "dirty_target_toffoli": "ancilla_free_7t",
            "modulus": "64634012142622014601429753377339903920888205339430968064260690855049310277735781786394402823045826927377435921843796038988239118300981842190176304772896566241261754734601992183500395500779304213592115276768135136553584437285239512323676188676952340941163291704072610085775151783082131617215104798247860771043828666779336684841369949573129138989712352070652644116155611318662052385416920628300517185728354233451887207436923714715196702304603291808807395226466574462454251369421640419450314203453862646939357085161313395870091994536705997276431050332778874671087204270866459209290636957209904296387111707222119192461317"
        });
        let c1 = price_adder_node_json(&n1, &g, 2048).unwrap();
        let c2 = price_adder_node_json(&n2, &g, 2048).unwrap();
        assert_eq!(
            serde_json::to_vec(&c1).unwrap(),
            serde_json::to_vec(&c2).unwrap()
        );
    }

    #[test]
    fn negative_controls_alias_restore_encoding_and_gidney_ctrl() {
        let g = OrderFindingGeometry::for_n(2048).unwrap();
        let alias = json!({
            "adder": "takahashi_dirty",
            "dirty_target_toffoli": "clean_helper_4t",
            "borrowed_aliases_target": true
        });
        assert_eq!(
            price_adder_node_json(&alias, &g, 2048).unwrap_err().code,
            "register_alias"
        );
        let leak = json!({
            "adder": "takahashi_dirty",
            "dirty_target_toffoli": "clean_helper_4t",
            "restore": false
        });
        assert_eq!(
            price_adder_node_json(&leak, &g, 2048).unwrap_err().code,
            "dirty_garbage_leak"
        );
        let enc = json!({
            "adder": "takahashi_dirty",
            "dirty_target_toffoli": "clean_helper_4t",
            "output_canonical_mod_n": false
        });
        assert_eq!(
            price_adder_node_json(&enc, &g, 2048).unwrap_err().code,
            "encoding_mismatch"
        );
        let gidney = json!({
            "adder": "gidney",
            "dirty_target_toffoli": "clean_helper_4t"
        });
        assert_eq!(
            price_adder_node_json(&gidney, &g, 2048).unwrap_err().code,
            "measure_under_control"
        );
    }

    #[test]
    fn adder_slot_trait_reports_slot_id_and_counts() {
        let adder = TakahashiDirtyAdder::new(ToffoliVariant::CleanHelper4T);
        assert_eq!(adder.slot_id(), "takahashi_dirty");
        let out = adder.evaluate_adder(2048, true).unwrap();
        assert_eq!(out.toffoli_and_per_add, 356_354);
        assert_eq!(out.ancilla_qubits, 2);
        assert_eq!(out.borrowed_dirty_qubits, 2048);
        assert_eq!(out.toffoli_variant, Some(ToffoliVariant::CleanHelper4T));
    }
}
