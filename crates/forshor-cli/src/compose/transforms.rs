//! Instance-dependent transformations are applied to one checked baseline.
//! Multiple families may select different products. No overlay sees a price
//! or workspace already changed by a different overlay.
use super::contract::PRODUCTS;
use super::extended::{
    assemble_hrs_ext, assemble_quotient_stream_ext, assemble_scratch_ext,
    assemble_split_step_compare_ext, is_extended_module, is_ptp, module_leaf_overlay, HrsSpec,
    MultiplierSpec,
};
use super::overlays::{
    apply_catalytic_ext, apply_kick_ext, apply_primitive_and_leaf, apply_provider_overlay,
    detect_module_overlays, LeafSpec, PrimitiveSpec, ProviderSpec,
};
use crate::json::{object, Object, Result};
use crate::size::algebra::{nat, small};
use forshor_components::{MultiplierSlotRequest, MultiplierTopologyRegistry};
use forshor_schema::{AssuranceGrade, ExponentSpec, OrderFindingGeometry};
use native_assembly::Tail;
use std::sync::OnceLock;
use num_bigint::BigUint as Nat;
use num_traits::{One, Zero};
use serde_json::{json, Value};

/// A component census that spent its operation budget is refused as such;
/// any other component failure keeps its own code.
fn census_or(error: &str, other: &'static str) -> &'static str {
    if error.contains(census_budget::EXCEEDED) {
        "census_budget_exceeded"
    } else {
        other
    }
}

fn integer(v: &Value) -> Result<u64> {
    v.as_u64().ok_or("transform_integer")
}

fn positive(v: &Value) -> Result<Nat> {
    let text = match v {
        Value::Number(n) => n.as_str(),
        Value::String(s) => s,
        _ => return Err("instance_integer"),
    };
    if text.is_empty()
        || text.len() > forshor_schema::geometry::limits::decimal_digits as usize
        || text.starts_with('0')
        || !text.bytes().all(|b| b.is_ascii_digit())
    {
        return Err("instance_integer");
    }
    text.parse().map_err(|_| "instance_integer")
}

/// The profile a request without a `multiplier` selector gets.
const DEFAULT_PROFILE: &str = "reference";

/// Every multiplier topology behind the slot; one line per provider.
fn multiplier_topologies() -> &'static MultiplierTopologyRegistry {
    static REGISTRY: OnceLock<MultiplierTopologyRegistry> = OnceLock::new();
    REGISTRY.get_or_init(|| {
        let mut registry = MultiplierTopologyRegistry::new();
        registry.register(Box::new(
            forshor_provider_multiplier_reference::ReferenceMultiplierProvider,
        ));
        registry.register(Box::new(
            forshor_provider_multiplier_split::SplitMultiplierProvider,
        ));
        registry.register(Box::new(
            forshor_provider_multiplier_quotient::QuotientMultiplierProvider,
        ));
        registry
    })
}

/// Assemble through the multiplier slot when a provider takes `profile` and the
/// widths form an order-finding geometry; `None` leaves the request to the
/// in-crate path. The geometry carries the standard `2n` exponent width; the
/// request's own exponent travels in `exponent`. A provider refusal keeps the
/// code the rule table registers.
#[allow(clippy::too_many_arguments)]
fn through_slot(
    profile: &str,
    roles: &Value,
    n: u32,
    w: u32,
    spec: &ExponentSpec,
    tail: Tail,
    fourier: &Value,
    multi_mode: bool,
) -> Option<Result<Value>> {
    let provider = multiplier_topologies().find(profile)?;
    let work_extra = u64::from(w).checked_sub(u64::from(n))?;
    let geom = OrderFindingGeometry::for_n_with(n, work_extra, u64::from(n).checked_mul(2)?).ok()?;
    let req = MultiplierSlotRequest {
        profile: profile.to_string(),
        geom,
        roles: roles.clone(),
        exponent: spec.clone(),
        tail,
        fourier: fourier.clone(),
        multi_mode,
        ancilla_free: false,
        claimed_assurance: AssuranceGrade::S0,
    };
    Some(provider.evaluate_multiplier(&req).map(|out| out.ledger).map_err(|refusal| {
        crate::rules_table::find_rule(&refusal.code)
            .map(|rule| rule.id)
            .unwrap_or("assembly_geometry_or_count_limit")
    }))
}

fn extended(req: &Value) -> bool {
    is_extended_module(req)
}

fn is_ordinary_grow(req: &Value) -> bool {
    !extended(req) && req["overflow"] == "grow"
}

pub struct Selection {
    comparator: Option<Value>,
    hrs_spec: Option<HrsSpec>,
    multiplier: Option<MultiplierSpec>,
    modulus: Option<Nat>,
    base: Option<Nat>,
    bases: Option<(forshor_schema::GeneratorSchedule, Value)>,
    kicks: Value,
    catalysts: Value,
    fourier: Option<Value>,
    primitive: Option<PrimitiveSpec>,
    leaf: Option<LeafSpec>,
    provider: Option<ProviderSpec>,
    module_b2: bool,
    module_cma_allowances: Vec<String>,
    has_extended_roles: bool,
}

impl Selection {
    pub fn parse(msg: &Object, roles: &Value) -> Result<Self> {
        let primitive = msg.get("primitive").map(PrimitiveSpec::parse).transpose()?;
        let leaf = msg.get("leaf").map(LeafSpec::parse).transpose()?;
        if primitive.is_some() && leaf.is_some() {
            return Err("exclusive_primitive_leaf");
        }
        let provider = ProviderSpec::parse(msg)?;
        let (module_b2, module_cma_allowances) = detect_module_overlays(roles);
        // Refuse `provider` combined with `primitive`, `leaf`, or module-level overlay on step1/step5
        if provider.is_some() {
            if primitive.is_some() || leaf.is_some() {
                return Err("duplicate_transform_owner");
            }
            for step in ["step1", "step5"] {
                if module_leaf_overlay(&roles[step]).is_some() {
                    return Err("duplicate_transform_owner");
                }
            }
        }
        let has_extended_roles = roles
            .as_object()
            .is_some_and(|m| m.values().any(is_extended_module));
        let hrs_spec = msg.get("comparator").map(HrsSpec::parse).transpose()?;
        let multiplier = msg.get("multiplier").map(MultiplierSpec::parse).transpose()?;
        // Refuse HRS comparator combined with quotient_stream or split_step_compare.
        if hrs_spec.is_some() && multiplier.as_ref().is_some_and(|m| !m.is_reference()) {
            return Err("comparator_multiplier_conflict");
        }
        // quotient_stream eliminates the scratch register -> refuse fourier.scratch.
        if multiplier.as_ref().is_some_and(MultiplierSpec::is_quotient_stream)
            && msg
                .get("fourier")
                .and_then(Value::as_object)
                .is_some_and(|f| f.contains_key("scratch"))
        {
            return Err("quotient_has_no_scratch");
        }

        let mut result = Self {
            comparator: msg.get("comparator").cloned(),
            hrs_spec,
            multiplier,
            modulus: None,
            base: None,
            bases: None,
            kicks: Value::Null,
            catalysts: Value::Null,
            fourier: msg.get("fourier").cloned(),
            primitive,
            leaf,
            provider,
            module_b2,
            module_cma_allowances,
            has_extended_roles,
        };
        if let Some(selection) = &result.fourier {
            let choices = selection
                .as_object()
                .filter(|v| !v.is_empty())
                .ok_or("empty_fourier")?;
            if result.hrs() {
                if choices.contains_key("comparator") && choices.contains_key("scratch") {
                    return Err("duplicate_transform_owner");
                }
                let role_map = roles.as_object().ok_or("role_map")?;
                for (role, choice) in choices {
                    let active = match role.as_str() {
                        "data" | "work" | "scratch" | "comparator" => true,
                        "exponent" => role_map.contains_key("exponent"),
                        r if r
                            .strip_prefix("exponent_")
                            .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())) =>
                        {
                            role_map.contains_key(r) || role_map.contains_key("exponent")
                        }
                        _ => false,
                    };
                    if !active {
                        return Err("fourier_selector_or_inactive_role");
                    }
                    let parsed = native_driver12::parse(choice)
                        .map_err(|_| "fourier_selector_or_inactive_role")?;
                    // Check HRS cut vs Fourier conflicts eagerly at parse time (refuse all-cut families).
                    if let Some(hrs) = &result.hrs_spec {
                        let member_slots: &[&str] = match role.as_str() {
                            "work" => &["qft1", "qft5"],
                            "data" => &["qft2"],
                            "scratch" | "comparator" => {
                                &["cmpWide", "cmpCarry", "cmpAccum", "cmpLow"]
                            }
                            _ => &[],
                        };
                        let cut_count = member_slots
                            .iter()
                            .filter(|s| hrs.cuts.contains_key(**s))
                            .count();
                        if cut_count > 0 {
                            if cut_count == member_slots.len() {
                                return Err("duplicate_transform_owner");
                            }
                            match parsed {
                                native_driver12::Choice::Classic(_)
                                | native_driver12::Choice::Ct { .. } => {
                                    return Err("duplicate_transform_owner");
                                }
                                native_driver12::Choice::Band {
                                    allowance: Some(_), ..
                                }
                                | native_driver12::Choice::MbLinear {
                                    allowance: Some(_), ..
                                } => return Err("stacked_cut"),
                                _ => {}
                            }
                        }
                    }
                }
            } else {
                native_driver12::validate(roles, selection)
                    .map_err(|_| "fourier_selector_or_inactive_role")?;
            }
            for (role, choice) in choices {
                // Under HRS, scratch/comparator still owns site3 rotations even when catalytic,
                // and partially-cut roles retain their cut member's rotations!
                if result.hrs() {
                    if matches!(role.as_str(), "scratch" | "comparator") {
                        continue;
                    }
                    if let Some(hrs) = &result.hrs_spec {
                        let role_cut = match role.as_str() {
                            "work" => hrs.cuts.contains_key("qft1") || hrs.cuts.contains_key("qft5"),
                            "data" => hrs.cuts.contains_key("qft2"),
                            _ => false,
                        };
                        if role_cut {
                            continue;
                        }
                    }
                }
                let no_rotations = choice["backend"] == "catalytic"
                    || (choice["choice"] == "classic"
                        && choice["m"].as_u64().is_some_and(|v| v <= 3))
                    || (choice["choice"] == "directCT" && choice["t"] == 1);
                if no_rotations {
                    if msg.get("shares_ppb").is_some_and(|v| v.get(role).is_some()) {
                        return Err("unused_share");
                    }
                    if msg.get("synthesis").is_some_and(|v| v.get(role).is_some()) {
                        return Err("inactive_synthesis_role");
                    }
                }
            }
        }
        let Some(input) = msg.get("transforms") else {
            return Ok(result);
        };
        let fields = object(
            input,
            &["modulus", "base", "bases", "selective_kick", "catalytic"],
        )?;
        if fields.contains_key("base") && fields.contains_key("bases") {
            return Err("conflicting_bases");
        }
        let n = positive(&input["modulus"])?;
        let a = fields.get("base").map(positive).transpose()?;
        let multi_bases = match fields.get("bases") {
            Some(v) => Some((
                forshor_schema::parse_bases(n.clone(), v).map_err(|_| "transform_base")?,
                v.clone(),
            )),
            None => None,
        };
        if !n.bit(0)
            || n.bits() < 2
            || n.bits() > forshor_schema::geometry::limits::MAX_MODULUS_BITS
        {
            return Err("transform_modulus");
        }
        let n_bits = u32::try_from(n.bits()).map_err(|_| "transform_modulus")?;
        let canon_n = forshor_schema::geometry::board_modulus_for_n(n_bits);
        let canon_a = forshor_schema::geometry::board_base(n_bits);
        let mut controlled = false;
        let mut selected = std::collections::BTreeSet::new();
        for method in ["selective_kick", "catalytic"] {
            let Some(raw) = fields.get(method) else {
                continue;
            };
            let options = raw
                .as_object()
                .filter(|m| !m.is_empty())
                .ok_or("empty_transform")?;
            let mut parsed = json!({});
            for (site, choice) in options {
                if !PRODUCTS.contains(&site.as_str()) {
                    return Err("transform_site");
                }
                if !selected.insert(site) {
                    return Err("duplicate_transform_owner");
                }
                let ctrl = matches!(site.as_str(), "step1" | "step5");
                // Refuse phase transform on step1/step5 when provider already owns controlled steps
                if ctrl && result.provider.is_some() {
                    return Err("duplicate_transform_owner");
                }
                controlled |= ctrl;
                let mut value = choice.clone();
                if method == "selective_kick" {
                    object(choice, &["max_gradient_bits"])?;
                    if !(4..=32).contains(&integer(&choice["max_gradient_bits"])?) {
                        return Err("kick_width");
                    }
                } else {
                    let c = object(choice, &["max_error", "max_leaf_bits"])?;
                    let allowance = choice["max_error"]
                        .as_str()
                        .filter(|s| s.len() <= 64)
                        .ok_or("catalytic_allowance")?;
                    native_catalytic::reserve(allowance).map_err(|_| "catalytic_allowance")?;
                    if let Some(bits) = c.get("max_leaf_bits") {
                        if integer(bits)? == 0 {
                            return Err("catalytic_cutoff");
                        }
                    }
                    value["N"] = json!(canon_n.to_string());
                    if ctrl {
                        if multi_bases.is_none() && a.is_none() {
                            return Err("transform_base_required");
                        }
                        value["a"] = json!(canon_a.to_string());
                    }
                }
                parsed[site] = value;
            }
            if method == "selective_kick" {
                result.kicks = parsed;
            } else {
                result.catalysts = parsed;
            }
        }
        if selected.is_empty() {
            return Err("empty_transform");
        }
        if controlled != (a.is_some() || multi_bases.is_some()) {
            return Err("transform_base_scope");
        }
        if let Some(x) = &a {
            if x.is_one() || x >= &n || x.modinv(&n).is_none() {
                return Err("transform_base");
            }
        }
        result.modulus = Some(n);
        result.base = a;
        result.bases = multi_bases;
        Ok(result)
    }

    pub fn hrs(&self) -> bool {
        self.comparator.is_some()
    }

    /// The rotation method a named multiplier profile assigns to a Fourier
    /// family's Ross-Selinger driver (Lean `FullRunDesign.dataRotations`).
    /// `quotient-fallback-data-catalytic-work` synthesises the banded data
    /// QFT's rotations by the fallback method; that is a declared design
    /// choice, so the driver is priced at that method, not refused.
    pub fn profile_rotations(&self, role: &str) -> Option<&'static str> {
        match (self.multiplier().map(|m| m.profile.as_str()), role) {
            (Some("quotient-fallback-data-catalytic-work"), "data") => Some("fallback"),
            _ => None,
        }
    }

    pub fn multiplier(&self) -> Option<&MultiplierSpec> {
        self.multiplier.as_ref().filter(|m| !m.is_reference())
    }

    fn profile(&self) -> &str {
        self.multiplier
            .as_ref()
            .map_or(DEFAULT_PROFILE, |m| m.profile.as_str())
    }

    pub fn uses_custom_multiplier(&self) -> bool {
        self.multiplier().is_some()
    }

    pub fn provider(&self) -> Option<&ProviderSpec> {
        self.provider.as_ref()
    }

    pub fn active(&self) -> bool {
        self.hrs()
            || self.uses_custom_multiplier()
            || self.modulus.is_some()
            || self.fourier.is_some()
            || self.primitive.is_some()
            || self.leaf.is_some()
            || self.provider.is_some()
            || self.module_b2
            || !self.module_cma_allowances.is_empty()
    }

    fn fourier_catalyst(&self) -> bool {
        self.fourier
            .as_ref()
            .and_then(Value::as_object)
            .is_some_and(|o| o.values().any(|v| v["backend"] == "catalytic"))
    }

    fn hrs_uses_catalyst(&self) -> bool {
        self.hrs_spec.as_ref().is_some_and(HrsSpec::uses_catalyst)
    }

    fn uses_b2(&self) -> bool {
        self.primitive == Some(PrimitiveSpec::CatalyticB2)
            || matches!(self.leaf, Some(LeafSpec::Uniform))
            || self.module_b2
    }

    fn uses_cma(&self) -> bool {
        matches!(self.leaf, Some(LeafSpec::Cma { .. })) || !self.module_cma_allowances.is_empty()
    }

    fn uses_load_free(&self) -> bool {
        matches!(self.leaf, Some(LeafSpec::LoadFreeLeafP { .. }))
    }

    pub fn check_methods(
        &self,
        budget: &super::budget::Budget,
        _word_preparation: bool,
    ) -> Result<()> {
        if let Some(choices) = self.fourier.as_ref().and_then(Value::as_object) {
            for (k, v) in choices {
                let role_key = if k == "comparator" { "scratch" } else { k.as_str() };
                let declared = self.profile_rotations(role_key).unwrap_or("ross_selinger");
                if v["backend"] == "ross_selinger" && budget.method(role_key) != declared {
                    return Err("fourier_synthesis_conflict");
                }
            }
        }
        // Allow global fallback / mixed_fallback / direct on `fourier_prep`,
        // matching fixed board `native_synthesis/src/full.rs:550-556`.
        Ok(())
    }

    pub fn extra_sites(&self) -> Vec<&'static str> {
        let mut names = vec![];
        if self.hrs() {
            names.push("own");
        }
        if !self.kicks.is_null() {
            names.push("preparation");
        }
        if !self.catalysts.is_null() {
            names.push("catalyst");
        }
        if self.fourier_catalyst() || self.hrs_uses_catalyst() {
            names.push("fourier_prep");
        }
        if self.uses_b2() {
            names.push("primitive_prep");
        }
        if self.uses_cma() {
            names.push("cma_prep");
        }
        if self.uses_load_free() {
            names.push("load_free_prep");
        }
        names
    }

    pub fn describe(&self) -> Value {
        let mut out = json!({
            "comparator": self.comparator.clone().unwrap_or(json!({"kind": "scratch"})),
            "modulus": self.modulus.as_ref().map(ToString::to_string),
            "base": self.base.as_ref().map(ToString::to_string),
            "kick": self.kicks,
            "catalytic": self.catalysts,
            "fourier": self.fourier,
            "additional_synthesis_sites": self.extra_sites(),
            "budget_rule": "residual and preparation synthesis share the pool; add kick deviation, catalytic reservation and any IQFT ceiling outside that pool",
            "joint_semantics": "distinct gradient states, serial calls, no cross-family reuse; charges conditional on restoration"
        });
        if let Some(m) = self.multiplier() {
            out["multiplier"] = m.describe();
        }
        if let Some((_, bs_val)) = &self.bases {
            out["bases"] = bs_val.clone();
        }
        if let Some(p) = self.primitive {
            out["primitive"] = json!(p.as_str());
        }
        if let Some(l) = &self.leaf {
            out["leaf"] = l.describe();
        }
        if let Some(pv) = &self.provider {
            out["provider"] = pv.describe();
        }
        out
    }

    pub fn check_preparation_width(&self, width: Option<u64>) -> Result<()> {
        let (Some(n), Some(width), Some(choices)) = (
            &self.modulus,
            width,
            self.fourier.as_ref().and_then(Value::as_object),
        ) else {
            return Ok(());
        };
        let mut minimum = 4;
        let mut maximum = 0;
        for (role, spec) in choices {
            if spec["backend"] != "catalytic" {
                continue;
            }
            let least = match role.as_str() {
                "data" | "work" => n.bits() + 1,
                "scratch" | "comparator" => 2 * n.bits() + 4,
                _ => 1,
            };
            if spec["target"] == "exact" {
                minimum = minimum.max(least);
            }
            maximum = maximum.max(if role == "data" {
                n.bits() + 1
            } else {
                1 << 20
            });
        }
        if width < minimum || width > maximum {
            return Err("preparation_width");
        }
        Ok(())
    }

    pub fn fixed_reservation(&self) -> Result<u64> {
        let denominator = (Nat::from(10u32).pow(60) * 7u32) << 4398usize;
        let mut ppb = 0u64;
        for group in [Some(&self.catalysts), self.fourier.as_ref()]
            .into_iter()
            .flatten()
        {
            let mut scaled = Nat::zero();
            if let Some(map) = group.as_object() {
                for choice in map.values() {
                    if let Some(text) = choice["max_error"].as_str() {
                        scaled +=
                            native_catalytic::reserve(text).map_err(|_| "reservation_decimal")?;
                    }
                }
            }
            ppb += small(&((scaled * 1_000_000_000u32 + &denominator - 1u32) / &denominator))?;
        }
        let mut cma_scaled = Nat::zero();
        if let Some(LeafSpec::Cma { max_error, .. }) = &self.leaf {
            cma_scaled +=
                native_catalytic::reserve(max_error).map_err(|_| "reservation_decimal")?;
        }
        for text in &self.module_cma_allowances {
            cma_scaled += native_catalytic::reserve(text).map_err(|_| "reservation_decimal")?;
        }
        if !cma_scaled.is_zero() {
            ppb += small(&((cma_scaled * 1_000_000_000u32 + &denominator - 1u32) / &denominator))?;
        }
        Ok(ppb)
    }

    pub fn instance(&self, input: &Value) -> Result<()> {
        if let Some(n) = &self.modulus {
            if input.get("bits").is_some() {
                return Err("instance_specific_transform");
            }
            if let Some(value) = input.get("modulus") {
                if positive(value)? != *n {
                    return Err("transform_instance_mismatch");
                }
            }
        }
        Ok(())
    }

    pub fn check_multi_register(&self, spec: &ExponentSpec) -> Result<()> {
        if spec.num_registers() > 1 {
            if self.base.is_some() {
                return Err("multi_register_transform_requires_bases");
            }
            if let Some(exp_f) = self.fourier.as_ref().and_then(|f| f.get("exponent")) {
                if exp_f["target"] == "approximate" {
                    return Err("multi_register_fourier_requires_per_register_budget");
                }
            }
        }
        if let Some((sched, _)) = &self.bases {
            if sched.widths() != spec.widths {
                return Err("transform_bases_width_mismatch");
            }
        }
        Ok(())
    }

    fn needs_extended_scratch(&self, roles: &Value) -> bool {
        let has_ptp_or_leaf_ov = roles
            .as_object()
            .is_some_and(|m| m.values().any(|v| is_ptp(v) || module_leaf_overlay(v).is_some()));
        let fourier_on_extended = self
            .fourier
            .as_ref()
            .and_then(Value::as_object)
            .is_some_and(|f| f.keys().any(|k| extended(&roles[k])));
        has_ptp_or_leaf_ov || fourier_on_extended
    }

    /// Enforce `classic` depth `m <= role_width` across all module forms
    /// (including ordinary grow, shave, and `"leaf"`) BEFORE calling `native_assembly`/`native_driver12`.
    fn check_classic_widths(&self, n: u32, w: u32, spec: &ExponentSpec) -> Result<()> {
        let Some(choices) = self.fourier.as_ref().and_then(Value::as_object) else {
            return Ok(());
        };
        let n64 = u64::from(n);
        let w64 = u64::from(w);
        let scratch64 = n64 + w64 + 3;
        for (role, choice) in choices {
            if choice["choice"] != "classic" {
                continue;
            }
            let Some(m) = choice["m"].as_u64() else {
                continue;
            };
            let exceeded = match role.as_str() {
                "data" => m > n64 + 1,
                "work" => m > w64,
                "scratch" => {
                    if self.hrs() {
                        m > (n64 + 1).min(w64)
                    } else {
                        m > scratch64
                    }
                }
                "comparator" => m > (n64 + 1).min(w64),
                "exponent" => spec.widths.iter().any(|&mj| m > mj),
                other => {
                    if let Some(idx) = other
                        .strip_prefix("exponent_")
                        .and_then(|s| s.parse::<usize>().ok())
                    {
                        spec.widths.get(idx).is_some_and(|&mj| m > mj)
                    } else {
                        false
                    }
                }
            };
            if exceeded {
                return Err("classic_depth_exceeds_width");
            }
        }
        Ok(())
    }

    pub fn assemble_multi(
        &self,
        roles: &Value,
        n: u32,
        w: u32,
        spec: &ExponentSpec,
        tail: Tail,
    ) -> Result<Value> {
        if self
            .modulus
            .as_ref()
            .is_some_and(|x| x.bits() != u64::from(n))
        {
            return Err("transform_instance_width");
        }
        self.check_classic_widths(n, w, spec)?;
        if let Some(mult) = self.multiplier() {
            let empty_fourier = json!({});
            let f = self.fourier.as_ref().unwrap_or(&empty_fourier);
            if !self.needs_extended_scratch(roles) {
                if let Some(ledger) = through_slot(&mult.profile, roles, n, w, spec, tail, f, true) {
                    return ledger;
                }
            }
            return if mult.is_quotient_stream() {
                assemble_quotient_stream_ext(roles, mult, n.into(), w.into(), spec, tail, f, true)
            } else {
                assemble_split_step_compare_ext(
                    roles,
                    mult,
                    n.into(),
                    w.into(),
                    spec,
                    tail,
                    f,
                    true,
                )
            };
        }
        match (&self.comparator, &self.hrs_spec) {
            (Some(comp), Some(hrs)) => {
                if hrs.is_plain_native()
                    && !self.has_extended_roles
                    && self.fourier.is_none()
                    && self.leaf.is_none()
                {
                    native_compare12::assemble_multi(roles, comp, n.into(), w.into(), spec, tail)
                        .map_err(|_| "hrs_geometry_or_limit")
                } else {
                    assemble_hrs_ext(
                        roles,
                        hrs,
                        comp,
                        self.fourier.as_ref().unwrap_or(&json!({})),
                        n.into(),
                        w.into(),
                        spec,
                        tail,
                        true,
                    )
                }
            }
            _ => {
                if self.needs_extended_scratch(roles) {
                    assemble_scratch_ext(
                        roles,
                        n.into(),
                        w.into(),
                        spec,
                        tail,
                        self.fourier.as_ref().unwrap_or(&json!({})),
                        true,
                    )
                } else if let Some(ledger) = through_slot(
                    self.profile(),
                    roles,
                    n,
                    w,
                    spec,
                    tail,
                    self.fourier.as_ref().unwrap_or(&json!({})),
                    true,
                ) {
                    ledger
                } else {
                    native_assembly::assemble_multi(
                        roles,
                        n.into(),
                        w.into(),
                        spec,
                        tail,
                        self.fourier.as_ref().unwrap_or(&json!({})),
                    )
                    .map_err(|e| {
                        if e.contains("classic_depth_exceeds_width") {
                            "classic_depth_exceeds_width"
                        } else {
                            "assembly_geometry_or_count_limit"
                        }
                    })
                }
            }
        }
    }

    pub fn assemble(&self, roles: &Value, n: u32, w: u32, m: u32, tail: Tail) -> Result<Value> {
        if self
            .modulus
            .as_ref()
            .is_some_and(|x| x.bits() != u64::from(n))
        {
            return Err("transform_instance_width");
        }
        let single_spec =
            ExponentSpec::single(u64::from(m), tail == Tail::Feedback).map_err(|_| "geometry")?;
        self.check_classic_widths(n, w, &single_spec)?;
        if let Some(mult) = self.multiplier() {
            let empty_fourier = json!({});
            let f = self.fourier.as_ref().unwrap_or(&empty_fourier);
            if !self.needs_extended_scratch(roles) {
                if let Some(ledger) =
                    through_slot(&mult.profile, roles, n, w, &single_spec, tail, f, false)
                {
                    return ledger;
                }
            }
            return if mult.is_quotient_stream() {
                assemble_quotient_stream_ext(
                    roles,
                    mult,
                    n.into(),
                    w.into(),
                    &single_spec,
                    tail,
                    f,
                    false,
                )
            } else {
                assemble_split_step_compare_ext(
                    roles,
                    mult,
                    n.into(),
                    w.into(),
                    &single_spec,
                    tail,
                    f,
                    false,
                )
            };
        }
        match (&self.comparator, &self.hrs_spec) {
            (Some(comp), Some(hrs)) => {
                if hrs.is_plain_native()
                    && !self.has_extended_roles
                    && self.fourier.is_none()
                    && self.leaf.is_none()
                {
                    native_compare12::assemble(roles, comp, n.into(), w.into(), m.into(), tail)
                        .map_err(|_| "hrs_geometry_or_limit")
                } else {
                    assemble_hrs_ext(
                        roles,
                        hrs,
                        comp,
                        self.fourier.as_ref().unwrap_or(&json!({})),
                        n.into(),
                        w.into(),
                        &single_spec,
                        tail,
                        false,
                    )
                }
            }
            _ => {
                if self.needs_extended_scratch(roles) {
                    assemble_scratch_ext(
                        roles,
                        n.into(),
                        w.into(),
                        &single_spec,
                        tail,
                        self.fourier.as_ref().unwrap_or(&json!({})),
                        false,
                    )
                } else if let Some(ledger) = through_slot(
                    self.profile(),
                    roles,
                    n,
                    w,
                    &single_spec,
                    tail,
                    self.fourier.as_ref().unwrap_or(&json!({})),
                    false,
                ) {
                    ledger
                } else {
                    native_assembly::assemble_selected(
                        roles,
                        n.into(),
                        w.into(),
                        m.into(),
                        tail,
                        self.fourier.as_ref().unwrap_or(&json!({})),
                    )
                    .map_err(|e| {
                        if e.contains("classic_depth_exceeds_width") {
                            "classic_depth_exceeds_width"
                        } else {
                            "assembly_geometry_or_count_limit"
                        }
                    })
                }
            }
        }
    }

    pub fn symbolic(&self) -> Value {
        use native_assembly::plan::{describe, Comparator};
        describe(match &self.comparator {
            None => Comparator::Scratch,
            Some(c) if c["step3"] == "flag_carry" => Comparator::FlagCarry,
            Some(_) => Comparator::Helper,
        })
    }

    pub fn apply(
        &self,
        roles: &Value,
        ledger: &mut Value,
        pool_ppb: u64,
        reservable_ppb: u64,
    ) -> Result<(Value, u64)> {
        let (mut receipt, mut loss) = self.phase(roles, ledger)?;
        if let Some(details) = ledger.get("fourier_effects").cloned() {
            let declared = integer(&details["reserved_ppb_ceil"])?;
            if declared < integer(&details["error_ppb_ceil"])? {
                return Err("fourier_ceiling");
            }
            if receipt.is_null() {
                receipt = json!({});
            }
            receipt["fourier"] = json!({"details": details, "charged_ppb": declared});
            if details["catalyst"] != 0 {
                receipt["fourier"]["preparation_owner"] = json!("fourier_prep");
            }
            loss = loss.checked_add(declared).ok_or("error_range")?;
        }
        let resident_before = ledger["fourier_effects"]["catalyst"].as_u64().unwrap_or(0)
            + receipt["selective_kick"]["dedicated_width"]
                .as_u64()
                .unwrap_or(0)
            + receipt["catalytic"]["dedicated_width"]
                .as_u64()
                .unwrap_or(0);
        // Apply primitive (catalytic-b2, adaptive-b3) or leaf (uniform, cma+rest, signed_product, rotations)
        let (prim_ev, prim_ppb) = apply_primitive_and_leaf(
            roles,
            ledger,
            self.primitive,
            self.leaf.as_ref(),
            pool_ppb,
            loss,
            resident_before,
            reservable_ppb,
        )?;
        if let Some(ev) = prim_ev {
            if receipt.is_null() {
                receipt = json!({});
            }
            receipt["primitive_leaf"] = ev;
            loss = loss.checked_add(prim_ppb).ok_or("error_range")?;
        }
        // Apply live QuantumSubroutineRegistry provider (ext_phase_arith / baseline_phase_arith)
        if let Some(pv) = &self.provider {
            let pv_ev = apply_provider_overlay(pv, ledger)?;
            if receipt.is_null() {
                receipt = json!({});
            }
            receipt["provider"] = pv_ev;
        }
        Ok((receipt, loss))
    }

    fn phase(&self, roles: &Value, ledger: &mut Value) -> Result<(Value, u64)> {
        let hrs_loss = if self.hrs() {
            ledger["evidence"]
                .get("error_ppb_ceil")
                .map(integer)
                .transpose()?
                .unwrap_or(0)
        } else {
            0
        };
        let hrs_units60 = if self.hrs() {
            ledger["evidence"].get("error_units60").cloned().unwrap_or(Value::Null)
        } else {
            Value::Null
        };
        let Some(modulus) = &self.modulus else {
            if self.hrs() {
                return Ok((
                    json!({
                        "hrs": {
                            "charged_ppb": hrs_loss,
                            "charged_units60": hrs_units60,
                            "assumption": "odd modulus; comparator bundle replaces scratch"
                        }
                    }),
                    hrs_loss,
                ));
            }
            return Ok((Value::Null, 0));
        };
        let mut baseline = ledger.clone();
        let input = baseline["parts"].as_array_mut().ok_or("assembly_parts")?;
        input.retain(|p| p.get("parity_iqft").is_none());
        let mut total = Nat::zero();
        for p in input {
            total += nat(&p["rotations"])?;
        }
        let original = small(&total)?;
        let mut receipt = json!({
            "original_rotations": original,
            "row_index": "exponent bit, not chronological position"
        });
        if self.hrs() {
            receipt["hrs"] = json!({
                "charged_ppb": hrs_loss,
                "charged_units60": hrs_units60,
                "assumption": "odd modulus; comparator bundle replaces scratch"
            });
        }
        let mut extra_ppb = hrs_loss;
        let mut resident = ledger["fourier_effects"]["catalyst"].as_u64().unwrap_or(0);
        for field in ["live_extra", "disjoint_extra"] {
            baseline[field] = json!(integer(&baseline[field])?
                .checked_sub(resident)
                .ok_or("fourier_window")?);
        }
        let mut live = integer(&baseline["live_extra"])?;
        let mut cursor = integer(&ledger["Q_disjoint"])?;
        let n_bits = u32::try_from(modulus.bits()).map_err(|_| "transform_modulus")?;
        let canon_n = forshor_schema::geometry::board_modulus_for_n(n_bits);
        let canon_a = forshor_schema::geometry::board_base(n_bits);
        let has_base = self.base.is_some() || self.bases.is_some();
        for (family, selection) in [
            ("selective_kick", &self.kicks),
            ("catalytic", &self.catalysts),
        ] {
            if selection.is_null() {
                continue;
            }
            let kick = family == "selective_kick";
            let all_ordinary_grow = !self.hrs()
                && selection
                    .as_object()
                    .is_some_and(|m| m.keys().all(|k| is_ordinary_grow(&roles[k])));
            let result = if all_ordinary_grow {
                if kick {
                    let mut bound = baseline.clone();
                    bound["modulus"] = json!(canon_n.to_string());
                    if has_base {
                        bound["base"] = json!(canon_a.to_string());
                    }
                    native_kick12::apply(roles, &bound, selection, original)
                        .map_err(|e| census_or(&e, "kick_census_or_limit"))?
                } else {
                    native_catalyst12::from_current_assembly(roles, &baseline, selection, original)
                        .map_err(|e| census_or(&e, "catalyst_census_or_limit"))?
                }
            } else if kick {
                apply_kick_ext(
                    roles,
                    &baseline,
                    selection,
                    original,
                    &canon_n,
                    has_base.then_some(&canon_a),
                    None,
                    self.hrs(),
                )?
            } else {
                apply_catalytic_ext(
                    roles,
                    &baseline,
                    selection,
                    &canon_n,
                    has_base.then_some(&canon_a),
                    None,
                    self.hrs(),
                )?
            };
            let evidence = &result["evidence"];
            let width = integer(&evidence[if kick { "gradient_bits" } else { "W" }])?;
            let loss = if kick {
                integer(&evidence["deviation_ppb_ceil"])?
            } else {
                catalytic_ceiling(evidence)?
            };
            extra_ppb = extra_ppb.checked_add(loss).ok_or("deviation_overflow")?;
            resident += width;
            let peak = integer(&result["total_live_extra"])?
                .checked_sub(width)
                .ok_or("transform_peak")?;
            live = live.max(peak);
            let end = cursor
                .checked_add(integer(&result["extra_q"])?)
                .ok_or("transform_workspace")?;
            ledger["disjoint_half_open"][family] = json!([cursor, end]);
            cursor = end;
            replace_parts(
                ledger,
                &result,
                selection,
                if kick { "preparation" } else { "catalyst" },
            )?;
            receipt[family] =
                json!({"details": evidence, "charged_ppb": loss, "dedicated_width": width});
        }
        let registers = integer(&ledger["registers"])?;
        let q = registers + live + resident;
        let final_disjoint = if q > cursor {
            ledger["disjoint_half_open"]["transform_workspace"] = json!([cursor, q]);
            q
        } else {
            cursor
        };
        ledger["live_extra"] = json!(live + resident);
        ledger["disjoint_extra"] = json!(final_disjoint - registers);
        ledger["Q_disjoint"] = json!(final_disjoint);
        ledger["Q_live"] = json!(q);
        Ok((receipt, extra_ppb))
    }
}

fn big_decimal(v: &Value) -> Result<Nat> {
    v.as_str()
        .ok_or("catalyst_units")?
        .parse()
        .map_err(|_| "catalyst_units")
}

fn catalytic_ceiling(evidence: &Value) -> Result<u64> {
    let reserved = big_decimal(&evidence["reserved_units"])?;
    let bound = big_decimal(&evidence["bound_units"])?;
    let den = big_decimal(&evidence["denominator"])?;
    if den.is_zero() || reserved < bound || reserved >= den {
        return Err("catalyst_reservation");
    }
    small(&((reserved * 1_000_000_000u32 + &den - 1u32) / den))
}

fn replace_parts(
    ledger: &mut Value,
    result: &Value,
    selection: &Value,
    prep: &str,
) -> Result<()> {
    let parts = ledger["parts"].as_array_mut().ok_or("assembly_parts")?;
    let adjusted = result["parts"].as_array().ok_or("transform_parts")?;
    for key in selection
        .as_object()
        .ok_or("transform_selection")?
        .keys()
    {
        let new = adjusted
            .iter()
            .find(|v| v["role"] == key.as_str())
            .ok_or("missing_adjustment")?;
        let target = parts
            .iter_mut()
            .find(|v| v["role"] == key.as_str())
            .ok_or("missing_target")?;
        let calls = nat(&new["count"])?;
        let unit = &new["per_call"];
        let base = if let Some(prices) = unit["base_T_by_round"].as_array() {
            if prices.len() as u64 != small(&calls)? {
                return Err("round_prices");
            }
            prices
                .iter()
                .try_fold(Nat::zero(), |total, v| Ok(total + nat(v)?))?
        } else {
            nat(&unit["base_T"])? * &calls
        };
        if base != nat(&new["base_T"])?
            || nat(&unit["rotations"])? * calls != nat(&new["rotations"])?
        {
            return Err("transform_totals");
        }
        *target = new.clone();
    }
    if let Some(extra) = adjusted.iter().find(|v| v["role"] == prep) {
        parts.push(extra.clone());
    }
    Ok(())
}

pub fn validate_hrs(ledger: &Value, n: u32, w: u32, m: u32, tail: Tail) -> Result<Value> {
    let sizes = &ledger["disjoint_half_open"];
    let mut end = 0;
    for name in [
        "data",
        "work",
        "flag",
        "step4_helper",
        "exponent",
        "pool_x",
        "pool_z",
        "exponent_reserve",
        "serial_temporaries",
    ] {
        let range = &sizes[name];
        let hi = integer(&range[1])?;
        if integer(&range[0])? != end || hi < end {
            return Err("hrs_partition");
        }
        end = hi;
    }
    let serial = end - integer(&sizes["serial_temporaries"][0])?;
    if let Some(fwin) = sizes.get("fourier") {
        let lo = integer(&fwin[0])?;
        let hi = integer(&fwin[1])?;
        if lo != end
            || hi < lo
            || hi - lo != ledger["fourier_effects"]["catalyst"].as_u64().unwrap_or(0)
        {
            return Err("hrs_partition");
        }
        end = hi;
    }
    let registers = u64::from(n + w + 3 + if tail == Tail::Feedback { 1 } else { m });
    for part in ledger["parts"].as_array().ok_or("hrs_parts")? {
        if part["reference"]["serial_workspace"].as_u64().unwrap_or(0) > serial {
            return Err("hrs_serial_capacity");
        }
    }
    if ledger["registers"] != registers
        || ledger["Q_disjoint"] != end
        || ledger["scratch"] != 0
        || ledger["evidence"]["sites"].as_array().map(Vec::len) != Some(13)
    {
        return Err("hrs_rebuild");
    }
    Ok(json!({
        "checked": ["pristine_source_replay", "hrs_inventory", "disjoint_partition"],
        "application": "conditional_on_odd_modulus",
        "whole_lowering_verified": false
    }))
}

pub fn validate_hrs_multi(
    ledger: &Value,
    n: u32,
    w: u32,
    spec: &ExponentSpec,
    tail: Tail,
) -> Result<Value> {
    let sizes = &ledger["disjoint_half_open"];
    let mut keys: Vec<String> = vec![
        "data".into(),
        "work".into(),
        "flag".into(),
        "step4_helper".into(),
    ];
    if spec.is_measured() || spec.num_registers() == 1 {
        keys.push("exponent".into());
    } else {
        for j in 0..spec.num_registers() {
            keys.push(format!("exponent_{j}"));
        }
    }
    keys.push("pool_x".into());
    keys.push("pool_z".into());
    if spec.is_measured() || spec.num_registers() == 1 {
        keys.push("exponent_reserve".into());
    } else {
        for j in 0..spec.num_registers() {
            keys.push(format!("exponent_{j}_reserve"));
        }
    }
    keys.push("serial_temporaries".into());

    let mut end = 0u64;
    for name in &keys {
        let range = &sizes[name];
        let hi = integer(&range[1])?;
        if integer(&range[0])? != end || hi < end {
            return Err("hrs_partition");
        }
        end = hi;
    }
    let serial = end - integer(&sizes["serial_temporaries"][0])?;
    if let Some(fwin) = sizes.get("fourier") {
        let lo = integer(&fwin[0])?;
        let hi = integer(&fwin[1])?;
        if lo != end
            || hi < lo
            || hi - lo != ledger["fourier_effects"]["catalyst"].as_u64().unwrap_or(0)
        {
            return Err("hrs_partition");
        }
        end = hi;
    }
    let registers = u64::from(n) + u64::from(w) + 3 + spec.control_wires();
    for part in ledger["parts"].as_array().ok_or("hrs_parts")? {
        if part["reference"]["serial_workspace"].as_u64().unwrap_or(0) > serial {
            return Err("hrs_serial_capacity");
        }
    }
    if tail == Tail::Feedback {
        let fb = ledger["parts"]
            .as_array()
            .and_then(|ps| ps.iter().find(|p| p["role"] == "feedback"))
            .ok_or("feedback_contract")?;
        if fb["count"] != spec.feedback_rotations() {
            return Err("feedback_contract");
        }
    }
    if ledger["registers"] != registers
        || ledger["Q_disjoint"] != end
        || ledger["scratch"] != 0
        || ledger["evidence"]["sites"].as_array().map(Vec::len) != Some(13)
    {
        return Err("hrs_rebuild");
    }
    Ok(json!({
        "checked": ["pristine_source_replay", "hrs_inventory", "disjoint_partition_multi", "multi_register_feedback"],
        "exponent_spec": spec.to_manifest(),
        "application": "conditional_on_odd_modulus",
        "whole_lowering_verified": false
    }))
}

/// Independently verify contiguous disjoint partition and register invariants for
/// `quotient_stream` and `split_step_compare` multiplier topologies.
pub fn validate_multiplier_topology(
    ledger: &Value,
    mult: &MultiplierSpec,
    n: u32,
    w: u32,
    spec: &ExponentSpec,
) -> Result<Value> {
    let sizes = ledger["disjoint_half_open"]
        .as_object()
        .ok_or("multiplier_partition")?;
    let mut spans: Vec<(u64, u64)> = Vec::with_capacity(sizes.len());
    for range in sizes.values() {
        let lo = integer(&range[0])?;
        let hi = integer(&range[1])?;
        if hi < lo {
            return Err("multiplier_partition");
        }
        spans.push((lo, hi));
    }
    spans.sort_unstable();
    let mut end = 0u64;
    for (lo, hi) in spans {
        if lo != end {
            return Err("multiplier_partition");
        }
        end = hi;
    }
    let q_disjoint = integer(&ledger["Q_disjoint"])?;
    let q_live = integer(&ledger["Q_live"])?;
    if q_disjoint != end || q_live > q_disjoint {
        return Err("multiplier_partition");
    }
    let scratch_w = if mult.is_quotient_stream() {
        0u64
    } else {
        u64::from(n) + u64::from(w) + 3
    };
    if ledger["scratch"] != scratch_w {
        return Err("multiplier_partition");
    }
    let expected_regs = u64::from(n) + 1 + u64::from(w) + scratch_w + 2 + spec.control_wires();
    if ledger["registers"] != expected_regs {
        return Err("multiplier_partition");
    }
    let checked = if mult.is_quotient_stream() {
        json!(["disjoint_partition", "register_widths", "multiplier_topology"])
    } else {
        let parts = ledger["parts"].as_array().ok_or("multiplier_partition")?;
        if !parts.iter().any(|p| p["role"] == "step4") || !parts.iter().any(|p| p["role"] == "own") {
            return Err("multiplier_partition");
        }
        json!([
            "ordered_site_widths",
            "control_and_owner_binding",
            "kernel_identity",
            "multiplicity",
            "reserve_capacity",
            "readout_dependency"
        ])
    };
    Ok(json!({
        "checked": checked,
        "topology": mult.topology_name(),
        "profile": mult.profile,
        "scratch_eliminated": mult.is_quotient_stream(),
        "whole_lowering_verified": false
    }))
}
