use crate::precision::Scale;
use crate::HybridResult as Result;
use num_bigint::BigUint;
use num_traits::Zero;
use serde_json::Value;
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
pub enum Cut {
    Direct(usize),
    Classic(usize),
    Arithmetic(usize),
}

pub struct Family {
    pub catalytic: bool,
    pub allowance: BigUint,
}

pub struct PhaseStep<'a> {
    pub text: &'a str,
    pub allowance: BigUint,
    pub cutoff: Option<u64>,
}

pub struct Selection<'a> {
    pub measured: bool,
    pub flag: bool,
    pub route: &'a str,
    pub global: Option<&'a str>,
    pub leaf: Option<&'a str>,
    pub signed: bool,
    pub methods: BTreeMap<&'a str, &'a str>,
    pub phases: BTreeMap<&'a str, PhaseStep<'a>>,
    pub cuts: BTreeMap<&'a str, Cut>,
    pub families: BTreeMap<&'a str, Family>,
}

fn fields(v: &Value) -> Result<&serde_json::Map<String, Value>> {
    v.as_object().ok_or("object expected")
}

fn parameter(v: &Value, key: &str) -> Result<usize> {
    if fields(v)?.len() != 2 {
        return Err("cut shape");
    }
    let p = v[key].as_u64().ok_or("cut parameter")?;
    if p == 0 {
        return Err("zero cutoff");
    }
    usize::try_from(p).map_err(|_| "cut range")
}

fn cuts(submitted: &Value) -> Result<BTreeMap<&str, Cut>> {
    let mut cuts = BTreeMap::new();
    if let Some(body) = submitted.get("submitted_hybrid_approx_ct") {
        if body["schema"] != "forshor.hybrid-approx-ct/v2" || fields(body)?.len() < 2 {
            return Err("hybrid cuts schema");
        }
        for (slot, v) in fields(body)? {
            if slot == "schema" {
                continue;
            }
            let work_data = matches!(slot.as_str(), "t1" | "t2" | "t5");
            if !work_data && !matches!(slot.as_str(), "wide" | "carry" | "accum" | "low") {
                return Err("cut slot");
            }
            let key = if v["cut"] == "classic" && v.get("m").is_some() {
                "m"
            } else {
                "t"
            };
            let t = parameter(v, key)?;
            let choice = match v["cut"].as_str() {
                Some("leading_bit") if work_data => Cut::Direct(t),
                Some("classic") if work_data => Cut::Classic(t),
                Some("truncated") => Cut::Arithmetic(t),
                _ => return Err("cut kind"),
            };
            cuts.insert(slot.as_str(), choice);
        }
    }
    if let Some(driver) = submitted.get("submitted_aqft_driver") {
        if driver["schema"] != "forshor.aqft-driver/v1" || fields(driver)?.len() < 2 {
            return Err("driver schema");
        }
        for (role, v) in fields(driver)? {
            let slots: &[&str] = match role.as_str() {
                "schema" => continue,
                "work" => &["t1", "t5"],
                "dataCarry" => &["t2"],
                _ => return Err("inactive driver role"),
            };
            let choice = match v["choice"].as_str() {
                Some("classic") => Cut::Classic(parameter(v, "m")?),
                Some("directCT") => Cut::Direct(parameter(v, "t")?),
                Some("arithmeticCT") => Cut::Arithmetic(parameter(v, "t")?),
                _ => return Err("driver kind"),
            };
            for &slot in slots {
                if cuts.insert(slot, choice).is_some() {
                    return Err("stacked driver");
                }
            }
        }
    }
    Ok(cuts)
}

fn method(value: &Value) -> Result<&str> {
    match value.as_str() {
        Some(m @ ("ross_selinger" | "fallback" | "mixed_fallback" | "direct")) => Ok(m),
        _ => Err("unsupported hybrid rotation method"),
    }
}

impl Selection<'_> {
    pub fn check_plan(&self, plan: &Value) -> Result<()> {
        let readout = if self.measured {
            "semiclassical"
        } else {
            "coherent"
        };
        let helper = if self.flag {
            "flag_carry"
        } else {
            "borrowed_helper"
        };
        if plan["comparator"] != "HRS-PP-hybrid"
            || plan["readout"] != readout
            || plan["step3"] != helper
            || plan["scaled_route"] != self.route
            || plan["residual_rotations"] != self.global.unwrap_or("ross_selinger")
        {
            return Err("hybrid plan mismatch");
        }
        for step in ["step1", "step2", "step4", "step5"] {
            let member = &plan["phase_product"][step];
            let catalytic = member["selection"] == "catalytic";
            if catalytic != self.phases.contains_key(step)
                || catalytic && member["source"] != "step"
            {
                return Err("hybrid phase plan mismatch");
            }
        }
        let roles = fields(&plan["qft"])?;
        if roles.len() != 3 + usize::from(!self.measured) {
            return Err("hybrid QFT plan");
        }
        for name in ["data", "work", "comparator", "exponent"] {
            if name == "exponent" && self.measured {
                continue;
            }
            let family = self.families.get(name);
            let backend = if family.is_some_and(|f| f.catalytic) {
                "catalytic"
            } else {
                "ross_selinger"
            };
            let target = if family.is_some_and(|f| !f.allowance.is_zero()) {
                "approximate"
            } else {
                "exact"
            };
            let role = &plan["qft"][name];
            if role["family_backend"] != backend || role["family_target"] != target {
                return Err("hybrid QFT construction mismatch");
            }
        }
        let slots = fields(&plan["hybrid_cuts"])?;
        if slots.len() != self.cuts.len() {
            return Err("hybrid cut count");
        }
        for (&slot, cut) in &self.cuts {
            let (kind, value) = match cut {
                Cut::Arithmetic(t) => ("truncated", t),
                Cut::Classic(t) => ("classic", t),
                Cut::Direct(t) => ("leading_bit", t),
            };
            let member = &plan["hybrid_cuts"][slot];
            let size = member.get("t").or_else(|| member.get("m"));
            if member["cut"] != kind || size.and_then(Value::as_u64) != Some(*value as u64) {
                return Err("hybrid cut mismatch");
            }
        }
        Ok(())
    }

    // A driver replaces a transform, not necessarily its products. The planner's
    // native-twiddle field can be null for an arithmetic CT driver or a slot cut
    // beside an otherwise catalytic family. Resolve those surviving products too.
    pub fn rotation<'a>(
        &'a self,
        plan: &'a Value,
        role: &str,
        product: bool,
    ) -> Result<(&'a str, &'static str)> {
        let step = role.starts_with("step");
        let (expected, owner) = if let Some(&site) = self.methods.get(role) {
            (site, if step { "step" } else { "site" })
        } else if let Some(leaf) = self.leaf.filter(|_| product && role != "exponent") {
            (leaf, "leaf")
        } else if let Some(global) = self.global {
            (global, "global")
        } else {
            ("ross_selinger", "reference")
        };
        // The plan names the catalytic construction. Wider leaves above its
        // cutoff are residual rotations, priced by the global method.
        let selected = if role == "rest" || role == "site3" || self.phases.contains_key(role) {
            return Ok((expected, owner));
        } else if step {
            &plan["phase_product"][role]["selection"]
        } else if product {
            &plan["qft"][role]["native_twiddles_if_present"]
        } else {
            &plan["qft"][role]["non_leaf_rotations_if_present"]
        };
        let family = &plan["qft"][role];
        if selected.is_null()
            && !step
            && (family["effective"] == "driver"
                || family["effective"] == "per_member" && family["family_backend"] == "catalytic")
        {
            return Ok((expected, owner));
        }
        // Signed shells change base gates independently of rotation synthesis.
        if self.signed
            && product
            && selected == "signed_product"
            && !self.methods.contains_key(role)
        {
            return Ok((expected, owner));
        }
        if selected != expected {
            return Err("hybrid method plan mismatch");
        }
        Ok((expected, owner))
    }
}

// The shaved hybrid uses this entry point and has no grow phase census.
#[allow(dead_code)]
pub fn parse<'a>(s: &'a Value, scale: &Scale) -> Result<Selection<'a>> {
    let out = parse_grow(s, scale)?;
    if !out.phases.is_empty() {
        return Err("unsupported hybrid product step");
    }
    Ok(out)
}

pub fn parse_grow<'a>(s: &'a Value, scale: &Scale) -> Result<Selection<'a>> {
    if s["submitted_comparator"] != "HRS-PP-hybrid"
        || fields(s)?.keys().any(|k| {
            !matches!(
                k.as_str(),
                "submitted_comparator"
                    | "submitted_readout"
                    | "submitted_hybrid_step3"
                    | "submitted_scaled_catalytic_route"
                    | "submitted_hybrid_approx_ct"
                    | "submitted_aqft_driver"
                    | "submitted_phase_leaf"
                    | "submitted_full_run"
            )
        })
    {
        return Err("unsupported hybrid overlay");
    }
    let measured = match s.get("submitted_readout") {
        None => false,
        Some(v) if v == "coherent" => false,
        Some(v) if v == "semiclassical" => true,
        _ => return Err("readout"),
    };
    let flag = match s.get("submitted_hybrid_step3") {
        None => false,
        Some(v) if v == "flag_carry" => true,
        _ => return Err("step3"),
    };
    let route = match s.get("submitted_scaled_catalytic_route") {
        None => "A",
        Some(v) => match v.as_str() {
            Some(r @ ("B-Y" | "B-ext" | "B-pp")) => r,
            _ => return Err("scaled route"),
        },
    };
    let mut out = Selection {
        measured,
        flag,
        route,
        global: None,
        leaf: None,
        signed: false,
        methods: BTreeMap::new(),
        phases: BTreeMap::new(),
        cuts: cuts(s)?,
        families: BTreeMap::new(),
    };
    if let Some(leaf) = s.get("submitted_phase_leaf") {
        if leaf["schema"] != "forshor.phase-leaf/v1" {
            return Err("hybrid leaf schema");
        }
        match leaf["form"].as_str() {
            Some("rotations") if fields(leaf)?.len() == 3 => {
                out.leaf = Some(method(&leaf["method"])?)
            }
            Some("signed_product") if fields(leaf)?.len() == 2 => out.signed = true,
            _ => return Err("unsupported hybrid leaf"),
        }
    }
    let Some(run) = s.get("submitted_full_run") else {
        return Ok(out);
    };
    if run["schema"] != "forshor.full-run-selection/v1" || fields(run)?.len() != 2 {
        return Err("hybrid full run");
    }
    if run["profile"] == "reference" {
        return Ok(out);
    }
    let body = &run["design"];
    if body["schema"] != "forshor.design-local/v1"
        || fields(body)?
            .keys()
            .any(|k| !matches!(k.as_str(), "schema" | "qft" | "synthesis" | "phase_product"))
    {
        return Err("hybrid design");
    }
    if let Some(synthesis) = body.get("synthesis") {
        if fields(synthesis)?.len() != 1 {
            return Err("synthesis shape");
        }
        out.global = Some(method(&synthesis["global"])?);
    }
    if let Some(steps) = body.get("phase_product") {
        for (name, step) in fields(steps)? {
            if !matches!(name.as_str(), "step1" | "step2" | "step4" | "step5") {
                return Err("unsupported hybrid product step");
            }
            if step["backend"] == "catalytic" {
                if !measured || name == "step4" || out.signed || out.leaf.is_some() {
                    return Err("hybrid catalytic step conflict");
                }
                let text = step["max_error"].as_str().ok_or("phase_budget")?;
                let allowance = scale.allowance(text)?;
                let cutoff = step
                    .get("max_leaf_bits")
                    .map(|v| v.as_u64().filter(|&n| n > 0).ok_or("phase cutoff"))
                    .transpose()?;
                if fields(step)?.len() != 2 + usize::from(cutoff.is_some()) {
                    return Err("phase step shape");
                }
                out.phases.insert(
                    name,
                    PhaseStep {
                        text,
                        allowance,
                        cutoff,
                    },
                );
            } else {
                if fields(step)?.len() != 1 {
                    return Err("unsupported hybrid product step");
                }
                out.methods.insert(name, method(&step["backend"])?);
            }
        }
    }
    if body.get("qft").is_none() && !out.phases.is_empty() {
        return Ok(out);
    }
    let qft = fields(&body["qft"])?;
    if measured && qft.contains_key("exponent") {
        return Err("hybrid exponent selection");
    }
    for (name, v) in qft {
        if !matches!(name.as_str(), "data" | "work" | "comparator" | "exponent") {
            return Err("QFT family");
        }
        let mut size = fields(v)?.len();
        if let Some(rotation) = v.get("rotation_backend") {
            out.methods.insert(name, method(rotation)?);
            size -= 1;
            if size == 0 {
                continue;
            }
        }
        let catalytic = match v["backend"].as_str() {
            Some("catalytic") => true,
            Some("ross_selinger") => false,
            _ => return Err("QFT backend"),
        };
        let allowance = match v["target"].as_str() {
            Some("exact") if size == 2 => BigUint::zero(),
            Some("approximate") if size == 3 => {
                // cmpLowM is charged separately by Run::scaled. Only the
                // remaining comparator members can consume this allowance.
                scale.allowance(v["max_error"].as_str().ok_or("QFT max_error")?)?
            }
            _ => return Err("QFT target"),
        };
        if catalytic || !allowance.is_zero() {
            out.families.insert(
                name,
                Family {
                    catalytic,
                    allowance,
                },
            );
        }
    }
    Ok(out)
}
