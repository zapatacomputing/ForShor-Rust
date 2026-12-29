//! Local HRS-PP-hybrid selector parser supporting coherent catalytic steps
//! coherent readout, catalytic step + non-default leaf, and `catalytic-b2`
//! / `cma` leaves without modifying `legacy_shared`.

use legacy_shared::precision::Scale;
use legacy_shared::selection::{Cut, Family, PhaseStep, Selection};
use legacy_shared::HybridResult as Result;
use num_bigint::BigUint;
use num_traits::Zero;
use serde_json::{Map, Value};
use std::collections::BTreeMap;

pub(crate) struct CmaSpec<'a> {
    pub max_error: &'a str,
    pub allowance: BigUint,
    pub cutoff: Option<u64>,
    pub rest: &'a str,
}

pub(crate) struct HybridOptions<'a> {
    pub sel: Selection<'a>,
    pub b2: bool,
    /// `submitted_primitive` is adaptive B3 (the same sites as B2).
    pub b3: bool,
    pub b3_atlas: native_synthesis::AtlasRequest,
    pub cma: Option<CmaSpec<'a>>,
}

fn fields(v: &Value) -> Result<&Map<String, Value>> {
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

fn method(value: &Value) -> Result<&str> {
    match value.as_str() {
        Some(m @ ("ross_selinger" | "fallback" | "mixed_fallback" | "direct")) => Ok(m),
        _ => Err("unsupported hybrid rotation method"),
    }
}

fn parse_cuts(submitted: &Value) -> Result<BTreeMap<&str, Cut>> {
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

pub(crate) fn parse_hybrid<'a>(s: &'a Value, scale: &Scale) -> Result<HybridOptions<'a>> {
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
                    | "submitted_primitive"
                    | "submitted_full_run"
            )
        })
    {
        return Err("unsupported hybrid overlay");
    }
    if s.get("submitted_primitive").is_some() && s.get("submitted_phase_leaf").is_some() {
        return Err("exclusive primitive and phase leaf");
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
    let mut sel = Selection {
        measured,
        flag,
        route,
        global: None,
        leaf: None,
        signed: false,
        methods: BTreeMap::new(),
        phases: BTreeMap::new(),
        cuts: parse_cuts(s)?,
        families: BTreeMap::new(),
    };
    let mut b2 = false;
    let mut b3 = false;
    let mut b3_atlas = native_synthesis::AtlasRequest::Auto;
    if let Some(prim) = s.get("submitted_primitive") {
        let obj = fields(prim)?;
        let valid_keys = obj.keys().all(|k| {
            matches!(k.as_str(), "schema" | "scope" | "backend")
                || (k == "atlas" && prim["backend"] == "adaptive-b3")
        });
        if prim["schema"] != "forshor.primitive-selection/v1"
            || prim["scope"] != "pp"
            || !matches!(prim["backend"].as_str(), Some("catalytic-b2" | "adaptive-b3"))
            || !valid_keys
        {
            return Err("unsupported hybrid primitive");
        }
        b2 = prim["backend"] == "catalytic-b2";
        b3 = !b2;
        if b3 {
            b3_atlas = native_synthesis::AtlasRequest::parse_opt(prim.get("atlas"))
                .map_err(|_| "unsupported hybrid primitive")?;
        }
    }
    let mut cma = None;
    if let Some(leaf) = s.get("submitted_phase_leaf") {
        if leaf["schema"] != "forshor.phase-leaf/v1" {
            return Err("hybrid leaf schema");
        }
        match leaf["form"].as_str() {
            Some("rotations") if fields(leaf)?.len() == 3 => {
                sel.leaf = Some(method(&leaf["method"])?);
            }
            Some("signed_product") if fields(leaf)?.len() == 2 => {
                sel.signed = true;
            }
            Some("cma") => {
                let obj = fields(leaf)?;
                if obj.keys().any(|k| {
                    !matches!(
                        k.as_str(),
                        "schema" | "form" | "max_error" | "max_leaf_bits" | "rest"
                    )
                }) {
                    return Err("unsupported hybrid leaf");
                }
                let max_error = leaf["max_error"].as_str().ok_or("cma max_error")?;
                let allowance = scale.allowance(max_error)?;
                let cutoff = leaf
                    .get("max_leaf_bits")
                    .map(|v| v.as_u64().filter(|&n| n > 0).ok_or("cma cutoff"))
                    .transpose()?;
                let rest = match leaf.get("rest") {
                    None => "ross_selinger",
                    Some(v) => {
                        let m = method(v)?;
                        if cutoff.is_none() && m != "ross_selinger" {
                            return Err("cma rest without cutoff");
                        }
                        m
                    }
                };
                cma = Some(CmaSpec {
                    max_error,
                    allowance,
                    cutoff,
                    rest,
                });
            }
            _ => return Err("unsupported hybrid leaf"),
        }
    }

    let Some(run) = s.get("submitted_full_run") else {
        return Ok(HybridOptions { sel, b2, b3, b3_atlas, cma });
    };
    if run["schema"] != "forshor.full-run-selection/v1" || fields(run)?.len() != 2 {
        return Err("hybrid full run");
    }
    if run["profile"] == "reference" {
        return Ok(HybridOptions { sel, b2, b3, b3_atlas, cma });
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
        sel.global = Some(method(&synthesis["global"])?);
    }
    if let Some(steps) = body.get("phase_product") {
        for (name, step) in fields(steps)? {
            if !matches!(name.as_str(), "step1" | "step2" | "step4" | "step5") {
                return Err("unsupported hybrid product step");
            }
            if step["backend"] == "catalytic" {
                // Step 4 is the hybrid's own site4Low product (not the scratch comparator).
                // Coherent readout and non-default leaves are allowed.
                if name == "step4" {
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
                sel.phases.insert(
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
                sel.methods.insert(name, method(&step["backend"])?);
            }
        }
    }
    if body.get("qft").is_none() && !sel.phases.is_empty() {
        return Ok(HybridOptions { sel, b2, b3, b3_atlas, cma });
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
            sel.methods.insert(name, method(rotation)?);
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
                scale.allowance(v["max_error"].as_str().ok_or("QFT max_error")?)?
            }
            _ => return Err("QFT target"),
        };
        if catalytic || !allowance.is_zero() {
            sel.families.insert(
                name,
                Family {
                    catalytic,
                    allowance,
                },
            );
        }
    }
    Ok(HybridOptions { sel, b2, b3, b3_atlas, cma })
}
