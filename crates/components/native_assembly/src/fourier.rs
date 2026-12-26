//! J1 evaluation at the site itself. The old overlay requires a completed
//! split ledger; only its validator and width-local arithmetic are needed.
use super::{bind, transform, Engine, Kernel, Nat, Result, Unit, REGISTERS};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::HashMap;

use native_driver12::{
    parse as decode,
    transforms::{MiddleProduct, Scale},
    Choice,
};

fn number(value: &Value, key: &str) -> Result<u64> {
    value[key]
        .as_u64()
        .ok_or_else(|| format!("driver integer required: {key}"))
}

pub(super) struct Drivers<'a> {
    choices: &'a Value,
    scale: Scale,
    omitted: Nat,
    reserved: Nat,
    catalyst: u64,
    changes: Value,
    required_synthesis: Value,
}

impl<'a> Drivers<'a> {
    pub fn new(roles: &Value, choices: &'a Value, widths: [u64; 4]) -> Result<Option<Self>> {
        if choices.as_object().is_some_and(|map| map.is_empty()) {
            return Ok(None);
        }
        native_driver12::validate(roles, choices)?;
        let mut max_width = 0;
        for (role, width) in REGISTERS.into_iter().zip(widths) {
            if choices.get(role).is_none() {
                continue;
            }
            if width > native_param::MAX_WIDTH {
                return Err(format!("out-of-range QFT: {role}"));
            }
            let request = &roles[role];
            if request.get("leaf_method").is_some()
                || request["scratch_negation"] == true
                || request["sliced_add"] == true
            {
                return Err(format!("ordinary driver kernel required: {role}"));
            }
            max_width = max_width.max(width);
        }
        Ok(Some(Self {
            choices,
            scale: Scale::new(max_width),
            omitted: Nat::default(),
            reserved: Nat::default(),
            catalyst: 0,
            changes: json!({}),
            required_synthesis: json!({}),
        }))
    }

    fn selected(
        &mut self,
        config_role: &str,
        output_role: &str,
        request: &Value,
        kernel: &Kernel,
        width: u64,
        count: u128,
    ) -> Result<Option<(Unit, u64)>> {
        let Some(spec) = self.choices.get(output_role).or_else(|| self.choices.get(config_role)) else {
            return Ok(None);
        };
        let calls = u64::try_from(count).map_err(|_| "driver count overflow")?;
        if spec["backend"] == "ross_selinger" {
            self.required_synthesis[output_role] = json!("ross_selinger");
        }
        let choice = decode(spec)?;
        if matches!(choice, Choice::Native) {
            self.changes[output_role] = json!({"choice":spec,"width":width,"calls":calls,"native":true});
            return Ok(None);
        }
        // The checked tables retain width envelopes, not the ordered program.
        // Resolve their original rows lazily, only after the shrink guard.
        let mut rows = HashMap::new();
        let mut program = |index: usize| {
            if let Some(&digest) = rows.get(&index) {
                return Ok(digest);
            }
            let band = &request["bands"][index];
            let ordered = (&band["k"], &band["ops"], &band["points"]);
            let bytes = serde_json::to_vec(&ordered).map_err(|e| e.to_string())?;
            let digest = Sha256::digest(bytes).into();
            rows.insert(index, digest);
            Ok(digest)
        };
        let change = self
            .scale
            .evaluate_with_grow(request, width, calls, choice, |x, z| {
                let Kernel::Grow(c) = kernel else {
                    return Err("expected qualified grow kernel".into());
                };
                let p = Engine::reached_product(&c.tables, &c.root, x, z, &mut program)?;
                Ok(MiddleProduct {
                    base: p.cost.base,
                    rotations: p.cost.rotations,
                    peak: p.peak,
                    halves: [p.rx, p.rz],
                    reached: Some(p.reached),
                })
            })
            .map_err(|e| format!("{output_role}: {e}"))?;
        let reserve = change.halves[0]
            .checked_add(change.halves[1])
            .ok_or("CT reserve overflow")?;
        self.omitted += &change.bound;
        self.reserved += change.declaration.as_ref().unwrap_or(&change.bound);
        self.catalyst = self.catalyst.max(change.catalyst);
        self.changes[output_role] = json!({"choice":spec,"width":width,"calls":calls,
            "parameter":change.parameter,"error_ppb_ceil":self.scale.ppb(&change.bound)?,
            "workspace":change.workspace,"owner_reserve":reserve,"serial":change.serial,
            "catalyst":change.catalyst});
        let mut unit = Unit {
            base: change.base,
            rotations: change.rotations,
            peak: change.workspace,
            serial: change.serial,
            reference: json!({"kernel":"driver12","selection":spec,"workspace":reserve,
                "half_reserves":change.halves,"serial":change.serial,"serial_workspace":change.serial,
                "catalyst":change.catalyst}),
            ..Unit::default()
        };
        if let Some(digest) = change.reached_sha256 {
            unit.reference["reached_sha256"] = json!(digest);
        }
        Ok(Some((unit, reserve)))
    }

    pub fn finish(mut self, mut ledger: Value) -> Result<Value> {
        // A persistent gradient can share neither the owners nor the serial
        // interval. Append it once, after the phase-local maximum was taken.
        let width = self.catalyst;
        if width > 0 {
            if width < 4 {
                return Err("#397 requires a shared catalyst of at least four bits".into());
            }
            let start = number(&ledger, "Q_disjoint")?;
            for field in ["Q_live", "Q_disjoint", "live_extra", "disjoint_extra"] {
                let total = number(&ledger, field)?
                    .checked_add(width)
                    .ok_or("driver layout overflow")?;
                ledger[field] = json!(total);
            }
            ledger["disjoint_half_open"]["fourier"] = json!([start, ledger["Q_disjoint"]]);
            let prep = Unit {
                base: 1u32.into(),
                rotations: (width - 3).into(),
                reference: json!({"kernel":"phase_gradient_prep","width":width}),
                ..Unit::default()
            };
            ledger["parts"]
                .as_array_mut()
                .ok_or("missing parts")?
                .push(prep.part("fourier_prep", 1));
            self.required_synthesis["fourier_prep"] = json!("ross_selinger");
        }
        ledger["fourier_effects"] = json!({"error_ppb_ceil":self.scale.ppb(&self.omitted)?,
            "reserved_ppb_ceil":self.scale.ppb(&self.reserved)?,"reserved_units60":self.scale.units60(&self.reserved),"changes":self.changes,
            "required_synthesis":self.required_synthesis,"catalyst":width,
            "scope":"one run; omission only; price all rotations including catalyst preparation by role"});
        Ok(ledger)
    }
}

pub(super) fn compile(
    drivers: &mut Option<Drivers<'_>>,
    role: &str,
    request: &Value,
    width: u64,
    count: u128,
) -> Result<(Value, u64)> {
    compile_as(drivers, role, role, request, width, count)
}

pub(super) fn compile_as(
    drivers: &mut Option<Drivers<'_>>,
    config_role: &str,
    output_role: &str,
    request: &Value,
    width: u64,
    count: u128,
) -> Result<(Value, u64)> {
    let mut kernel = if config_role == "exponent" {
        Kernel::qualify(request)?
    } else {
        Kernel::qualify(request).map_err(|e| format!("{output_role}: {e}"))?
    };
    let selected = match drivers {
        Some(plan) => plan.selected(config_role, output_role, request, &kernel, width, count)?,
        None => None,
    };
    let (mut unit, reserve) = match selected {
        Some(pair) => pair,
        None => transform(&mut kernel, width)?,
    };
    bind(&mut unit, request, width, 0, false)?;
    Ok((unit.part(output_role, count), reserve))
}
