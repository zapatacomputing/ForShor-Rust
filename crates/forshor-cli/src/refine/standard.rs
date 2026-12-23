//! Bind actual signed leaf occurrences of the Standard arithmetic sites.
//! This projection excludes transforms, unsigned wrappers and comparator logic.
use super::Block;
use crate::json::{object, Result};
use serde_json::{json, Value};

fn integer(v: &Value) -> Result<u64> {
    v.as_u64().ok_or("reference_integer")
}
fn interval(v: &Value) -> Result<Vec<u64>> {
    Ok((integer(&v[0])?..integer(&v[1])?).collect())
}

struct Register {
    active: Vec<u64>,
    spare: Vec<u64>,
}
impl Register {
    fn extended(row: &Value, carry: bool, skip: bool) -> Result<Self> {
        let mut active = interval(&row["active"])?;
        let spare = interval(&row["reserve"])?;
        // Data's carry is unavailable to Step 1. Steps 2 and 5 append it
        // before the sign wire. Work and scratch have no carry prefix.
        let take = 1 + usize::from(carry || skip);
        let prefix = spare
            .get(usize::from(skip)..take)
            .ok_or("extension_capacity")?;
        active.extend_from_slice(prefix);
        Ok(Self {
            active,
            spare: spare[take..].to_vec(),
        })
    }
}

fn fraction(n: u64, d: u64) -> [u64; 2] {
    let (mut a, mut b) = (n, d);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    [n / a, d / a]
}

pub fn bind(input: &Value) -> Result<(Vec<Block>, Value)> {
    let msg = object(input, &["modulus", "base", "bases", "h", "providers"])?;
    if msg.contains_key("base") && msg.contains_key("bases") {
        return Err("conflicting_bases");
    }
    let modulus = integer(&input["modulus"])?;
    let h = integer(&input["h"])?;
    if modulus >= 1 << 30 || !(2..=16).contains(&h) {
        return Err("reference_trace_domain");
    }
    let providers = object(&input["providers"], &["step1", "step2", "step4", "step5"])?;
    if providers.len() != 4 {
        return Err("missing_site_provider");
    }
    let geo = if msg.contains_key("bases") {
        let sched = forshor_schema::parse_bases(modulus.into(), &input["bases"])
            .map_err(|_| "reference_instance")?;
        if sched.total_rounds() > 128 {
            return Err("reference_trace_domain");
        }
        native_literal::geometry_multi(&sched, h as u32).map_err(|_| "reference_instance")?
    } else {
        let base = integer(&input["base"])?;
        native_literal::geometry(&base.into(), &modulus.into(), h as u32)
            .map_err(|_| "reference_instance")?
    };
    let n = integer(&geo["n"])?;
    let w = integer(&geo["work"])?;
    let s = integer(&geo["scratch"])?;
    if s > 30 || native_guards::dyadic_work(n as u32, h as u32) != Some(w as u32) {
        return Err("reference_trace_width");
    }
    let layout = &geo["layout"];
    let no_carry = Register::extended(&layout["data"], false, true)?;
    let data = Register::extended(&layout["data"], true, false)?;
    let work = Register::extended(&layout["work"], false, false)?;
    let scratch = Register::extended(&layout["scratch"], false, false)?;
    let mut blocks = Vec::new();
    for row in geo["rows"].as_array().ok_or("power_rows")? {
        let round = integer(&row[0])?;
        let control = integer(&row[1])?;
        let residue = |i: usize| {
            row[i]
                .as_str()
                .ok_or("row_residue")?
                .parse::<u64>()
                .map_err(|_| "row_residue")
        };
        let transfer = fraction(2 * modulus, 1 << (n + w + 1));
        let comparison = fraction(2 * modulus, 1 << s);
        for (step, second, x, z, angle, ctrl, inverse) in [
            (
                1,
                false,
                &no_carry,
                &work,
                fraction(2 * residue(4)?, modulus),
                Some(control),
                false,
            ),
            (2, false, &work, &data, transfer, None, false),
            (4, false, &work, &scratch, comparison, None, false),
            (4, true, &work, &scratch, comparison, None, true),
            (
                5,
                false,
                &data,
                &work,
                fraction(2 * residue(5)?, modulus),
                Some(control),
                true,
            ),
        ] {
            let call = json!({"angle":angle,"control":ctrl,"direction":if inverse{"adjoint"}else{"forward"},
                "provider":providers[&format!("step{step}")]});
            let spec = json!({"x":x.active,"z":z.active,"x_reserve":x.spare,"z_reserve":z.spare,"calls":[call]});
            blocks.push(Block::new(spec, Some((round, step, second)))?);
        }
    }
    Ok((blocks, geo))
}
