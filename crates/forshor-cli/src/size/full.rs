//! Parameterized scratch comparator. The same dimensions drive the plan,
//! instantiation and the non-overlapping register layout.
use super::algebra::{leaf, nat, negation, small, transform, width, Charge};
use crate::json::{object, Result};
use num_bigint::BigUint as Nat;
use num_traits::{One, Zero};
use serde_json::{json, Value};

pub struct Dimensions {
    pub n: Nat,
    work: Nat,
    rounds: Nat,
    exponents: Vec<Nat>,
    scratch: Nat,
}

impl Dimensions {
    pub fn parse(input: &Value) -> Result<Self> {
        let obj = object(input, &["n", "work", "rounds", "exponents"])?;
        if obj.contains_key("rounds") && obj.contains_key("exponents") {
            return Err("conflicting_exponents");
        }
        let n = width(&input["n"])?;
        let work = width(&input["work"])?;
        let (rounds, exponents) = if obj.contains_key("exponents") {
            let arr = input["exponents"]
                .as_array()
                .filter(|v| !v.is_empty() && v.len() <= forshor_schema::MAX_REGISTERS)
                .ok_or("invalid_exponents")?;
            let mut exps = Vec::with_capacity(arr.len());
            let mut total = Nat::zero();
            for item in arr {
                let w_j = width(item).map_err(|_| "invalid_exponents")?;
                total += &w_j;
                exps.push(w_j);
            }
            (total, exps)
        } else if obj.contains_key("rounds") {
            let r = width(&input["rounds"])?;
            (r.clone(), vec![r])
        } else {
            return Err("invalid_exponents");
        };
        if n < Nat::from(2u32) || work <= n {
            return Err("invalid_dimensions");
        }
        let scratch = &n + &work + 3u32;
        Ok(Self {
            n,
            work,
            rounds,
            exponents,
            scratch,
        })
    }

    fn num_regs(&self) -> usize {
        self.exponents.len()
    }

    fn feedback_count(&self) -> Nat {
        &self.rounds - Nat::from(self.exponents.len() as u64)
    }

    fn body(&self) -> Nat {
        &self.n + &self.work + &self.scratch + 2u32
    }

    fn registers(&self, measured: bool) -> Nat {
        self.body()
            + if measured {
                Nat::one()
            } else {
                self.rounds.clone()
            }
    }
}

// Positive explicit multiplicities. Matrix and branch decisions belong to
// the kernel; only the readout decides between the final IQFT and feedback.
const ROLES: [&str; 9] = [
    "step1", "step5", "step2", "step4", "data", "work", "exponent", "scratch", "own",
];
const COPIES: [u32; 9] = [1, 1, 1, 2, 2, 2, 0, 4, 1];
const OPERANDS: [&str; 9] = [
    "controlled PP(n+1,w+1)",
    "controlled PP(n+2,w+1)",
    "PP(w+1,n+2)",
    "PP(w+1,s+1)",
    "QFT(n+1)",
    "QFT(w)",
    "IQFT(m)",
    "QFT(s)",
    "own(n,s)",
];

pub fn template(measured: bool) -> Value {
    let mut terms = Vec::new();
    for i in 0..ROLES.len() {
        if i == 6 && measured {
            terms.push(json!({"role":"feedback","operator":"one_rotation","multiplicity":"m-1"}));
        } else {
            let multiplicity = if i == 6 {
                "1".into()
            } else {
                format!("{}*m", COPIES[i])
            };
            terms.push(json!({"role":ROLES[i],"operator":OPERANDS[i],"multiplicity":multiplicity}));
        }
    }
    json!({"parameters":{"n":"data bits >= 2","w":"work > n","m":"rounds >= 1"},
        "bindings":{"w":"work","m":"rounds","s":"n+w+3","body":"2*n+2*w+5"},
        "terms":terms,"fold":"sum multiplicity * (base_T, rotations) for each operator",
        "one_shot":"base_T + rotations * t_per_rotation",
        "registers":if measured {"body+1"}else{"body+m"},
        "Q":"registers + chosen_extra + synthesis_ancilla",
        "repeat_law":"sequential k-shot cost: Q unchanged; base_T and rotations multiplied by k"})
}

fn rectangular(d: &Dimensions, measured: bool) -> (Charge, Value) {
    let mut total = Charge::default();
    let mut parts = Vec::new();
    let x = &d.n + 1u32;
    let w = &d.work + 1u32;
    // The template's own adds: one (n+1)-bit and four scratch-width Cuccaro
    // adders (2e-3 Toffoli each, the default adder), and six negations.
    let own = ((&d.n + 1u32) * 2u32 - 3u32
        + ((&d.scratch * 2u32) - 3u32) * 4u32
        + negation(&d.scratch) * 6u32)
        * 4u32;
    for i in 0..ROLES.len() {
        let mut times = &d.rounds * COPIES[i];
        let mut role = ROLES[i];
        let fee = match i {
            0 => leaf(&x, &w, true),
            1 => leaf(&(&x + 1u32), &w, true),
            2 => leaf(&w, &(&x + 1u32), false),
            3 => leaf(&w, &(&d.scratch + 1u32), false),
            4 => transform(&x),
            5 => transform(&d.work),
            6 if measured => {
                role = "feedback";
                times = d.feedback_count();
                Charge {
                    base: Nat::zero(),
                    rotations: Nat::one(),
                }
            }
            6 if d.num_regs() > 1 => {
                for (j, m_j) in d.exponents.iter().enumerate() {
                    let fee = transform(m_j);
                    total.add(&fee, &Nat::one());
                    parts.push(json!({"role": format!("exponent_{j}"), "count": "1", "per_call": fee.terms()}));
                }
                continue;
            }
            6 => {
                times = Nat::one();
                transform(&d.rounds)
            }
            7 => transform(&d.scratch),
            _ => Charge {
                base: own.clone(),
                rotations: Nat::zero(),
            },
        };
        total.add(&fee, &times);
        parts.push(json!({"role":role,"count":times.to_string(),"per_call":fee.terms()}));
    }
    (total, json!(parts))
}

fn fold(row: &Value, d: &Dimensions, measured: bool) -> Result<(Charge, Value)> {
    let data = row["parts"]
        .as_array()
        .filter(|p| p.len() == 9)
        .ok_or("incomplete_template")?;
    // Recycled readout needs only one round of the arithmetic body. Never
    // construct the discarded coherent IQFT at the submitted round count.
    let census_rounds = if measured {
        Nat::one()
    } else {
        d.rounds.clone()
    };
    if row["iqft"] != 6 || nat(&row["base_registers"])? != d.registers(measured) {
        return Err("register_binding");
    }
    let mut total = Charge::default();
    let mut parts = Vec::new();
    for (i, part) in data.iter().enumerate() {
        let mut role = ROLES[i];
        let mut count = if i == 6 || i == 8 {
            Nat::one()
        } else {
            &census_rounds * COPIES[i]
        };
        if nat(&part["count"])? != count
            || (i == 6 && (part["site"] != "qft" || nat(&part["xw"])? != census_rounds))
        {
            return Err("template_binding");
        }
        let mut fee = Charge::from_row(part)?;
        if i == 6 && measured {
            role = "feedback";
            count = d.feedback_count();
            fee = Charge {
                base: Nat::zero(),
                rotations: Nat::one(),
            };
        } else {
            // The legacy own-arithmetic line is stored once for all rounds.
            if i == 8 {
                count = census_rounds.clone();
            }
            if !(&fee.base % &count).is_zero() || !(&fee.rotations % &count).is_zero() {
                return Err("nonintegral_component");
            }
            fee.base /= &count;
            fee.rotations /= &count;
            if measured {
                count *= &d.rounds;
            }
        }
        total.add(&fee, &count);
        let mut term = json!({"role":role,"count":count.to_string(),"per_call":fee.terms()});
        if i < 4 {
            for k in [
                "expansion",
                "placement",
                "nominal_extra",
                "selected_extra",
                "phase_extra",
            ] {
                if let Some(value) = part.get(k) {
                    term[k] = value.clone();
                }
            }
        }
        parts.push(term);
    }
    Ok((total, json!(parts)))
}

fn interval(cursor: &mut Nat, count: &Nat) -> Value {
    let start = cursor.to_string();
    *cursor += count;
    json!([start, cursor.to_string()])
}

fn layout(d: &Dimensions, measured: bool, need: &Value, extra: &Nat) -> Result<Value> {
    let mut end = Nat::zero();
    let mut windows = json!({});
    for (key, size) in [
        ("data", &d.n + 1u32),
        ("work", d.work.clone()),
        ("scratch", d.scratch.clone()),
        ("flag", 1u32.into()),
        (
            "exponent",
            if measured {
                Nat::one()
            } else {
                d.rounds.clone()
            },
        ),
    ] {
        windows[key] = interval(&mut end, &size);
    }
    let limit = &end + extra;
    for name in ["data", "work", "scratch", "exponent"] {
        let capacity = if measured && name == "exponent" {
            Nat::zero()
        } else {
            nat(&need[name])?
        };
        windows[format!("{name}_reserve")] = interval(&mut end, &capacity);
    }
    if end > limit {
        return Err("insufficient_disjoint_space");
    }
    let spare = &limit - &end;
    windows["serial_temporaries"] = interval(&mut end, &spare);
    Ok(windows)
}

pub fn evaluate(
    request: Option<&Value>,
    d: &Dimensions,
    measured: bool,
    disjoint: bool,
) -> Result<(Charge, Nat, Value)> {
    let (cost, parts, live, static_extra, needs) = if let Some(req) = request {
        let (n, w) = (small(&d.n)?, small(&d.work)?);
        let internal = req["overflow"] == "shave";
        if !measured && d.num_regs() > 1 {
            let exps = d
                .exponents
                .iter()
                .map(small)
                .collect::<Result<Vec<_>>>()?;
            let total_r = small(&d.rounds)?;
            if n > 1 << 20 || w > 1 << 20 || exps.iter().any(|&x| x > 1 << 20) || total_r > 1 << 20 {
                return Err("policy_width_limit");
            }
            let row = if internal {
                native_j5param::derive_multi(req, n, w, &exps)
            } else {
                native_param::derive_multi(req, n, w, &exps)
            }
            .map_err(|_| "policy_geometry_or_range")?;
            let data = row["parts"].as_array().ok_or("incomplete_template")?;
            let mut total = Charge::default();
            let mut out_parts = Vec::new();
            for (idx, part) in data.iter().enumerate() {
                let role_name = match idx {
                    0 => "step1".to_string(),
                    1 => "step5".to_string(),
                    2 => "step2".to_string(),
                    3 => "step4".to_string(),
                    4 => "data".to_string(),
                    5 => "work".to_string(),
                    6 => "scratch".to_string(),
                    7 => "own".to_string(),
                    k => format!("exponent_{}", k - 8),
                };
                let mut fee = Charge::from_row(part)?;
                let count = if idx == 7 {
                    d.rounds.clone()
                } else {
                    nat(&part["count"])?
                };
                if !(&fee.base % &count).is_zero() || !(&fee.rotations % &count).is_zero() {
                    return Err("nonintegral_component");
                }
                fee.base /= &count;
                fee.rotations /= &count;
                total.add(&fee, &count);
                let mut term = json!({"role": role_name, "count": count.to_string(), "per_call": fee.terms()});
                if idx < 4 {
                    for k in ["expansion", "placement", "nominal_extra", "selected_extra", "phase_extra"] {
                        if let Some(value) = part.get(k) {
                            term[k] = value.clone();
                        }
                    }
                }
                out_parts.push(term);
            }
            let live = nat(&row["coherent_extra"])?;
            let extra = nat(&row["coherent_disjoint_extra"])?;
            let reserves = &row["reserve_need"];
            let data_r = nat(&reserves["data"])?;
            if data_r.is_zero() {
                return Err("missing_data_carry");
            }
            let mut adjusted = reserves.clone();
            adjusted["data"] = json!((data_r - 1u32).to_string());
            (total, json!(out_parts), live, extra, adjusted)
        } else {
            let m = if measured { 1 } else { small(&d.rounds)? };
            if n > 1 << 20 || w > 1 << 20 || m > 1 << 20 {
                return Err("policy_width_limit");
            }
            let row = if internal {
                native_j5param::derive(req, n, w, m)
            } else {
                native_param::derive(req, n, w, m)
            }
            .map_err(|_| "policy_geometry_or_range")?;
            let (cost, parts) = fold(&row, d, measured)?;
            let live = nat(&row[if measured {
                "measured_extra"
            } else {
                "coherent_extra"
            }])?;
            let extra = nat(&row[if measured {
                "measured_disjoint_extra"
            } else {
                "coherent_disjoint_extra"
            }])?;
            let reserves = &row["reserve_need"];
            let data = nat(&reserves["data"])?;
            if data.is_zero() {
                return Err("missing_data_carry");
            }
            let mut adjusted = reserves.clone();
            adjusted["data"] = json!((data - 1u32).to_string());
            (cost, parts, live, extra, adjusted)
        }
    } else {
        let (cost, parts) = rectangular(d, measured);
        let reserved: u32 = if measured {
            7
        } else {
            7 + 2 * (d.num_regs() as u32)
        };
        // Each terminal product holds its two split bits and its own leaf
        // circuit's ancillas (`tariffs::leaf_need`: product register, row and
        // carries); the widest is Step 4's (work+1) x (scratch+1) leaf.
        let need = |x: &Nat, z: &Nat| x + z + x.max(z) * 2u32;
        let (x, w) = (&d.n + 1u32, &d.work + 1u32);
        let live = [
            need(&x, &w),
            need(&(&x + 1u32), &w),
            need(&w, &(&d.scratch + 1u32)),
        ]
        .into_iter()
        .max()
        .unwrap_or_default()
            + 2u32;
        let live = live.max(3u32.into());
        let static_extra = Nat::from(reserved) + &live - 3u32;
        (
            cost,
            parts,
            live,
            static_extra,
            json!({"data":2,"work":2,"scratch":2,"exponent":2 * (d.num_regs() as u32)}),
        )
    };
    if static_extra < live {
        return Err("reserve_floor");
    }
    let windows = layout(d, measured, &needs, &static_extra)?;
    let registers = d.registers(measured);
    let q = &registers + if disjoint { &static_extra } else { &live };
    Ok((
        cost,
        q,
        json!({"parts":parts,"scratch":d.scratch.to_string(),
        "registers":registers.to_string(),"live_extra":live.to_string(),"disjoint_extra":static_extra.to_string(),
        "disjoint_half_open":windows,"register_convention":"outer logical template; separate synthesis ancilla"}),
    ))
}

/// Partial specialization: keep m symbolic, with an independently priced
/// arithmetic body and an unresolved coherent tail or exact recycled tail.
pub fn specialize(
    request: Option<&Value>,
    input: &Value,
    measured: bool,
    disjoint: bool,
) -> Result<Value> {
    let mut unit = input.clone();
    unit["rounds"] = json!(1);
    let d = Dimensions::parse(&unit)?;
    let (body, q, detail) = evaluate(request, &d, true, disjoint)?;
    let tail = if measured { "(0,m-1)" } else { "IQFT(m)" };
    let mut result = json!({"input":input,"free":"m >= 1; logical coefficients only, subject to formula.domain",
        "pricing":"deferred until substitution; direct grid may be unavailable","body_per_round":body.terms(),
        "charges":format!("m*body_per_round + {tail}"),"body_workspace":detail,
        "verified_factor_bound":null,"instances":[]});
    if measured {
        result["Q_before_synthesis"] = json!(q.to_string());
        result["affine"] = json!({"base_T":[body.base.to_string(),"0"],
            "rotations":[(body.rotations+1u32).to_string(),"-1"],"order":"slope, intercept"});
    } else {
        result["Q_before_synthesis"] = json!("substitute m to determine exponent and IQFT peak");
    }
    Ok(result)
}
