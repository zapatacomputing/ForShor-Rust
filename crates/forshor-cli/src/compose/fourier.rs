//! Direct inverse QFT: reverse bit labels, then H(t) followed by controlled
//! phases to higher bits. Only unconditional gates receive projective words.
use crate::json::{object, Result};
use crate::size::algebra::{nat, small, width};
use crate::{bytes, digest};
use num_bigint::BigUint as Nat;
use num_traits::{One, Zero};
use serde_json::{json, Value};

const LIMIT: usize = 65536;

fn verify(a: i64, d: u32, word: &str) -> Result<Value> {
    if word.len() > LIMIT {
        return Err("word_size");
    }
    native_words::verify(a, d, word).map_err(|_| "invalid_word_or_precision_limit")
}

pub fn word(data: &Value) -> Result<Value> {
    object(data, &["board", "a", "d", "word"])?;
    let a = data["a"].as_i64().ok_or("angle_numerator")?;
    let d = data["d"]
        .as_u64()
        .filter(|&n| n <= 256)
        .ok_or("angle_exponent")? as u32;
    let text = data["word"].as_str().ok_or("word")?;
    let witness = verify(a, d, text)?;
    Ok(
        json!({"ok":true,"state":"word_checked","board":"word","qualified":false,"hosted_verdict":false,
        "binding":data,"binding_sha256":digest(&bytes(data)),"certificate":witness,
        "target":"diag(1,exp(2*pi*i*a/2^d))","unit":"2^-128","controlled_use":false}),
    )
}

fn adjoint(text: &str) -> String {
    text.chars()
        .rev()
        .map(|c| match c {
            'T' => 't',
            't' => 'T',
            'S' => 's',
            's' => 'S',
            other => other,
        })
        .collect()
}

struct Layer {
    d: u32,
    t: u64,
    units: Nat,
    checks: Value,
}

pub struct Program {
    cutoff: u32,
    layers: Vec<Layer>,
}

pub struct Ledger {
    pub t: u64,
    pub error: Nat,
    pub evidence: Value,
}

// For d>cut the exact weighted sum of 2^-d is
// ((m-cut-1)*2^(m-cut)+1)/2^m. Use 2π < 44/7 and round *up* once.
pub(crate) fn drop_bound(m: u32, cut: u32) -> Nat {
    if m <= cut {
        return Nat::zero();
    }
    let count = m - cut;
    let numerator = (((Nat::from(count - 1) << count) + 1u32) * 44u32) << 128usize;
    let denominator = Nat::from(7u32) << m;
    (numerator + &denominator - 1u32) / denominator
}

impl Program {
    pub fn parse(spec: &Value) -> Result<Self> {
        object(spec, &["cutoff", "words"])?;
        let cutoff = spec["cutoff"]
            .as_u64()
            .filter(|n| (1..=255).contains(n))
            .ok_or("iqft_cutoff")? as u32;
        let input = spec["words"]
            .as_array()
            .filter(|v| v.len() == (cutoff - 1) as usize)
            .ok_or("iqft_word_coverage")?;
        let mut layers = Vec::with_capacity(input.len());
        let mut length = 0;
        for (i, item) in input.iter().enumerate() {
            object(item, &["d", "negative", "positive"])?;
            let d = i as u32 + 2;
            if item["d"] != d {
                return Err("iqft_word_order");
            }
            let neg = item["negative"].as_str().ok_or("iqft_negative_word")?;
            let pos = match item.get("positive") {
                Some(v) => v.as_str().ok_or("iqft_positive_word")?.to_owned(),
                None => adjoint(neg),
            };
            length += neg.len() + pos.len();
            if length > 2 * LIMIT {
                return Err("iqft_word_volume");
            }
            let negative = verify(-1, d + 1, neg)?;
            let positive = verify(1, d + 1, &pos)?;
            let t = 2 * small(&nat(&negative["t_count"])?)? + small(&nat(&positive["t_count"])?)?;
            let units = nat(&negative["error_units"])? * 2u32 + nat(&positive["error_units"])?;
            let checks = json!({"negative":negative,"positive":positive,"positive_is_derived_adjoint":item.get("positive").is_none()});
            layers.push(Layer {
                d,
                t,
                units,
                checks,
            });
        }
        Ok(Self { cutoff, layers })
    }

    pub fn apply(&self, m: u32) -> Result<Ledger> {
        let pairs = native_guards::iqft_pairs(m).ok_or("iqft_width")?;
        let mut kept = 0u64;
        let mut t = 0u64;
        let mut local = Nat::zero();
        let mut layers = Vec::new();
        for layer in self.layers.iter().take_while(|l| l.d <= m) {
            let d = layer.d;
            let (copies, half) = native_guards::iqft_layer(m, d).ok_or("iqft_layer")?;
            let first = native_guards::qft_control(0, d, m).ok_or("iqft_control")?;
            let last = native_guards::qft_control(copies - 1, d, m).ok_or("iqft_control")?;
            if last != m - 1 || native_guards::qft_control(copies, d, m).is_some() {
                return Err("iqft_range");
            }
            kept += u64::from(copies);
            t += layer.t * u64::from(copies);
            local += &layer.units * copies;
            layers.push(json!({"d":d,"half_angle_denominator_exponent":half,"copies":copies,
                "controls_inclusive":[first,last],"T_per_pair":layer.t,"units_per_pair":layer.units.to_string(),
                "checks":layer.checks}));
        }
        let dropped = drop_bound(m, self.cutoff);
        let error = &local + &dropped;
        let evidence = json!({"width":m,"cutoff":self.cutoff,"pairs":pairs,"kept":kept,"dropped":pairs-kept,
            "T":t,"CNOT":2*kept,"H_shell":m,"SWAP":m/2,"layers":layers,
            "order":"little-endian indices; reverse by SWAPs, then for t=0..m-1 apply H(t), followed by d=2..min(m-t,cutoff), c=t+d-1",
            "pair":"P(-1/2^d) controlled via unconditional halves; each negative word targets -1/2^(d+1) turns",
            "pair_program":[["negative","c"],["negative","t"],["CX","c","t"],["positive","t"],["CX","c","t"]],
            "error":{"unit":"2^-128","word_units":local.to_string(),"omission_units":dropped.to_string(),
              "sum_units":error.to_string(),"event_upper_units":error.clone().min(Nat::one()<<128usize).to_string(),
              "metric":"operator norm after one common global phase; no further coherent control",
              "premises":"ideal Clifford gates and matching inverse Fourier bit convention; complete normalized input and Born event"}});
        Ok(Ledger { t, error, evidence })
    }
}

pub fn standalone(data: &Value) -> Result<Value> {
    object(data, &["board", "rounds", "iqft"])?;
    let m = u32::try_from(small(&width(&data["rounds"])?)?).map_err(|_| "iqft_width")?;
    let ledger = Program::parse(&data["iqft"])?.apply(m)?;
    Ok(
        json!({"ok":true,"state":"iqft_checked","board":"iqft","qualified":false,"hosted_verdict":false,
        "binding":data,"binding_sha256":digest(&bytes(data)),"certificate":ledger.evidence}),
    )
}
