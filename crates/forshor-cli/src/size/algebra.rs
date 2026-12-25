//! Exact additive charges and a closed, unbalanced leaf implementation.
//! Widths are bit counts, not the integer being factored.
use crate::json::Result;
use num_bigint::BigUint as Nat;
use num_traits::{One, ToPrimitive, Zero};
use serde_json::{json, Value};

pub fn nat(v: &Value) -> Result<Nat> {
    if let Some(n) = v.as_u64() {
        return Ok(n.into());
    }
    let raw = match v {
        Value::Number(n) => n.as_str(),
        Value::String(s) => s.as_str(),
        _ => return Err("size_integer_or_decimal_string"),
    };
    if raw.is_empty()
        || raw.len() > 128
        || raw.len() > 1 && raw.starts_with('0')
        || !raw.bytes().all(|x| x.is_ascii_digit())
    {
        return Err("noncanonical_size");
    }
    raw.parse().map_err(|_| "size_integer")
}

pub fn width(v: &Value) -> Result<Nat> {
    let w = nat(v)?;
    if w.is_zero() || w.bits() > 192 {
        return Err("width_range");
    }
    Ok(w)
}

pub fn small(n: &Nat) -> Result<u64> {
    n.to_u64().ok_or("component_width_limit")
}

#[derive(Default, Clone)]
pub struct Charge {
    pub base: Nat,
    pub rotations: Nat,
}

impl Charge {
    pub fn add(&mut self, other: &Self, times: &Nat) {
        self.base += &other.base * times;
        self.rotations += &other.rotations * times;
    }

    pub fn from_row(row: &Value) -> Result<Self> {
        Ok(Self {
            base: nat(row.get("base_T").unwrap_or(&row["base"]))?,
            rotations: nat(&row["rotations"])?,
        })
    }

    pub fn terms(&self) -> Value {
        json!({"base_T":self.base.to_string(),"rotations":self.rotations.to_string()})
    }
}

// A terminal ProductPhaseLeaf, before any balancing or padding. Two sign
// corrections are computed/uncomputed; control costs 4 per product bit.
pub fn leaf(x: &Nat, z: &Nat, controlled: bool) -> Charge {
    let r = x + z;
    let mut base = (x * z * 2u32 - x.max(z) + &r * 2u32 - 2u32) * 8u32;
    if controlled {
        base += &r * 4u32;
    }
    Charge { base, rotations: r }
}

fn twiddle(n: &Nat) -> Charge {
    if n <= &Nat::one() {
        return Charge::default();
    }
    let left = n >> 1usize;
    leaf(&(&left + 1u32), &(n - &left + 1u32), false)
}

/// At depth d there are r nodes of width q+1 and (2^d−r) nodes
/// of width q where (q,r)=divmod(n,2^d). Nodes of width 0/1 cost zero.
pub fn transform(n: &Nat) -> Charge {
    let mut total = Charge::default();
    let mut level = Nat::one();
    for depth in 0..n.bits() {
        if &level >= n {
            break;
        }
        let q = n >> depth;
        let r = n - (&q << depth);
        total.add(&twiddle(&q), &(&level - &r));
        if !r.is_zero() {
            total.add(&twiddle(&(q + 1u32)), &r);
        }
        level <<= 1usize;
    }
    // Adjacent dyadic intervals agree at their common endpoint. Use the
    // closed rotation count rather than requiring any symbolic unrolling.
    let k = n.bits() - 1;
    let closed = n * (k + 4) - (Nat::one() << (k + 1)) - 2u32;
    debug_assert_eq!(total.rotations, closed);
    total.rotations = closed;
    total
}

/// One oneQubit negation (complement + Gidney's 2015 one-borrowed-bit
/// increment): the closed form from w = 7, the generated circuit below.
pub fn negation(w: &Nat) -> Nat {
    if let Some(small) = w.to_u64().filter(|w| *w < 7) {
        return Nat::from(forshor_product::negation_toffoli(small));
    }
    if w.bit(0) {
        w * 10u32 - 18u32
    } else {
        w * 12u32 - 28u32
    }
}

pub fn fit(total: &Charge, method: &str) -> Result<Value> {
    let base = total.base.to_f64().ok_or("fit_range")?;
    let r = total.rotations.to_f64().ok_or("fit_range")?;
    let rate = if r == 0.0 {
        0.0
    } else {
        match method {
            "ross_selinger" => 3.075 * (200.0 * r).log2() + 0.86,
            "fallback" => 1.03 * (100.0 * r).log2() + 5.75,
            "mixed_fallback" => 0.53 * (100.0 * r).log2() + 4.86,
            "direct" => match total
                .rotations
                .to_u64()
                .and_then(|n| native_synthesis::reference_rate(n, method).ok())
            {
                Some(price) => price,
                None => {
                    return Ok(json!({"T":null,"rate":null,"kind":"unavailable",
                    "reason":"direct_grid_unavailable","word_certificate":false,
                    "per_rotation_share":format!("1/{}",&total.rotations*200u32)}))
                }
            },
            _ => return Err("synthesis_method"),
        }
    };
    let t = base + r * rate;
    if !t.is_finite() {
        return Err("fit_range");
    }
    Ok(
        json!({"T":t,"rate":rate,"kind":if method=="ross_selinger" {"FIT"}else{"expected_model"},
        "per_rotation_share":if r==0.0 {None}else{Some(format!("1/{}",&total.rotations*200u32))},
        "word_certificate":false}),
    )
}
