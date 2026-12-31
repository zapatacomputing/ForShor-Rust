// instance.N, forshor-submissions 2ed81b01.
const MODULUS: &str = concat!(
    "9d07bee21f9556cc2f65685c896c833c653dd8ac68daaab5853b54bf62e92cfb",
    "22f65a2a989b5427d7af795a40cba79e4539567cc010e3505e0b0c8ebbc967ea",
    "e5e507739c1b22467f8525138aa97cd11273714b1bcd311a4df3c63d6eb0e5f7",
    "f775d2541d70f52c55beda6d11057c8d75116b5ad29503b9270e159039430dff",
    "546cf9f6fa33e4698b4b7ef9313cdfec29caae7a8d165eb03bdda329ea985a9c",
    "47ca4b8eb03e7b7c3d68799ec6f98f7651f8d501c9327208e95229cd0863604a",
    "4ce866c4d447fb9b5f3beb5bea23c781e37b48c27b2db088106d178b65c5be69",
    "ead57085a37e0d4c6dc89279211de5b98ee2c9eee8a09a82c74e6093c9a2f51b"
);
use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde_json::Value;
// evaluation/export_v2/data/board_instance.json, instance.a, 2ed81b01.
const BASE: &str = concat!(
    "448cafb4216627dd0f8d0faefa43d318a85e1a2fd5cde418b2052b0e0f640387",
    "0ca485430b71dfdf6d661b2c1e4ae7ae1c22139122ef21610462725b06858fe0",
    "3450b6b7a8f84bb7a635a281be99bc18ce175155466575453d546bb4b854a038",
    "a082e11930103f444de39aa635af8fb82eed13834c291a64502e603c6ad64ac9",
    "6f35e7f2ef8cc738bcba4e131b17ccaa083de33288625bb3e08b21476dea2002",
    "6dcdda79134194545a522203d4b13ee097c8d50f95af5769ac3067d8fecb8b43",
    "04860ffbc8984fd34eb15893f2b187ce7a7e245b574a0d010e36128421f12d80",
    "2b63f5f10144ac9506b13f3ae520bbcf4b2b564137a2636079ba188077494d7c"
);

fn integer(v: &Value) -> Result<BigUint, String> {
    let text = if v.is_number() {
        v.to_string()
    } else {
        v.as_str().ok_or("instance integer")?.to_owned()
    };
    if text.len() > 4933 || text.starts_with('0') || !text.bytes().all(|b| b.is_ascii_digit()) {
        return Err("invalid positive instance integer".into());
    }
    text.parse().map_err(|_| "instance integer".into())
}

pub fn bind(ledger: &Value, bits: u64, controlled: bool) -> Result<(BigUint, Option<BigUint>), String> {
    let (n, base) = match (ledger.get("modulus"), ledger.get("base")) {
        (None, None) if bits == 2048 => (
            BigUint::parse_bytes(MODULUS.as_bytes(), 16).unwrap(),
            BigUint::parse_bytes(BASE.as_bytes(), 16),
        ),
        (Some(n), b) => (integer(n)?, b.map(integer).transpose()?),
        _ => return Err("need an explicit modulus outside the #397 instance".into()),
    };
    if n.bits() != bits || bits > u64::from(forshor_schema::geometry::MAX_N) || !n.bit(0) {
        return Err("expected odd n-bit modulus, n <= 2048".into());
    }
    if let Some(a) = &base {
        if a.is_one() || a >= &n || a.modinv(&n).is_none() {
            return Err("base must be a nontrivial unit below N".into());
        }
    } else if controlled {
        return Err("controlled kicks require an instance base".into());
    }
    let n_bits = u32::try_from(bits).map_err(|_| "expected odd n-bit modulus, n <= 2048".to_string())?;
    let canon_n = forshor_schema::geometry::board_modulus_for_n(n_bits);
    let canon_a = if controlled || base.is_some() {
        Some(forshor_schema::geometry::board_base(n_bits))
    } else {
        None
    };
    Ok((canon_n, canon_a))
}

// #397 leaf_census.round_r. For step 5, inversion commutes with squaring
// in the unit group: compute one inverse, then square that residue instead.
pub fn multipliers(
    a: &BigUint,
    n: &BigUint,
    step: u8,
    rounds: usize,
) -> Result<Vec<BigUint>, String> {
    let mut c = match step {
        1 => a % n,
        5 => a.modinv(n).ok_or("noninvertible step 5 base")?,
        _ => return Err("unexpected controlled step".into()),
    };
    let mut out = Vec::with_capacity(rounds);
    for e in 0..rounds {
        if e != 0 {
            c = (&c * &c) % n;
        }
        let r = if step == 1 {
            // The validated base is a unit, so every power is nonzero.
            &c - 1u32
        } else if c.is_one() {
            BigUint::zero()
        } else {
            n + 1u32 - &c
        };
        out.push(r);
    }
    Ok(out)
}

/// Multi-generator controlled-kick multiplier sequence honoring per-generator `invert`.
pub fn multipliers_schedule(
    schedule: &forshor_schema::GeneratorSchedule,
    step: u8,
) -> Result<Vec<BigUint>, String> {
    if step != 1 && step != 5 {
        return Err("unexpected controlled step".into());
    }
    let mut out = Vec::with_capacity(schedule.total_rounds() as usize);
    let n = &schedule.modulus;
    for term in &schedule.terms {
        let inv = term.base.modinv(n).ok_or("noninvertible base")?;
        let use_inv = (step == 5) ^ term.invert;
        let mut c = if use_inv { inv } else { &term.base % n };
        for e in 0..term.width {
            if e != 0 {
                c = (&c * &c) % n;
            }
            let r = if step == 1 {
                &c - 1u32
            } else if c.is_one() {
                BigUint::zero()
            } else {
                n + 1u32 - &c
            };
            out.push(r);
        }
    }
    Ok(out)
}
