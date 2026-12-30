//! Controlled catalytic phase-product factors for the #397 board at modulus width `n`.
#![forbid(unsafe_code)]

use forshor_schema::geometry::OrderFindingGeometry;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde_json::Value;
use std::sync::Mutex;
use census_budget::Budget;

static ROUND_CACHE: Mutex<Vec<((u32, u8, usize), Vec<(BigInt, BigUint)>)>> = Mutex::new(Vec::new());

/// Bit width of the pinned board base below.
const BOARD_BITS: u32 = 2048;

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

// E1 has already evaluated the reserve guard. Either shape has one
// sub-product at the original angle, with the work register on the right.
fn expansion(part: &Value, step: u8, geo: &OrderFindingGeometry) -> Result<(u64, u64), String> {
    let (rounds, side) = (geo.x_w, geo.work_w + 1);
    let x = match step {
        1 => geo.data_carry_w,
        5 => geo.data_carry_w + 1,
        _ => return Err("controlled factors require step 1 or 5".into()),
    };
    if part["site"] != "balanced_cphase_product"
        || part["xw"] != x
        || part["zw"] != side
        || part["count"] != rounds
    {
        return Err("controlled step/part mismatch".into());
    }
    let expansion = part["expansion"].as_array().ok_or("missing E1 expansion")?;
    let [sub] = expansion.as_slice() else {
        return Err("expected one controlled sub-product".into());
    };
    let width = sub["xw"].as_u64().ok_or("missing controlled width")?;
    if sub["site"] != "cphase_product"
        || (width != x && width != side)
        || sub["zw"] != side
        || sub["count"] != 1
    {
        return Err("invalid controlled square or rectangle expansion".into());
    }
    let rotations = part["rotations"].as_u64().ok_or("missing E1 rotations")?;
    if rotations == 0 || rotations % rounds != 0 {
        return Err("invalid E1 rotation count".into());
    }
    Ok((width, rotations / rounds))
}

// #397 leaf_census.round_r. For step 5, inversion commutes with squaring
// in the unit group: compute one inverse, then square that residue instead.
fn enumerating_multipliers(
    a: &BigUint,
    n: &BigUint,
    step: u8,
    rounds: usize,
) -> Result<Vec<(BigInt, BigUint)>, String> {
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
            // The pinned base is a unit, so every power is nonzero.
            if c.is_zero() {
                BigUint::zero()
            } else {
                &c - 1u32
            }
        } else if c.is_one() {
            BigUint::zero()
        } else {
            n + 1u32 - &c
        };
        out.push((r.into(), n.clone()));
    }
    Ok(out)
}

fn multipliers(
    a: &BigUint,
    n: &BigUint,
    step: u8,
    rounds: usize,
) -> Result<Vec<(BigInt, BigUint)>, String> {
    let width_n = n.bits();
    if width_n == u64::from(BOARD_BITS) || rounds < 256 {
        return enumerating_multipliers(a, n, step, rounds);
    }
    let c0 = match step {
        1 => a % n,
        5 => a.modinv(n).ok_or("noninvertible step 5 base")?,
        _ => return Err("unexpected controlled step".into()),
    };
    let mut cache = std::collections::HashMap::<u64, BigInt>::new();
    let mut exp = 1u64 % width_n;
    let mut out = Vec::with_capacity(rounds);
    for e in 0..rounds {
        if e != 0 {
            exp = (exp * 2) % width_n;
        }
        let r = cache
            .entry(exp)
            .or_insert_with(|| {
                let c = c0.modpow(&BigUint::from(exp), n);
                let mag = if step == 1 {
                    if c.is_zero() {
                        BigUint::zero()
                    } else {
                        &c - 1u32
                    }
                } else if c.is_one() {
                    BigUint::zero()
                } else {
                    n + 1u32 - &c
                };
                mag.into()
            })
            .clone();
        out.push((r, n.clone()));
    }
    Ok(out)
}

/// The board instance's base at its own width. Off that width the base is 2, a unit of every
/// odd modulus.
pub fn base(geo: &OrderFindingGeometry) -> BigUint {
    if geo.n == BOARD_BITS {
        BigUint::parse_bytes(BASE.as_bytes(), 16).expect("pinned board base")
    } else {
        BigUint::from(2u32)
    }
}

/// Return #397 `_Rounds.terms()` as (signed base paths, per-call multipliers).
/// `part` is E1 `reference.parts[0]` for step 1 or `[1]` for step 5. Each
/// `(num, den, lx, lz, mult)` yields `mult` turns `frac(num*r / (den*N))`
/// at round `(r, N)`. Multipliers stay in exponent-bit order, including zeros.
pub fn factors(
    request: &Value,
    geo: &OrderFindingGeometry,
    part: &Value,
    step: u8,
) -> Result<(Vec<(BigInt, BigUint, u64, u64, u64)>, Vec<(BigInt, BigUint)>), String> {
    let (width, sites) = expansion(part, step, geo)?;
    let paths = native_grow::signed_paths(request, geo, width, sites)?;
    let base = base(geo);
    // One operation per round multiplier, paid before computing them.
    let (_, side) = if step == 1 { geo.step1_dims } else { geo.step5_dims };
    let cap = census_budget::census_cap(sites, geo.x_w, side).unwrap_or(u128::MAX);
    let mut budget = Budget::new(cap);
    budget
        .charge(u128::from(geo.x_w))
        .map_err(|()| census_budget::exceeded(&budget))?;
    let count = usize::try_from(geo.x_w).map_err(|_| "round count")?;
    if let Ok(cache) = ROUND_CACHE.lock() {
        if let Some((_, cached)) = cache.iter().find(|((n, s, c), _)| *n == geo.n && *s == step && *c == count) {
            return Ok((paths, cached.clone()));
        }
    }
    let rounds = multipliers(&base, &native_grow::modulus(geo), step, count)?;
    if let Ok(mut cache) = ROUND_CACHE.lock() {
        if cache.len() >= 8 {
            cache.remove(0);
        }
        cache.push(((geo.n, step, count), rounds.clone()));
    }
    Ok((paths, rounds))
}

#[test]
fn legacy_rounds_base_is_the_instance_at_2048_and_two_elsewhere() {
    let at = |n| base(&OrderFindingGeometry::for_n(n).unwrap());
    assert!(at(2048).bits() > 2000);
    assert_eq!(at(128), BigUint::from(2u32));
    assert_eq!(at(16384), BigUint::from(2u32));
}

#[test]
fn small_rounds() {
    // From #397 leaf_census.round_r(step, Instance(N=n, a=2, ...), 8).
    for (n, step, expected) in [
        (15u32, 1, [1, 3, 0, 0, 0, 0, 0, 0]),
        (15, 5, [8, 12, 0, 0, 0, 0, 0, 0]),
        (21, 1, [1, 3, 15, 3, 15, 3, 15, 3]),
        (21, 5, [11, 6, 18, 6, 18, 6, 18, 6]),
    ] {
        let got = multipliers(&2u32.into(), &n.into(), step, expected.len()).unwrap();
        let want = expected.map(|r| (BigInt::from(r), BigUint::from(n)));
        assert_eq!(got, want);
    }
    assert!(multipliers(&3u32.into(), &15u32.into(), 5, 8).is_err());
}

#[test]
fn closed_form_orbit_matches_enumerating_multipliers_across_widths() {
    for n in [128u32, 256, 512, 1024, 2048, 4096] {
        let geo = OrderFindingGeometry::for_n(n).unwrap();
        let m = native_grow::modulus(&geo);
        let a = base(&geo);
        for step in [1u8, 5] {
            let fast = multipliers(&a, &m, step, geo.x_w as usize).unwrap();
            assert_eq!(fast.len(), geo.x_w as usize);
            if n == 2048 {
                let slow = enumerating_multipliers(&a, &m, step, 32).unwrap();
                assert_eq!(&fast[..32], &slow[..]);
            } else {
                let k = (n as usize).ilog2() as usize;
                let slow = enumerating_multipliers(&a, &m, step, k).unwrap();
                assert_eq!(&fast[..k], &slow[..]);
                let top_m = (BigUint::one() << n) - 1u32;
                let top_fast = multipliers(&a, &top_m, step, geo.x_w as usize).unwrap();
                let top_slow = enumerating_multipliers(&a, &top_m, step, geo.x_w as usize).unwrap();
                assert_eq!(top_fast, top_slow);
            }
        }
    }
}
