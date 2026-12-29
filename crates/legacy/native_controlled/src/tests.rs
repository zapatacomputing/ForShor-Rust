use super::*;

// One six-bit leaf occurring seven times, with a unit round factor.
fn leaf(num: i128, den: BigUint, rate: f64) -> Value {
    let one = BigUint::from(1u32);
    let mut digits = vec![0; DEFAULT_LIMBS];
    digits[0] = 1;
    let rounds = [Round {
        r: &one,
        digits,
        times: 1,
    }];
    let test = Test::new(1_000_000_000, rate).unwrap();
    let paths = [(num.into(), den, 3, 3, 7)];
    cumulative(accumulate(&paths, &rounds, &one, &test).unwrap(), 42, 7)
}

#[test]
fn dyadic_boundary_and_reflection() {
    // #397 kick_overlay.nearest_grid, R=10^9. The true cutoff lies
    // 0.446... units above the downward screen. Only nondyadics may use it.
    let q = 962_032_600_115i128;
    let scale = BigUint::from(1u32) << 80usize;
    for (num, factor, deviation) in [
        (q, 1u32, 4.999999999997681e-12),
        (3 * q + 1, 3, 4.999999999999413e-12),
        (4 * q + 1, 4, 0.0),
        (3 * (4 * q + 1), 12, 0.0), // unreduced dyadic
        (q + 1, 1, 0.0),
    ] {
        let positive = leaf(num, &scale * factor, 12.0);
        assert_eq!(positive, leaf(-num, &scale * factor, 12.0));
        let cap = &positive["4"];
        assert_eq!(cap["kicks"], if deviation > 0.0 { 7 } else { 0 });
        assert_eq!(cap["deviation"], 7.0 * deviation);
        assert_eq!(cap["identities"], 0);
    }
    let edge = leaf((1 << 48) - q, scale, 125.0);
    assert_eq!(edge["31"]["kicks"], 0);
    assert_eq!(edge["32"]["kicks"], 7);
    assert_eq!(edge["32"]["charge"], 7 * 124);
}

fn geo2048() -> forshor_schema::geometry::OrderFindingGeometry {
    forshor_schema::geometry::OrderFindingGeometry::for_n(2048).unwrap()
}

#[test]
fn assignment_and_single_shell_credit() {
    // Width 4 costs exactly rate, so only widths 3, 2 and 1 fire.
    let bins = leaf(-1, 16u32.into(), 12.0);
    assert_eq!(
        bins["4"],
        json!({"sites":42,"leaves":7,"identities":14,
        "kicks":21,"exact":21,"charge":84,"saving":392,"kicking_leaves":7,
        "gradient":3,"widest":[6,3],"deviation":0.0})
    );
    assert_eq!(bins["4"], bins["32"]);
    let zero = leaf(17, 17u32.into(), 120.0);
    assert_eq!(zero["4"]["identities"], 42);
    assert_eq!(zero["4"]["saving"], 0);
    assert_eq!(zero["4"]["widest"], json!([0, 0]));
    // F1: a binary64 underflow to zero is not a rational equality.
    let tiny = leaf(1, BigUint::from(1u32) << 1200usize, 120.0);
    assert_eq!(tiny["4"]["kicks"], 42);
    assert_eq!(tiny["4"]["exact"], 0);
    assert_eq!(tiny["4"]["gradient"], 1);
}

fn every_offset(bits: usize) {
    let limbs = limbs_for(bits as u64);
    let d = native_grow::modulus(&OrderFindingGeometry::for_n(bits as u32).unwrap()) * 35u32;
    let r = (BigUint::from(1u32) << bits) - 1u32;
    let round = Round {
        r: &r,
        digits: vec![u64::MAX; limbs],
        times: 1,
    };
    let uncertainty = uncertainty(limbs);
    let mask = BigUint::from(u128::MAX);
    let n = bits + 2648;
    for w in [&d - 1u32, &r / 13u32, BigUint::from(1u32)] {
        let words = limbs + 2 + n.div_ceil(64);
        let mut prefix = ((&w << (64 * words)) / &d).to_u64_digits();
        prefix.resize(words, 0);
        prefix.reverse();
        let exact = ((&w * &r) << (128 + n)) / &d;
        for bit in 0..n {
            let a = &prefix[bit / 64..];
            let j = (bit % 64) as u64;
            let p = window(a, &round);
            let fixed = ((&exact >> (n - bit)) & &mask).to_u128().unwrap();
            assert!(fixed.wrapping_sub(p << j) <= uncertainty << j);
            if j != 0 {
                assert!(fixed.wrapping_sub(refine(a, &round, j)) <= uncertainty);
            }
        }
    }
}

#[test]
fn every_offset_in_middle_product_interval() {
    every_offset(2048);
}

#[test]
fn every_offset_in_middle_product_interval_at_4096() {
    every_offset(4096);
}

#[test]
fn legacy_controlled_limbs_and_uncertainty_at_2048_unchanged() {
    assert_eq!(limbs_for(2048), 32);
    assert_eq!(limbs_for(2049), 33);
    assert_eq!(limbs_for(u64::from(MAX_N)), MAX_LIMBS);
    assert_eq!(uncertainty(32), 65);
}

#[test]
fn grouped_rounds_match_enumerating_rounds() {
    let one = BigUint::from(1u32);
    let zero = BigUint::from(0u32);
    let mut d1 = vec![0; DEFAULT_LIMBS];
    d1[0] = 1;
    let d0 = vec![0; DEFAULT_LIMBS];
    let test = Test::new(1_000_000_000, 120.0).unwrap();
    let paths = [((-1i128).into(), 16u32.into(), 3, 3, 7)];
    let enumerated = [
        Round { r: &one, digits: d1.clone(), times: 1 },
        Round { r: &one, digits: d1.clone(), times: 1 },
        Round { r: &one, digits: d1.clone(), times: 1 },
        Round { r: &zero, digits: d0.clone(), times: 1 },
        Round { r: &zero, digits: d0.clone(), times: 1 },
    ];
    let grouped = [
        Round { r: &one, digits: d1, times: 3 },
        Round { r: &zero, digits: d0, times: 2 },
    ];
    let want = cumulative(accumulate(&paths, &enumerated, &one, &test).unwrap(), 210, 35);
    let got = cumulative(accumulate(&paths, &grouped, &one, &test).unwrap(), 210, 35);
    assert_eq!(got, want);
}

#[test]
fn bad_inputs() {
    for (r, rate) in [
        (0, 120.0),
        (1_000, 120.0),
        (u64::MAX, 120.0),
        (1_000_000_000, f64::NAN),
    ] {
        assert!(Test::new(r, rate).is_err());
    }
    let part = json!({"rotations":1_000_000_000});
    assert!(bins(&Value::Null, &geo2048(), &part, 2, 1_000_000_000, 120.0).is_err());
    assert!(bins(&Value::Null, &geo2048(), &part, 1, 999_999_999, 120.0).is_err());
}
