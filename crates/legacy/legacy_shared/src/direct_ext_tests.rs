use forshor_schema::Rational;
use legacy_shared::synthesis_data::*;
use num_bigint::BigUint;
use num_traits::One;

fn pow10(e: u32) -> BigUint {
    BigUint::from(10u32).pow(e)
}

#[test]
fn ext_law_reproduces_all_64_certified_rows() {
    assert_eq!(DIRECT_EXT_72_CERTIFIED.len(), 64);
    for &(den, t) in DIRECT_EXT_72_CERTIFIED {
        // eps = 1 / (2 * den)
        let got = direct_ext_bound(&1u32.into(), &(BigUint::from(den) * 2u32)).unwrap();
        assert_eq!(got.1, u64::from(t), "den {den}");
    }
}

#[test]
fn direct_beyond_72_bits() {
    assert_eq!(direct_ext_bound(&1u32.into(), &(BigUint::one() << 80)).unwrap(), (79, 326));
    assert_eq!(direct_ext_bound(&1u32.into(), &(BigUint::one() << 150)).unwrap(), (149, 606));
    assert_eq!(direct_ext_bound(&1u32.into(), &pow10(60)).unwrap(), (199, 806));
}

#[test]
fn direct_floor_boundary() {
    // 1e-60 - 1e-120 = (10^60 - 1) / 10^120
    let den = pow10(120);
    let num = pow10(60) - 1u32;
    assert_eq!(direct_ext_bound(&num, &den), Err(DirectRefusal::BelowFloor));
    assert_eq!(direct_ext_bound(&0u32.into(), &1u32.into()), Err(DirectRefusal::Zero));
}

#[test]
fn direct_le_72_bits_unchanged() {
    // Every live row: the live price equals the table value bit for bit, and the 241-row table is the source.
    for &(d, t) in DIRECT {
        let den = BigUint::from(d) * 2u32;
        let p = direct_rotation_price(&1u32.into(), &den, RotationBasis::V111Live).unwrap();
        assert_eq!(p.basis, "LIVE_TABLE");
        let want = Rational::parse(&format!("{}/1", t as u128)).ok();
        if t.fract() == 0.0 {
            assert_eq!(Some(p.t_per_rotation), want, "den {d}");
        } else {
            // exact dyadic value of the f64
            let ratio = p.t_per_rotation.num().to_string().parse::<f64>().unwrap()
                / p.t_per_rotation.den().to_string().parse::<f64>().unwrap();
            assert_eq!(ratio, t, "den {d}");
        }
    }
    // beyond 2^-73 the live basis falls to the bound
    let p = direct_rotation_price(&1u32.into(), &(BigUint::one() << 150), RotationBasis::V111Live).unwrap();
    assert_eq!((p.basis, p.t_per_rotation.to_string()), ("BOUND", "606/1".to_string()));
}

#[test]
fn direct_prices_at_sampled_mean_1e12() {
    let p = direct_rotation_price(&1u32.into(), &pow10(12), RotationBasis::SampledMean).unwrap();
    assert_eq!(p.t_per_rotation.to_string(), "250685/2048");
    assert_eq!(p.basis, "SAMPLED_MEAN");
}

#[test]
fn below_panel_prices_at_bound_and_is_marked() {
    let p = direct_rotation_price(&1u32.into(), &pow10(16), RotationBasis::SampledMean).unwrap();
    assert_eq!(p.basis, "BOUND");
    assert_eq!(p.t_per_rotation, Rational::from_int(4 * u128::from(p.k) + 10));
}

#[test]
fn between_grid_rows_uses_finer_row() {
    let at = |num: u32, e: u32| {
        direct_rotation_price(&num.into(), &pow10(e), RotationBasis::SampledMean).unwrap()
    };
    // eps = 3e-13 = 3/10^13 prices at the 1e-13 row, never the 1e-12 row.
    let p = direct_rotation_price(&3u32.into(), &pow10(13), RotationBasis::SampledMean).unwrap();
    assert_eq!(p.t_per_rotation, at(1, 13).t_per_rotation);
    assert_ne!(p.t_per_rotation, at(1, 12).t_per_rotation);
}

#[test]
fn floor_and_zero_refuse_under_every_basis() {
    for basis in [RotationBasis::V111Live, RotationBasis::SampledMean] {
        assert_eq!(direct_rotation_price(&1u32.into(), &pow10(61), basis), Err(DirectRefusal::BelowFloor));
        assert_eq!(direct_rotation_price(&0u32.into(), &1u32.into(), basis), Err(DirectRefusal::Zero));
    }
}
