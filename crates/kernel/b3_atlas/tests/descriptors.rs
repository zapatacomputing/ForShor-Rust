use b3_atlas::{claim_units60_ceil, phase_t, Atlas, AtlasId, ATLASES};

fn atlas(id: AtlasId) -> &'static Atlas {
    ATLASES.iter().find(|a| a.id == id).expect("pinned atlas")
}

#[test]
fn phase_t_exact() {
    assert_eq!(phase_t(12158719300, atlas(AtlasId::Pow2Neg41)), 16_827_789_098_393);
    assert_eq!(phase_t(3547293750, atlas(AtlasId::Pow2Neg40)), 4_260_335_266_688);
    assert_eq!(phase_t(177466931907, atlas(AtlasId::Pow2Neg45)), 266_379_639_461_727);
    assert_eq!(phase_t(63750, atlas(AtlasId::Standalone)), 72_675_638);
    assert_eq!(phase_t(1017476460, atlas(AtlasId::Standalone)), 1_159_933_339_165);
    assert_ne!(phase_t(12158719300, atlas(AtlasId::Pow2Neg41)), 16_827_789_098_392);
}

#[test]
fn atlases_ordered_by_expected_t() {
    let ids: Vec<AtlasId> = ATLASES.iter().map(|a| a.id).collect();
    assert_eq!(ids, vec![AtlasId::Standalone, AtlasId::Pow2Neg40, AtlasId::Pow2Neg41, AtlasId::Pow2Neg45]);
    for w in ATLASES.windows(2) {
        let (a, b) = (&w[0], &w[1]);
        assert!((a.t_num as u128) * (b.t_den as u128) < (b.t_num as u128) * (a.t_den as u128));
    }
}

#[test]
fn pinned_descriptors() {
    let want: [(AtlasId, &str, &str, u128, u64, u64); 4] = [
        (AtlasId::Standalone, "standalone-b3-certified-digits/v1",
         "30fd0481b413753e564c48fc57ca430820447d312929cf388bdf70450d258a41", 225_000_000_000, 114001, 100),
        (AtlasId::Pow2Neg40, "full-run-b3-certified-digits/v1",
         "da285fc20507e7a9f8d229bcd5261c1c8514c17cca40489bd8e3369823781873", 1u128 << 40, 120101, 100),
        (AtlasId::Pow2Neg41, "full-run-b3-certified-digits/v1",
         "a58a5ebf24fd8a6bb2054ee50452cc6755454667e28ff5223895b5430937f93d", 1u128 << 41, 138401, 100),
        (AtlasId::Pow2Neg45, "full-run-b3-certified-digits/v1",
         "255c5e7e21f7d4e077eba30efb6e71af7cfc9d295440ad18128d71e0741604cc", 1u128 << 45, 150101, 100),
    ];
    for (a, w) in ATLASES.iter().zip(want.iter()) {
        assert_eq!((a.id, a.rule, a.sha256, a.allowance_den, a.t_num, a.t_den), *w);
    }
}

/// Independent oracle: exact ceiling of sites * 10^60 / den by schoolbook
/// arithmetic on decimal digit vectors (no shared helper with the crate).
fn oracle_claim(sites: u64, den: u128) -> Vec<u8> {
    // numerator as decimal digits: sites followed by 60 zeros
    let mut num: Vec<u8> = sites.to_string().bytes().map(|b| b - b'0').collect();
    num.extend(std::iter::repeat(0).take(60));
    let mut q: Vec<u8> = Vec::new();
    let mut r: u128 = 0;
    for d in num {
        r = r * 10 + d as u128;
        q.push((r / den) as u8);
        r %= den;
    }
    // ceiling
    if r > 0 {
        let mut i = q.len();
        loop {
            i -= 1;
            if q[i] == 9 { q[i] = 0; } else { q[i] += 1; break; }
        }
    }
    let n = q.len();
    assert!(q[..n - 60].iter().all(|&d| d == 0));
    q[n - 60..].to_vec()
}

#[test]
fn claim_units60_ceil_matches_oracle() {
    let cases: [(u64, AtlasId); 8] = [
        (12158719300, AtlasId::Pow2Neg41),
        (3547293750, AtlasId::Pow2Neg40),
        (177466931907, AtlasId::Pow2Neg45),
        (63750, AtlasId::Standalone),
        (1017476460, AtlasId::Standalone),
        (1, AtlasId::Pow2Neg45),
        (0, AtlasId::Pow2Neg40),
        ((1u64 << 40) - 1, AtlasId::Pow2Neg40),
    ];
    for (sites, id) in cases {
        let a = atlas(id);
        assert_eq!(claim_units60_ceil(sites, a).to_vec(), oracle_claim(sites, a.allowance_den),
                   "sites={sites} id={id:?}");
    }
}

#[test]
fn claim_units60_ceil_known_values() {
    // 1 / 2^45 rounded up at 10^-60: 2^-45 = 2.8421709430404007434844970703125e-14 exactly
    let d = claim_units60_ceil(1, atlas(AtlasId::Pow2Neg45));
    let mut want = [0u8; 60];
    let s = b"28421709430404007434844970703125";
    for (i, c) in s.iter().enumerate() { want[13 + i] = c - b'0'; }
    assert_eq!(d, want);
    // 63750 / 225000000000 = 2.8333...e-7 -> last digit rounds up to 4
    let d = claim_units60_ceil(63750, atlas(AtlasId::Standalone));
    assert_eq!(&d[..6], &[0, 0, 0, 0, 0, 0]);
    assert_eq!((d[6], d[7]), (2, 8));
    assert!(d[8..59].iter().all(|&x| x == 3));
    assert_eq!(d[59], 4);
    // zero sites claim nothing
    assert_eq!(claim_units60_ceil(0, atlas(AtlasId::Pow2Neg40)), [0u8; 60]);
}

#[test]
fn claim_out_of_domain_is_fail_closed() {
    // sites >= allowance_den cannot be written as a fraction below one.
    assert_eq!(claim_units60_ceil(1u64 << 40, atlas(AtlasId::Pow2Neg40)), [9u8; 60]);
    assert_eq!(claim_units60_ceil(u64::MAX, atlas(AtlasId::Pow2Neg45)), [9u8; 60]);
    let bad = Atlas { id: AtlasId::Pow2Neg40, rule: "", sha256: "", allowance_den: 0, t_num: 1, t_den: 0 };
    assert_eq!(claim_units60_ceil(0, &bad), [9u8; 60]);
    assert_eq!(phase_t(5, &bad), u128::MAX);
}

#[test]
fn phase_t_extremes() {
    let a = atlas(AtlasId::Pow2Neg45);
    assert_eq!(phase_t(0, a), 0);
    let big = u64::MAX;
    let want = ((big as u128) * 150101 + 99) / 100;
    assert_eq!(phase_t(big, a), want);
}
