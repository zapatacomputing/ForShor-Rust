//! Declared sampler for randomised rotation protocols, and the pinned mixed-fallback table.
//!
//! A mixed-fallback rotation site runs one component of an exact dyadic mixture, drawn fresh per
//! site and shot. Every weight is `p / 2^m`, so ONE uniform integer of `draw_bits` bits selects a
//! component with exactly its weight (no sampling error term). The width comes from the pinned
//! table (`klmpp-mixed-v1.json`, byte-identical to `data/synthesis/`, pinned in
//! `data/synthesis/pin.json`): a row's `draw_bits` is the empirical maximum over the pinned
//! 2,048-angle panel, not a proven bound. A protocol (e.g. for an angle outside the panel) whose
//! weights need more bits is refused at selection or emission time by [`SamplerDecl::select`] /
//! [`SamplerDecl::admits_weight`], never rounded.
//!
//! Sections are independent: the sampler declaration, then the table and its lookups.
//! Exact integer and rational arithmetic only.
#![forbid(unsafe_code)]

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use std::cmp::Ordering;

use crate::envelope::{Refusal, RefusalClass};
use crate::rotation_pricing::{parse_sampled_mean_ratio, BigRat};

// ---------------------------------------------------------------- sampler declaration

/// How a randomised site draws its component.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SamplerKind {
    /// One uniform integer `u` in `[0, 2^draw_bits)` per site and shot; component `i` is chosen
    /// iff `2^draw_bits * (w_0 + ... + w_{i-1}) <= u < 2^draw_bits * (w_0 + ... + w_i)`.
    ExactDyadicUniform,
}

/// The sampler a randomised site declares. `draw_bits >= 1`: zero is refused on construction and
/// on deserialization.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(try_from = "SamplerDeclRaw")]
pub struct SamplerDecl {
    pub kind: SamplerKind,
    pub draw_bits: u16,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct SamplerDeclRaw {
    kind: SamplerKind,
    draw_bits: u16,
}

impl TryFrom<SamplerDeclRaw> for SamplerDecl {
    type Error = String;
    fn try_from(r: SamplerDeclRaw) -> Result<Self, String> {
        match r.kind {
            SamplerKind::ExactDyadicUniform => Self::exact_dyadic(r.draw_bits).map_err(|e| e.reason),
        }
    }
}

fn sampler_refusal(reason: impl Into<String>) -> Refusal {
    Refusal::new("E:sampler", RefusalClass::Rejection, reason)
}

/// `m` with `w = p / 2^m` in lowest terms and `0 < w <= 1`, else `None`.
fn dyadic_exponent(w: &BigRat) -> Option<u64> {
    if !w.is_positive() || w.cmp_rat(&BigRat::one()) == Ordering::Greater || w.den.count_ones() != 1 {
        return None;
    }
    Some(w.den.bits() - 1)
}

impl SamplerDecl {
    /// An exact-dyadic sampler of `draw_bits` bits; refuses zero bits.
    pub fn exact_dyadic(draw_bits: u16) -> Result<Self, Refusal> {
        if draw_bits == 0 {
            return Err(sampler_refusal("a sampler needs at least one draw bit"));
        }
        Ok(Self { kind: SamplerKind::ExactDyadicUniform, draw_bits })
    }

    /// The declaration for a mixed site at diamond precision `eps_dia`, from the pinned table.
    /// `Ok(None)` when the precision is finer than every row (the site is priced as a direct
    /// word); an error when `eps_dia <= 0`.
    pub fn for_eps(eps_dia: &BigRat) -> Result<Option<Self>, Refusal> {
        try_draw_bits_for(eps_dia)?.map(Self::exact_dyadic).transpose()
    }

    /// Whether `w` is `p / 2^m` with `0 < w <= 1` and `m <= draw_bits`.
    pub fn admits_weight(&self, w: &BigRat) -> bool {
        dyadic_exponent(w).map_or(false, |m| m <= u64::from(self.draw_bits))
    }

    /// The component an integer draw selects: weights must be admitted and sum to exactly 1,
    /// and `draw < 2^draw_bits`. Component `i` is selected by exactly `w_i * 2^draw_bits` draws.
    pub fn select(&self, weights: &[BigRat], draw: &BigUint) -> Result<usize, Refusal> {
        let b = u64::from(self.draw_bits);
        let range = BigUint::one() << b;
        if *draw >= range {
            return Err(sampler_refusal(format!("draw does not fit in {b} bits")));
        }
        let mut cum = BigUint::zero();
        let mut pick = None;
        for (i, w) in weights.iter().enumerate() {
            if !self.admits_weight(w) {
                return Err(sampler_refusal(format!("weight {i} is not p/2^m with m <= {b}")));
            }
            // w * 2^b is an integer because den = 2^m with m <= b
            cum += (w.num.magnitude() << b) / &w.den;
            if pick.is_none() && *draw < cum {
                pick = Some(i);
            }
        }
        if cum != range {
            return Err(sampler_refusal("weights do not sum to exactly 1"));
        }
        pick.ok_or_else(|| sampler_refusal("no component selected"))
    }
}

// ---------------------------------------------------------------- pinned mixed-fallback table
//
// One row per grid precision eps = 10^-k. `mean_T` (equal, byte for byte, to the `mixed` row of
// `sampled_mean_v1.json`) is the only column that prices a site; the other columns are the
// sampler width and certificates. The panel edges come from the rows present: finer rows
// (k = 16..60) merge in off-line in `tools/build_klmpp_mixed_table.py` as a new embedded file,
// with no code change here; the parser refuses a duplicate k.

pub const KLMPP_MIXED_SCHEMA: &str = "forshor.klmpp_mixed/v1";
pub const KLMPP_MIXED_TABLE_JSON: &str = include_str!("klmpp-mixed-v1.json");

/// One row of the mixed-fallback table, every value exact.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KlmppMixedRow {
    pub k: u32,
    pub k_grid: BigRat,
    /// The sampled mean expected T; the only priced column.
    pub mean_t: BigRat,
    /// Upper end of the 95% bootstrap interval of the mean (evidence only).
    pub expected_t_hi: BigRat,
    /// Largest per-angle certified upper end of expected T (evidence only).
    pub expected_t_max: BigRat,
    /// Largest certified diamond distance of one component run without re-drawing: the worst
    /// case over every component of every panel angle, the only sound deterministic bound since
    /// a fixed seed may select any component. At coarse k it can exceed the site eps; a fixed-seed
    /// site then cannot meet its pool and takes the over-pool refusal or fallback path.
    pub max_component_distance: BigRat,
    pub draw_bits: u16,
    /// Largest certified diamond distance of an averaged channel; strictly below `k_grid`.
    pub certified_max: BigRat,
}

#[allow(non_snake_case)]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct KlmppMixedRowRaw {
    k_grid: String,
    mean_T: String,
    expected_T_hi: String,
    expected_T_max: String,
    max_component_distance: String,
    draw_bits: u16,
    certified_max: String,
}

#[derive(Deserialize)]
struct KlmppMixedTableRaw {
    schema: String,
    n_angles: u32,
    rows: Vec<KlmppMixedRowRaw>,
}

fn table_refusal(reason: impl Into<String>) -> Refusal {
    Refusal::new("E:klmpp-mixed-table", RefusalClass::Rejection, reason)
}

/// `k` with `eps == 10^-k`.
fn grid_k(eps: &BigRat) -> Option<u32> {
    if eps.num != BigInt::one() {
        return None;
    }
    let ten = BigUint::from(10u32);
    let mut p = BigUint::one();
    let mut k = 0u32;
    while p < eps.den {
        p *= &ten;
        k += 1;
    }
    (p == eps.den && k > 0).then_some(k)
}

/// Parse and validate the table: schema, grid rows, unique k, certificates strictly below eps,
/// positive values, `mean_T <= expected_T_max`, `draw_bits >= 1`. Rows come back sorted by k.
pub fn parse_klmpp_mixed_table(json: &str) -> Result<Vec<KlmppMixedRow>, Refusal> {
    let raw: KlmppMixedTableRaw = serde_json::from_str(json)
        .map_err(|e| table_refusal(format!("unreadable mixed-fallback table: {e}")))?;
    if raw.schema != KLMPP_MIXED_SCHEMA {
        return Err(table_refusal(format!("unknown table schema {:?}", raw.schema)));
    }
    if raw.n_angles == 0 {
        return Err(table_refusal("mixed-fallback table averages zero angles"));
    }
    let mut rows: Vec<KlmppMixedRow> = Vec::with_capacity(raw.rows.len());
    for r in raw.rows {
        let k_grid = parse_sampled_mean_ratio(&r.k_grid)?;
        let k = grid_k(&k_grid)
            .ok_or_else(|| table_refusal(format!("k_grid {} is not 10^-k", r.k_grid)))?;
        let row = KlmppMixedRow {
            k,
            k_grid,
            mean_t: parse_sampled_mean_ratio(&r.mean_T)?,
            expected_t_hi: parse_sampled_mean_ratio(&r.expected_T_hi)?,
            expected_t_max: parse_sampled_mean_ratio(&r.expected_T_max)?,
            max_component_distance: parse_sampled_mean_ratio(&r.max_component_distance)?,
            draw_bits: r.draw_bits,
            certified_max: parse_sampled_mean_ratio(&r.certified_max)?,
        };
        let positive = [&row.mean_t, &row.expected_t_hi, &row.expected_t_max, &row.max_component_distance, &row.certified_max]
            .iter()
            .all(|v| v.is_positive());
        if !positive {
            return Err(table_refusal(format!("row k = {k} has a non-positive value")));
        }
        if row.certified_max.cmp_rat(&row.k_grid) != Ordering::Less {
            return Err(table_refusal(format!("row k = {k}: certified_max is not strictly below k_grid")));
        }
        if row.mean_t.cmp_rat(&row.expected_t_max) == Ordering::Greater {
            return Err(table_refusal(format!("row k = {k}: mean_T exceeds expected_T_max")));
        }
        if row.draw_bits == 0 {
            return Err(table_refusal(format!("row k = {k} declares zero draw bits")));
        }
        if rows.iter().any(|x| x.k == k) {
            return Err(table_refusal(format!("duplicate row k = {k}")));
        }
        rows.push(row);
    }
    if rows.is_empty() {
        return Err(table_refusal("mixed-fallback table has no rows"));
    }
    rows.sort_by_key(|r| r.k);
    Ok(rows)
}

/// Grid rule: the row with the largest `k_grid <= eps` (the finer row, never the coarser).
/// A site coarser than every row uses the coarsest row; `None` when finer than every row.
pub fn lookup_klmpp_mixed<'a>(rows: &'a [KlmppMixedRow], eps: &BigRat) -> Result<Option<&'a KlmppMixedRow>, Refusal> {
    if !eps.is_positive() {
        return Err(table_refusal("rotation precision must be positive"));
    }
    let mut best: Option<&KlmppMixedRow> = None;
    for r in rows {
        if r.k_grid.cmp_rat(eps) != Ordering::Greater
            && best.map_or(true, |b| r.k_grid.cmp_rat(&b.k_grid) == Ordering::Greater)
        {
            best = Some(r);
        }
    }
    Ok(best)
}

/// Draw bits for `eps` over `rows`: the selected row's `draw_bits`, raised to the largest
/// `draw_bits` of any coarser row so the width never shrinks as eps gets finer (a wider draw
/// still selects every dyadic weight exactly). `None` when eps is finer than every row.
pub fn lookup_draw_bits(rows: &[KlmppMixedRow], eps: &BigRat) -> Result<Option<u16>, Refusal> {
    Ok(lookup_klmpp_mixed(rows, eps)?.map(|sel| {
        rows.iter()
            .filter(|r| r.k_grid.cmp_rat(&sel.k_grid) != Ordering::Less)
            .map(|r| r.draw_bits)
            .max()
            .unwrap_or(sel.draw_bits)
    }))
}

/// The embedded, pinned table.
pub fn klmpp_mixed_rows() -> Result<&'static [KlmppMixedRow], Refusal> {
    static ROWS: std::sync::OnceLock<Result<Vec<KlmppMixedRow>, Refusal>> = std::sync::OnceLock::new();
    ROWS.get_or_init(|| parse_klmpp_mixed_table(KLMPP_MIXED_TABLE_JSON))
        .as_deref()
        .map_err(Clone::clone)
}

/// The embedded table's row for `eps` (grid rule of [`lookup_klmpp_mixed`]).
pub fn klmpp_mixed_row(eps: &BigRat) -> Result<Option<&'static KlmppMixedRow>, Refusal> {
    lookup_klmpp_mixed(klmpp_mixed_rows()?, eps)
}

/// Draw bits for a mixed site at `eps_dia` from the embedded table; `Ok(None)` when finer than
/// every row.
pub fn try_draw_bits_for(eps_dia: &BigRat) -> Result<Option<u16>, Refusal> {
    lookup_draw_bits(klmpp_mixed_rows()?, eps_dia)
}

/// Draw bits for a mixed site at `eps_dia`: derived from the table row that eps rounds down to,
/// monotone in eps, never capped. Returns the sentinel 0 (no draw) when there is no mixed row for
/// eps (finer than every row) and also when eps is not positive. 0 is never a valid sampler width:
/// callers that build a declaration should use [`try_draw_bits_for`] or [`SamplerDecl::for_eps`],
/// which tell the two cases apart and refuse a non-positive eps.
pub fn draw_bits_for(eps_dia: &BigRat) -> u16 {
    try_draw_bits_for(eps_dia).ok().flatten().unwrap_or(0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rotation_pricing::{sampled_mean_t, RotationMode, SAMPLED_MEAN_TABLE_JSON};

    fn pow10(k: u32) -> BigRat {
        BigRat::from_biguints(BigUint::one(), BigUint::from(10u32).pow(k)).unwrap()
    }

    fn rat(s: &str) -> BigRat {
        parse_sampled_mean_ratio(s).unwrap()
    }

    fn dyadic(p: u64, m: u64) -> BigRat {
        BigRat::from_biguints(BigUint::from(p), BigUint::one() << m).unwrap()
    }

    fn row_json(k_grid: &str, cert: &str, bits: u16) -> String {
        format!(
            r#"{{"k_grid":"{k_grid}","mean_T":"26/1","expected_T_hi":"27/1","expected_T_max":"33/1","max_component_distance":"1/1000000","draw_bits":{bits},"certified_max":"{cert}"}}"#
        )
    }

    fn table_json(rows: &[String]) -> String {
        format!(r#"{{"schema":"forshor.klmpp_mixed/v1","n_angles":2048,"rows":[{}]}}"#, rows.join(","))
    }

    #[test]
    fn draw_bits_scale_below_1e12() {
        let r = BigRat::from_u128(28, 100_000_000_000_000).unwrap();
        assert_eq!(draw_bits_for(&r), 176);
        assert_eq!(draw_bits_for(&pow10(12)), 168);
        assert_eq!(draw_bits_for(&pow10(15)), 188);
        // between rows the width comes from the finer row, never a cap
        assert_eq!(draw_bits_for(&BigRat::from_u128(5, 1_000_000_000_000).unwrap()), 168);
    }

    #[test]
    fn draw_bits_monotone_and_out_of_panel() {
        let mut last = 0u16;
        for k in 1..=15u32 {
            let b = draw_bits_for(&pow10(k));
            assert!(b >= last, "k = {k}: {b} < {last}");
            assert!(b > 0);
            last = b;
        }
        assert_eq!(draw_bits_for(&pow10(16)), 0);
        assert_eq!(try_draw_bits_for(&pow10(16)).unwrap(), None);
        assert_eq!(SamplerDecl::for_eps(&pow10(16)).unwrap(), None);
        assert!(SamplerDecl::for_eps(&BigRat::zero()).is_err());
        assert!(SamplerDecl::for_eps(&rat("-1/1000")).is_err());
        assert!(try_draw_bits_for(&BigRat::zero()).is_err());
    }

    #[test]
    fn draw_bits_derived_from_rows_not_capped() {
        // a later finer row raises the width with no code change
        let rows = parse_klmpp_mixed_table(&table_json(&[
            row_json("1/1000000000000", "1/1000000000001", 168),
            row_json("1/10000000000000000000000000000000000000000000000000000000000", "1/100000000000000000000000000000000000000000000000000000000000", 400),
        ]))
        .unwrap();
        assert_eq!(lookup_draw_bits(&rows, &pow10(12)).unwrap(), Some(168));
        assert_eq!(lookup_draw_bits(&rows, &pow10(40)).unwrap(), Some(400)); // rounds down to the finer row
        assert_eq!(lookup_draw_bits(&rows, &pow10(58)).unwrap(), Some(400));
        assert_eq!(lookup_draw_bits(&rows, &pow10(59)).unwrap(), None);
        // a finer row with fewer bits never lowers the width
        let rows = parse_klmpp_mixed_table(&table_json(&[
            row_json("1/1000", "1/1001", 120),
            row_json("1/10000", "1/10001", 110),
        ]))
        .unwrap();
        assert_eq!(lookup_draw_bits(&rows, &pow10(4)).unwrap(), Some(120));
    }

    #[test]
    fn mean_t_matches_sampled_mean_table() {
        let sm: serde_json::Value = serde_json::from_str(SAMPLED_MEAN_TABLE_JSON).unwrap();
        let mixed: serde_json::Value = serde_json::from_str(KLMPP_MIXED_TABLE_JSON).unwrap();
        for k in 4..=15u32 {
            let row = klmpp_mixed_row(&pow10(k)).unwrap().unwrap();
            assert_eq!(row.k, k);
            assert_eq!(row.mean_t, sampled_mean_t(RotationMode::Mixed, &pow10(k)).unwrap().mean_T);
            // byte for byte: the same string in both files
            let want = sm["rows"].as_array().unwrap().iter()
                .find(|r| r["mode"] == "mixed" && r["k"] == k).unwrap()["mean_T"].clone();
            let got = mixed["rows"].as_array().unwrap().iter()
                .find(|r| r["k_grid"] == format!("1/{}", BigUint::from(10u32).pow(k))).unwrap()["mean_T"].clone();
            assert_eq!(got, want, "k = {k}");
        }
        assert_eq!(klmpp_mixed_row(&pow10(12)).unwrap().unwrap().mean_t.to_decimal_string(10), "26.1179467074");
    }

    #[test]
    fn certified_strictly_below_tolerance() {
        let rows = klmpp_mixed_rows().unwrap();
        assert_eq!(rows.len(), 12);
        for r in rows {
            assert!(r.certified_max.cmp_rat(&r.k_grid).is_lt(), "k = {}", r.k);
        }
        let r12 = klmpp_mixed_row(&pow10(12)).unwrap().unwrap();
        assert_eq!(r12.k, 12);
        assert!(r12.certified_max.to_decimal_string(20).starts_with("0.0000000000009997124"));
        // a row at or above its tolerance is refused
        let bad = table_json(&[row_json("1/1000000000000", "1/1000000000000", 168)]);
        assert!(parse_klmpp_mixed_table(&bad).is_err());
    }

    #[test]
    fn evidence_columns_never_price() {
        let r12 = klmpp_mixed_row(&pow10(12)).unwrap().unwrap();
        assert_eq!(r12.expected_t_hi.to_decimal_string(4), "26.1889");
        assert_eq!(r12.expected_t_max.to_decimal_string(2), "33.30");
        assert!(r12.mean_t.cmp_rat(&r12.expected_t_hi).is_lt());
        assert!(r12.max_component_distance.cmp_rat(&r12.certified_max).is_gt());
    }

    #[test]
    fn weights_exact_dyadic() {
        let d = SamplerDecl::for_eps(&pow10(12)).unwrap().unwrap();
        assert_eq!(d, SamplerDecl { kind: SamplerKind::ExactDyadicUniform, draw_bits: 168 });
        assert!(d.admits_weight(&dyadic(1, 168)));
        assert!(d.admits_weight(&dyadic(3, 2)));
        assert!(d.admits_weight(&BigRat::one()));
        assert!(!d.admits_weight(&dyadic(1, 169)));
        assert!(!d.admits_weight(&rat("1/3")));
        assert!(!d.admits_weight(&BigRat::zero()));
        assert!(!d.admits_weight(&rat("5/4")));
        assert!(!d.admits_weight(&rat("-1/2")));
    }

    #[test]
    fn one_uniform_integer_selects_exactly() {
        let d = SamplerDecl::exact_dyadic(3).unwrap();
        let w = [dyadic(1, 2), dyadic(1, 3), dyadic(3, 3), dyadic(1, 2)];
        // counts of draws per component over all 8 integers equal w_i * 8
        let mut counts = [0u32; 4];
        for u in 0u32..8 {
            counts[d.select(&w, &BigUint::from(u)).unwrap()] += 1;
        }
        assert_eq!(counts, [2, 1, 3, 2]);
        assert!(d.select(&w, &BigUint::from(8u32)).is_err());
        assert!(d.select(&w[..3], &BigUint::zero()).is_err()); // sums to 3/4
        assert!(SamplerDecl::exact_dyadic(2).unwrap().select(&w, &BigUint::zero()).is_err()); // 1/8 needs 3 bits
    }

    #[test]
    fn table_parse_refusals() {
        let ok = row_json("1/1000", "1/1001", 100);
        assert!(parse_klmpp_mixed_table(&table_json(&[ok.clone()])).is_ok());
        assert!(parse_klmpp_mixed_table(&table_json(&[ok.clone(), ok.clone()])).is_err()); // duplicate k
        assert!(parse_klmpp_mixed_table(&table_json(&[row_json("2/1000", "1/1001", 100)])).is_err());
        assert!(parse_klmpp_mixed_table(&table_json(&[row_json("1/1024", "1/2048", 100)])).is_err());
        assert!(parse_klmpp_mixed_table(&table_json(&[row_json("1/1000", "1/1001", 0)])).is_err());
        assert!(parse_klmpp_mixed_table(&table_json(&[])).is_err());
        let extra = ok.replacen('{', r#"{"k":3,"#, 1);
        assert!(parse_klmpp_mixed_table(&table_json(&[extra])).is_err()); // unknown field
        let schema = table_json(&[ok]).replace("klmpp_mixed/v1", "klmpp_mixed/v0");
        assert!(parse_klmpp_mixed_table(&schema).is_err());
    }

    #[test]
    fn sampler_decl_serializes_snake_case() {
        let s = serde_json::to_string(&SamplerDecl::exact_dyadic(168).unwrap()).unwrap();
        assert_eq!(s, r#"{"kind":"exact_dyadic_uniform","draw_bits":168}"#);
        let back: SamplerDecl = serde_json::from_str(&s).unwrap();
        assert_eq!(back.draw_bits, 168);
    }

    #[test]
    fn zero_draw_bits_refused() {
        assert!(SamplerDecl::exact_dyadic(0).is_err());
        assert!(serde_json::from_str::<SamplerDecl>(r#"{"kind":"exact_dyadic_uniform","draw_bits":0}"#).is_err());
        assert!(serde_json::from_str::<SamplerDecl>(r#"{"kind":"exact_dyadic_uniform","draw_bits":8,"x":1}"#).is_err());
    }

    #[test]
    fn site_coarser_than_every_row_uses_coarsest_row() {
        let coarse = rat("1/100");
        let row = klmpp_mixed_row(&coarse).unwrap().unwrap();
        assert_eq!(row.k, 4);
        assert_eq!(draw_bits_for(&coarse), klmpp_mixed_row(&pow10(4)).unwrap().unwrap().draw_bits);
        assert_eq!(draw_bits_for(&coarse), 115);
        assert_eq!(draw_bits_for(&BigRat::one()), 115);
    }
}

// ---------------------------------------------------------------------------
// Seed policy
// ---------------------------------------------------------------------------

use serde_json::{json, Value};

/// Where a randomized site's draw comes from.
///
/// * `FreshPerSiteShot` (the default): every site draws its own uniform integer in every
///   shot. Independent draws average the site's channel, so a mixed site keeps its certified
///   mixed distance.
/// * `Fixed { commitment }`: the draws come from one committed seed (SHA-256 of the seed,
///   32 bytes). Every shot then applies the same unitary at each site, and two sites that read
///   the same draw are correlated, so the site is priced at its deterministic bound.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum SeedPolicy {
    #[default]
    FreshPerSiteShot,
    Fixed { commitment: [u8; 32] },
}

/// Refusal code of a malformed `seed_policy` selector.
pub const SEED_POLICY_SELECTOR: &str = "seed_policy_selector";

impl SeedPolicy {
    pub fn is_fresh(&self) -> bool {
        matches!(self, Self::FreshPerSiteShot)
    }

    /// Whether every shot applies the same rounding, so its loss is a deterministic bound.
    pub fn rounding_is_deterministic(&self) -> bool {
        matches!(self, Self::Fixed { .. })
    }

    /// Wire name: `"fresh_per_site_shot"` or `"fixed"`.
    pub fn name(&self) -> &'static str {
        match self {
            Self::FreshPerSiteShot => "fresh_per_site_shot",
            Self::Fixed { .. } => "fixed",
        }
    }

    /// Lowercase hex of the commitment of a fixed seed.
    pub fn commitment_hex(&self) -> Option<String> {
        match self {
            Self::FreshPerSiteShot => None,
            Self::Fixed { commitment } => {
                const HEX: &[u8; 16] = b"0123456789abcdef";
                let mut s = String::with_capacity(64);
                for b in commitment {
                    s.push(HEX[usize::from(b >> 4)] as char);
                    s.push(HEX[usize::from(b & 15)] as char);
                }
                Some(s)
            }
        }
    }

    /// Parse `{"kind": "fresh_per_site_shot"}` or
    /// `{"kind": "fixed", "commitment": "<64 lowercase hex>"}`; anything else is refused.
    pub fn from_json(v: &Value) -> Result<Self, &'static str> {
        let obj = v.as_object().ok_or(SEED_POLICY_SELECTOR)?;
        match obj.get("kind").and_then(Value::as_str) {
            Some("fresh_per_site_shot") if obj.len() == 1 => Ok(Self::FreshPerSiteShot),
            Some("fixed") if obj.len() == 2 => {
                let hex = obj
                    .get("commitment")
                    .and_then(Value::as_str)
                    .ok_or(SEED_POLICY_SELECTOR)?;
                Ok(Self::Fixed { commitment: parse_commitment(hex)? })
            }
            _ => Err(SEED_POLICY_SELECTOR),
        }
    }

    pub fn to_json(&self) -> Value {
        match self.commitment_hex() {
            None => json!({"kind": self.name()}),
            Some(c) => json!({"kind": self.name(), "commitment": c}),
        }
    }
}

fn parse_commitment(hex: &str) -> Result<[u8; 32], &'static str> {
    let bytes = hex.as_bytes();
    if bytes.len() != 64 {
        return Err(SEED_POLICY_SELECTOR);
    }
    let nibble = |c: u8| match c {
        b'0'..=b'9' => Ok(c - b'0'),
        b'a'..=b'f' => Ok(c - b'a' + 10),
        _ => Err(SEED_POLICY_SELECTOR),
    };
    let mut out = [0u8; 32];
    for (i, pair) in bytes.chunks_exact(2).enumerate() {
        out[i] = (nibble(pair[0])? << 4) | nibble(pair[1])?;
    }
    Ok(out)
}

impl Serialize for SeedPolicy {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.to_json().serialize(s)
    }
}

impl<'de> Deserialize<'de> for SeedPolicy {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let v = Value::deserialize(d)?;
        Self::from_json(&v).map_err(serde::de::Error::custom)
    }
}

#[cfg(test)]
mod seed_policy_tests {
    use super::*;

    #[test]
    fn default_is_fresh() {
        assert_eq!(SeedPolicy::default(), SeedPolicy::FreshPerSiteShot);
        assert!(SeedPolicy::default().is_fresh());
        assert!(!SeedPolicy::default().rounding_is_deterministic());
    }

    #[test]
    fn wire_round_trip_and_refusals() {
        let hex = "00ff".repeat(16);
        let fixed = SeedPolicy::from_json(&json!({"kind": "fixed", "commitment": hex})).unwrap();
        assert_eq!(fixed.commitment_hex().unwrap(), hex);
        assert!(fixed.rounding_is_deterministic());
        assert_eq!(SeedPolicy::from_json(&fixed.to_json()).unwrap(), fixed);
        let s = serde_json::to_string(&fixed).unwrap();
        assert_eq!(serde_json::from_str::<SeedPolicy>(&s).unwrap(), fixed);
        assert_eq!(
            SeedPolicy::from_json(&json!({"kind": "fresh_per_site_shot"})).unwrap(),
            SeedPolicy::FreshPerSiteShot
        );
        for bad in [
            json!("fixed"),
            json!({"kind": "fixed"}),
            json!({"kind": "fixed", "commitment": "00FF".repeat(16)}),
            json!({"kind": "fixed", "commitment": "00ff".repeat(15)}),
            json!({"kind": "fixed", "commitment": hex, "extra": 1}),
            json!({"kind": "fresh_per_site_shot", "commitment": hex}),
            json!({"kind": "lottery"}),
            json!({}),
        ] {
            assert_eq!(SeedPolicy::from_json(&bad), Err(SEED_POLICY_SELECTOR), "{bad}");
        }
    }
}
