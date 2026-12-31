//! Layer-2 provider: windowed modular exponentiation behind the modular-exponentiation
//! slot.
//!
//! A windowed run reads the exponent in windows. Each window looks a table up over its
//! `c` address bits, runs the three phase-product sites U1, U2 and U5 with four internal
//! phase-gradient transforms and the comparator/subtractor steps U3 and U4 between them,
//! and erases the table again. The run brackets `m` such windows between the catalyst
//! preparation and its inverse, with the readout in between.
//!
//! This crate DECODES such a design into a [`DesignTree`] and hands back one node price
//! per leaf. It never composes those prices: the one design pricer folds the tree, and
//! the run's peak is that fold's lifetime maximum. Every leaf it does not build itself is
//! priced by an injected collaborator (`&dyn`): the table erase, a merged or ANF lookup,
//! and each of the three sites. There is no edge to any sibling provider.
//!
//! What this crate prices itself, and why:
//!   - the select-swap table lookup, from the Layer-1 Verus kernel `forshor-kernel-windowed`
//!     (`lookup_t`), which is the transcription of the library's closed form. No provider in
//!     the tree prices a select-swap QROAM, and a second transcription would be a second
//!     pricer of one concept;
//!   - the internal phase-gradient transforms, the comparator U3 and the signed step U4,
//!     and the readout and catalyst words, all as the counts the published windowed
//!     construction builds.
//!
//! Hard invariants: `#![forbid(unsafe_code)]`, zero `f32`/`f64`, `checked_*` arithmetic
//! only (an overflow refuses, never wraps), no sibling-provider dependency, and every
//! qubit number is `live` (resident on entry and exit) plus that leaf's own workspace, so
//! the fold's maximum is the run's peak.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use forshor_components::{
    ModExpSlotProvider, ModExpSlotRequest, NodeCostProvider, NodePrice, NodeShape,
    QromLookupProvider, QromLookupRequest, QromLookupVariant, Registry,
    TableFamily, TableShape, TypedSubroutineProvider, UnlookupPhaseFixupProvider,
    UnlookupRequest, UnlookupVariant, WindowSiteDims, WindowSiteRequest, WindowSiteRole,
};
use forshor_schema::adder_choice::{AdderChoice, PricedAdder};
use forshor_schema::budget::ErrorUnit;
use forshor_schema::cost::Cost;
use forshor_schema::design_tree::{Connector, DesignTree, Node, Tree, DESIGN_TREE_SCHEMA};
use forshor_schema::geometry::{OrderFindingGeometry, PRIMARY_N};
use forshor_schema::rational::Rational;
use forshor_schema::rotation_pricing::{
    frozen_words_price, sampled_mean_t, BigRat, FrozenWordsPrice, RotationMode,
};
use forshor_schema::windowed::{
    AnfFamily, LookupChoice, Readout, SiteBoard, SiteRef, Sites, Synthesis, WindowedRequest,
    WINDOW_COUNT_UNCERTIFIED, WINDOW_SUM_MISMATCH, WINDOW_WIDTH_OUT_OF_RANGE,
};
use forshor_schema::{AssuranceGrade, ExactRat, ReadoutTopology, Refusal, RefusalClass, SubroutineCert};
use forshor_kernel_windowed::{
    lookup_t as kernel_lookup_t, runs_verdict, MAX_WINDOW_WIDTH, MIN_WINDOW_WIDTH,
    RUNS_COUNT_UNCERTIFIED, RUNS_OK, RUNS_SUM_MISMATCH, RUNS_WIDTH_OUT_OF_RANGE,
};
use num_bigint::BigUint;
use serde_json::{json, Value};

pub const WINDOWED_PROVIDER_ID: &str = "forshor/provider-windowed-modexp@1.1.1";
pub const WINDOWED_IMPL_REV: &str = "windowed_modexp_v1";
/// The modular-exponentiation slot this provider fills.
pub const WINDOWED_SLOT_ID: &str = "windowed";

/// Option ids. None of them ranks until its lowering lemma is recorded on its
/// rules-table row, so this crate reports `rankable: false` everywhere.
pub const CATALOG_OPTION_ID: &str = "full.modexp.windowed.catalog";
pub const USER_SITE_OPTION_ID: &str = "full.modexp.windowed.user_site";
pub const ANY_N_OPTION_ID: &str = "full.modexp.windowed.any_n";

/// The windowed layout's work register is `n + WORK_EXTRA` wires wide. It is NOT the
/// board geometry's work register: the windowed run carries its own padding, and the
/// certified window count depends on it.
pub const WORK_EXTRA: u64 = 58;
/// Precision of the internal phase-gradient transforms, as the certified layout fixes it.
pub const PRECISION_BITS: u64 = 31;
/// Guard bits of the signed U4 step.
pub const U4_GUARD_BITS: u64 = 14;
/// Windows the recovery certificate covers at the primary width.
pub const MAX_WINDOWS_AT_PRIMARY: u32 = 158;
/// The widest modulus today's precisions are certified for (`k = 0`). Above it (`n ∈ [2087, 16384]`),
/// the design is priced at the Package-2 extra-precision schedule `k = k_min(n)` (`1..=7`) with
/// `basis: "certificate_pending"`, `rankable: false`, and `class: "wait"` (`windowed_precision_schedule_pending`).
pub const RECOVERY_MAX_N: u32 = 2086;
/// Largest extra-precision step in the Package-2 schedule (`k_min(n) <= 7` for `n <= 16384`).
pub const KMAX: u32 = 7;

/// Package-2 minimal extra-precision schedule `kMin(n)` for `n ∈ [128, 16384]`:
/// - `k = 0`: `n ∈ [128, 2086]`
/// - `k = 1`: `n ∈ [2087, 2902]`
/// - `k = 2`: `n ∈ [2903, 3982]`
/// - `k = 3`: `n ∈ [3983, 5427]`
/// - `k = 4`: `n ∈ [5428, 7317]`
/// - `k = 5`: `n ∈ [7318, 9801]`
/// - `k = 6`: `n ∈ [9802, 13018]`
/// - `k = 7`: `n ∈ [13019, 16384]`
pub const fn k_min(n: u32) -> u32 {
    if n <= 2086 {
        0
    } else if n <= 2902 {
        1
    } else if n <= 3982 {
        2
    } else if n <= 5427 {
        3
    } else if n <= 7317 {
        4
    } else if n <= 9801 {
        5
    } else if n <= 13018 {
        6
    } else {
        7
    }
}

/// The per-window precision knobs at extra precision `k = k_min(n)`:
/// comparator grid `2^-(21+k)`, work pad `58 + 3k`, QFT precision `31 + k`,
/// readout cutoff `26 + k`, site row precision `32 + k`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrecisionKnobs {
    pub k: u32,
    pub eps_exp: u64,
    pub work_pad: u64,
    pub qft_precision: u64,
    pub readout_cutoff: u64,
    pub site_row_precision: u64,
}

pub const fn knobs_for_k(k: u32) -> PrecisionKnobs {
    let k64 = k as u64;
    PrecisionKnobs {
        k,
        eps_exp: 21 + k64,
        work_pad: WORK_EXTRA + 3 * k64,
        qft_precision: PRECISION_BITS + k64,
        readout_cutoff: READOUT_CUTOFF + k64,
        site_row_precision: 32 + k64,
    }
}

pub const fn knobs_for_n(n: u32) -> PrecisionKnobs {
    knobs_for_k(k_min(n))
}
/// The signed U4 step's AND count at the primary width, from the published construction.
pub const U4_ANDS_AT_PRIMARY: u128 = 1_437_149;
/// The signed U4 step's T at the primary width: four per AND.
pub const U4_T_AT_PRIMARY: u128 = 5_748_596;
/// Readout word index the semiclassical chain stops at.
pub const READOUT_CUTOFF: u64 = 26;
/// Catalyst width the preparation (and its inverse) covers.
pub const CATALYST_WIDTH: u64 = 33;


// --- refusal codes -----------------------------------------------------------------

/// The windowed design asks for an adder whose U3 circuit this binary does not build.
pub const WINDOWED_ADDER_UNAVAILABLE: &str = "windowed_adder_unavailable";
/// A count did not fit, and is refused rather than wrapped.
pub const WINDOWED_COST_OVERFLOW: &str = "windowed_cost_overflow";
/// The modular-exponentiation slot was asked without a windowed design.
pub const WINDOWED_DESIGN_REQUIRED: &str = "windowed_design_required";
/// The lookup family depends on the modulus.
pub const WINDOWED_LOOKUP_N_DEPENDENT: &str = "anf_n_dependent";
/// The modulus is wider than today's precisions are certified for.
pub const WINDOWED_PRECISION_SCHEDULE_PENDING: &str = "windowed_precision_schedule_pending";
/// A participant policy installed as a window site waits for the seam that prices it.
pub const WINDOWED_POLICY_SITE_PENDING: &str = "windowed_policy_site_pending";
/// A sampled readout protocol was asked for without the precision its rotations are held to.
pub const WINDOWED_READOUT_EPS_REQUIRED: &str = "windowed_readout_eps_required";

/// Refusals that wait for a later release rather than reject the design: the reply carries
/// class `wait`.
pub const WINDOWED_WAIT_CODES: &[&str] =
    &[WINDOWED_PRECISION_SCHEDULE_PENDING, WINDOWED_POLICY_SITE_PENDING];

/// Whether a refusal waits for a later release.
pub fn is_wait(code: &str) -> bool {
    WINDOWED_WAIT_CODES.contains(&code)
}

// --- node ids ----------------------------------------------------------------------

pub const NODE_PREP: &str = "windowed.prep";
pub const NODE_READOUT: &str = "windowed.readout";
pub const NODE_U3: &str = "windowed.u3";
pub const NODE_U4: &str = "windowed.u4";
pub const NODE_QFT_WORK: &str = "windowed.qft.work";
pub const NODE_QFT_DATA: &str = "windowed.qft.data";
pub const NODE_SITE_U1: &str = "windowed.site.u1";
pub const NODE_SITE_U2: &str = "windowed.site.u2";
pub const NODE_SITE_U5: &str = "windowed.site.u5";

/// Lookup node ids, indexed by `width - MIN_WINDOW_WIDTH`.
pub const NODE_LOOKUP: [&str; 19] = [
    "windowed.lookup.c9",
    "windowed.lookup.c10",
    "windowed.lookup.c11",
    "windowed.lookup.c12",
    "windowed.lookup.c13",
    "windowed.lookup.c14",
    "windowed.lookup.c15",
    "windowed.lookup.c16",
    "windowed.lookup.c17",
    "windowed.lookup.c18",
    "windowed.lookup.c19",
    "windowed.lookup.c20",
    "windowed.lookup.c21",
    "windowed.lookup.c22",
    "windowed.lookup.c23",
    "windowed.lookup.c24",
    "windowed.lookup.c25",
    "windowed.lookup.c26",
    "windowed.lookup.c27",
];

/// Erase node ids, indexed by `width - MIN_WINDOW_WIDTH`.
pub const NODE_ERASE: [&str; 19] = [
    "windowed.erase.c9",
    "windowed.erase.c10",
    "windowed.erase.c11",
    "windowed.erase.c12",
    "windowed.erase.c13",
    "windowed.erase.c14",
    "windowed.erase.c15",
    "windowed.erase.c16",
    "windowed.erase.c17",
    "windowed.erase.c18",
    "windowed.erase.c19",
    "windowed.erase.c20",
    "windowed.erase.c21",
    "windowed.erase.c22",
    "windowed.erase.c23",
    "windowed.erase.c24",
    "windowed.erase.c25",
    "windowed.erase.c26",
    "windowed.erase.c27",
];

fn width_index(c: u8) -> Result<usize, Refusal> {
    if !(MIN_WINDOW_WIDTH..=MAX_WINDOW_WIDTH).contains(&c) {
        return Err(Refusal::new(
            WINDOW_WIDTH_OUT_OF_RANGE,
            RefusalClass::Rejection,
            forshor_schema::windowed::window_width_out_of_range_message(),
        ));
    }
    Ok(usize::from(c - MIN_WINDOW_WIDTH))
}

fn overflow(what: &str) -> Refusal {
    Refusal::new(
        WINDOWED_COST_OVERFLOW,
        RefusalClass::Limit,
        format!("the windowed design's {what} does not fit in this binary's integers"),
    )
}

fn rule(code: &str, reason: String) -> Refusal {
    Refusal::new(code, RefusalClass::Rejection, reason)
}

// --- closed forms this crate builds -------------------------------------------------

/// Truncated subtraction over the naturals, which is what the published closed forms
/// subtract with: below zero they read zero, and no count here is ever negative.
fn tsub(a: u64, b: u64) -> u64 {
    match a.checked_sub(b) {
        Some(d) => d,
        None => 0,
    }
}

/// AND count of the parity-gradient transform on `w` wires at precision `p`:
/// `Σ_{f=4}^{p-1} (f - 2) + (w - p + 2)(p - 2) + 2(p - 2)`.
pub fn qft_ands(w: u64, p: u64) -> Result<u64, Refusal> {
    let mut head: u64 = 0;
    let mut f: u64 = 4;
    while f < p {
        head = head.checked_add(f - 2).ok_or_else(|| overflow("transform count"))?;
        f += 1;
    }
    let tail = tsub(w.checked_add(2).ok_or_else(|| overflow("transform width"))?, p);
    let p2 = tsub(p, 2);
    let body = tail.checked_mul(p2).ok_or_else(|| overflow("transform count"))?;
    let edge = 2u64.checked_mul(p2).ok_or_else(|| overflow("transform count"))?;
    head.checked_add(body)
        .and_then(|v| v.checked_add(edge))
        .ok_or_else(|| overflow("transform count"))
}

/// T of one internal transform: `4 * ands + 1`.
pub fn qft_t(w: u64, p: u64) -> Result<u128, Refusal> {
    let ands = u128::from(qft_ands(w, p)?);
    ands.checked_mul(4)
        .and_then(|v| v.checked_add(1))
        .ok_or_else(|| overflow("transform T"))
}

/// Comparison width of the signed U4 step.
fn u4_compare_width(n: u64) -> Result<u64, Refusal> {
    n.checked_add(U4_GUARD_BITS)
        .and_then(|v| v.checked_add(2))
        .ok_or_else(|| overflow("comparison width"))
}

/// How the signed U4 step is priced at this width.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum U4Basis {
    /// The published count of the construction at the certified layout.
    PinnedExact,
    /// An upper bound over every modulus of this width: no row plan of an `n`-bit
    /// modulus costs more. It is a bound, so the design built on it does not rank.
    WorstCaseBound,
}

/// AND pairs and T of the signed U4 step, and the basis those numbers stand on.
///
/// The step's row plan follows the modulus's signed digits, and an order-finding board
/// never sees the modulus. At the certified layout the published construction's own
/// count is used. At any other width the worst case over all moduli of that width is
/// charged: signed digits are never adjacent, so at most every other position opens a
/// row, and no row is wider than the comparison width.
pub fn u4_price(n: u64) -> Result<(u128, u128, U4Basis), Refusal> {
    if n == u64::from(PRIMARY_N) {
        return Ok((U4_ANDS_AT_PRIMARY, U4_T_AT_PRIMARY, U4Basis::PinnedExact));
    }
    let wc = u4_compare_width(n)?;
    let mut rows: u128 = 0;
    let mut i: u64 = 0;
    while i <= n.checked_add(1).ok_or_else(|| overflow("row plan"))? {
        let w = i
            .checked_add(U4_GUARD_BITS)
            .and_then(|v| v.checked_add(2))
            .ok_or_else(|| overflow("row plan"))?
            .min(wc);
        rows = rows
            .checked_add(u128::from(tsub(w, 1)))
            .ok_or_else(|| overflow("row plan"))?;
        i += 2;
    }
    // two ANDs per row wire, and one per wire of the final comparison
    let compare_ands = u128::from(wc)
        .checked_mul(2)
        .and_then(|v| v.checked_sub(1))
        .ok_or_else(|| overflow("signed step count"))?;
    let ands = rows
        .checked_mul(2)
        .and_then(|v| v.checked_add(compare_ands))
        .ok_or_else(|| overflow("signed step count"))?;
    let t = ands.checked_mul(4).ok_or_else(|| overflow("signed step T"))?;
    Ok((ands, t, U4Basis::WorstCaseBound))
}

/// Workspace the signed U4 step holds: `5 * compare - n - 2`.
fn u4_workspace(n: u64) -> Result<u64, Refusal> {
    let wc = u4_compare_width(n)?;
    wc.checked_mul(5)
        .and_then(|v| v.checked_sub(n))
        .and_then(|v| v.checked_sub(2))
        .ok_or_else(|| overflow("signed step workspace"))
}

/// AND count of the comparator/subtractor U3 at data width `n`, as the published
/// construction builds it: `2n + 1`.
fn u3_ands(n: u64) -> Result<u64, Refusal> {
    n.checked_mul(2)
        .and_then(|v| v.checked_add(1))
        .ok_or_else(|| overflow("comparator count"))
}


/// The catalyst preparation (and, equally, its inverse): one frozen word per exponent
/// `k = 2..=33`, priced by the one frozen-word pricer.
pub fn catalyst_prep() -> Result<FrozenWordsPrice, Refusal> {
    let uses: Vec<(u64, u128)> = (2..=CATALYST_WIDTH).map(|k| (k, 1)).collect();
    frozen_words_price(&uses)
}

/// How often one semiclassical readout chain of `chain` wires spends the rotation by
/// `2*pi/2^k`, for `k = 2..=cutoff`: `chain + 1 - k` times.
fn readout_uses_at(chain: u64, cutoff: u64) -> Result<Vec<(u64, u128)>, Refusal> {
    let top = chain.checked_add(1).ok_or_else(|| overflow("readout chain"))?;
    Ok((2..=cutoff).map(|k| (k, u128::from(tsub(top, k)))).collect())
}

/// Rotations of one semiclassical readout chain of `chain` wires at `cutoff`:
/// `Σ_{k=2}^{cutoff} (chain + 1 - k)`.
pub fn readout_rotations_at(chain: u64, cutoff: u64) -> Result<u128, Refusal> {
    let mut acc: u128 = 0;
    for (_, count) in readout_uses_at(chain, cutoff)? {
        acc = acc.checked_add(count).ok_or_else(|| overflow("readout rotations"))?;
    }
    Ok(acc)
}

/// Rotations of one semiclassical readout chain of `chain` wires:
/// `Σ_{k=2}^{cutoff} (chain + 1 - k)`.
pub fn readout_rotations(chain: u64) -> Result<u128, Refusal> {
    readout_rotations_at(chain, READOUT_CUTOFF)
}

/// One semiclassical readout chain spent as frozen words at `cutoff`, priced by the one frozen-word
/// pricer: T and synthesis error both come from the pool.
pub fn readout_words_at(chain: u64, cutoff: u64) -> Result<FrozenWordsPrice, Refusal> {
    frozen_words_price(&readout_uses_at(chain, cutoff)?)
}

/// One semiclassical readout chain spent as frozen words, priced by the one frozen-word
/// pricer: T and synthesis error both come from the pool.
pub fn readout_words(chain: u64) -> Result<FrozenWordsPrice, Refusal> {
    readout_words_at(chain, READOUT_CUTOFF)
}

// --- the decoded design --------------------------------------------------------------

/// The collaborators the caller injects. Every one is a trait object, so this crate
/// never names another provider.
pub struct WindowedCollaborators<'a> {
    /// Prices a merged or ANF window lookup. A select-swap lookup is priced from the
    /// Layer-1 kernel instead, and this collaborator is not consulted.
    pub lookup: &'a dyn QromLookupProvider,
    /// Prices the table erase.
    pub erase: &'a dyn UnlookupPhaseFixupProvider,
    /// Prices one window site, pinned or policy.
    pub site: &'a dyn TypedSubroutineProvider<Request = WindowSiteRequest>,
}

/// A decoded windowed design: the tree to fold, the node prices to fold it over, and
/// the receipt block the caller completes with the fold's totals.
pub struct WindowedDesign {
    pub tree: DesignTree,
    pub registry: Registry,
    pub receipt: Value,
    pub option_id: &'static str,
    /// Always false here: a windowed option ranks when its lowering lemma is recorded
    /// on its rules-table row, never because this crate priced it.
    pub rankable: bool,
    /// The run's window count.
    pub windows: u128,
}

/// One leaf's price, fixed at decode time. The design pricer asks for it once per
/// context and folds it; this provider never folds anything.
struct PricedNode {
    id: &'static str,
    price: NodePrice,
}

impl NodeCostProvider for PricedNode {
    fn id(&self) -> &'static str {
        self.id
    }

    fn shape(&self, _node: &Node) -> Result<NodeShape, Refusal> {
        Ok(NodeShape::default())
    }

    fn price(&self, _node: &Node, _ctx: &forshor_components::Ctx) -> Result<NodePrice, Refusal> {
        Ok(self.price.clone())
    }
}

fn leaf(id: &str) -> Tree {
    Tree::Node(Node {
        provider: id.to_string(),
        params: BTreeMap::new(),
        coherent: false,
        adjointable: false,
    })
}

fn price_of(
    t: u128,
    toffoli: u128,
    live: u64,
    workspace: u64,
    errors: Vec<(String, ErrorUnit, BigUint)>,
) -> Result<NodePrice, Refusal> {
    Ok(NodePrice {
        t: Rational::from_int(t),
        toffoli,
        peak: live.checked_add(workspace).ok_or_else(|| overflow("peak width"))?,
        live,
        errors,
        leaf: None,
    })
}

/// Total T a `SubroutineCert` bills: `4 * and_pairs + 4 * toffoli + t_single`, plus its
/// priced rotations. One mapping, used for every injected collaborator.
pub fn cert_t(cert: &SubroutineCert) -> Result<Rational, Refusal> {
    let c = &cert.ty.cost;
    let t = c
        .and_pairs
        .checked_add(c.toffoli_ccx)
        .and_then(|v| v.checked_mul(4))
        .and_then(|v| v.checked_add(c.t_single))
        .ok_or_else(|| overflow("collaborator T"))?;
    let mut acc = Rational::from_int(t);
    if c.rotations > 0 {
        let num = BigUint::parse_bytes(c.t_rot_num.as_bytes(), 10)
            .ok_or_else(|| overflow("collaborator rotation price"))?;
        let den = BigUint::parse_bytes(c.t_rot_den.as_bytes(), 10)
            .ok_or_else(|| overflow("collaborator rotation price"))?;
        let per = Rational::new(num, den).map_err(|_| overflow("collaborator rotation price"))?;
        acc = acc.add(&per.checked_mul_int(c.rotations));
    }
    Ok(acc)
}

/// Qubits a collaborator's leaf holds beyond the run's resident registers.
fn cert_workspace(cert: &SubroutineCert) -> u64 {
    cert.ty.ancilla.clean_peak
}

/// The topology a window's lookup and erase run under, as their collaborators read it: the
/// collaborator derives from it whether it runs under coherent control. A window reads the
/// exponent window as the table's ADDRESS, never as a control, under either readout (a
/// coherent readout only keeps the exponent register live until the final transform). So
/// the window's collaborators are told the uncontrolled form under both readouts; the run's
/// own readout is priced on the readout node and stated in the receipt.
fn window_topology() -> ReadoutTopology {
    ReadoutTopology::SemiclassicalSequential { control_wires: 1 }
}

fn rotation_mode(synthesis: Synthesis) -> RotationMode {
    match synthesis {
        Synthesis::RossSelinger => RotationMode::FrozenWords,
        Synthesis::Fallback => RotationMode::Fallback,
        Synthesis::MixedFallback => RotationMode::Mixed,
    }
}

/// A count the kernel publishes as four T per AND, divided back exactly; `None` if it is
/// not a multiple of four, which would mean the law was misread.
fn exact_quarter(t: u128) -> Option<u128> {
    if t % 4 == 0 {
        Some(t / 4)
    } else {
        None
    }
}

/// The ledger item of a run of frozen words: their exact summed synthesis error.
fn word_error_items(name: &str, error: &BigRat) -> Result<Vec<(String, ErrorUnit, BigUint)>, Refusal> {
    let r = big_to_rational(error)?;
    if r.num() == &BigUint::from(0u32) {
        return Ok(vec![]);
    }
    Ok(vec![(name.to_string(), ErrorUnit::OperatorNorm, units60(&r))])
}

/// `BigRat` -> the exact non-negative rational the cost types use.
fn big_to_rational(r: &BigRat) -> Result<Rational, Refusal> {
    if r.num.sign() == num_bigint::Sign::Minus {
        return Err(overflow("negative rotation price"));
    }
    Rational::new(r.num.magnitude().clone(), r.den.clone())
        .map_err(|_| overflow("rotation price"))
}

fn exact_rat(r: &Rational) -> ExactRat {
    ExactRat { num: r.num().to_string(), den: r.den().to_string() }
}

/// The error bound of a rational, in `10^-60` units, rounded up.
fn units60(r: &Rational) -> BigUint {
    let scaled = r.num() * BigUint::from(10u32).pow(60);
    (scaled + r.den() - BigUint::from(1u32)) / r.den()
}

pub struct WindowedModExp;

impl WindowedModExp {
    pub const fn new() -> Self {
        Self
    }

    /// Windows the recovery certificate covers at this geometry. At the certified layout
    /// it is the certificate's own bound. At any other width nothing is certified, so the
    /// only bound left is the arithmetic one (no window is narrower than the smallest
    /// certified width) and the design does not rank.
    pub fn max_windows(geo: &OrderFindingGeometry) -> u32 {
        if geo.n == PRIMARY_N && geo.work_extra == WORK_EXTRA && geo.exponent_bits == 2 * u64::from(geo.n)
        {
            return MAX_WINDOWS_AT_PRIMARY;
        }
        u32::try_from(geo.exponent_bits / u64::from(MIN_WINDOW_WIDTH)).unwrap_or(u32::MAX)
    }

    /// The windowed layout's geometry: the board geometry at this width, with the
    /// windowed run's own work-register padding (`58 + 3 * k_min(n)`). One geometry pricer,
    /// no parallel width arithmetic.
    pub fn geometry(n: u32) -> Result<OrderFindingGeometry, Refusal> {
        let knobs = knobs_for_n(n);
        OrderFindingGeometry::for_n_with(n, knobs.work_pad, 2 * u64::from(n)).map_err(|e| {
            Refusal::new(e.code(), RefusalClass::Rejection, e.to_string())
        })
    }

    /// Registers the run holds resident from its first window to its last: the data and
    /// carry wires, the work register and its sign wire, the catalyst, the window pool,
    /// and the table bank the lookup reads.
    fn resident_q(
        geo: &OrderFindingGeometry,
        swap_bits: u8,
        readout: Readout,
        synthesis: Synthesis,
    ) -> Result<u64, Refusal> {
        let n = u64::from(geo.n);
        let bank = 2u64
            .checked_pow(u32::from(swap_bits))
            .and_then(|b| b.checked_mul(2))
            .and_then(|b| b.checked_mul(n))
            .ok_or_else(|| overflow("table bank"))?;
        let mut live = geo
            .data_carry_w
            .checked_add(geo.work_w)
            .and_then(|v| v.checked_add(1))
            .and_then(|v| v.checked_add(CATALYST_WIDTH))
            .and_then(|v| v.checked_add(u64::from(MAX_WINDOW_WIDTH)))
            .and_then(|v| v.checked_add(bank))
            .ok_or_else(|| overflow("resident width"))?;
        if readout == Readout::Coherent {
            // a coherent readout keeps the whole exponent register live, beside the
            // window pool the semiclassical chain recycles
            let extra = tsub(geo.exponent_bits, u64::from(MAX_WINDOW_WIDTH));
            live = live.checked_add(extra).ok_or_else(|| overflow("resident width"))?;
        }
        if matches!(synthesis, Synthesis::Fallback | Synthesis::MixedFallback) {
            // the fallback protocols hold one flag wire for the repeat-until-success branch
            live = live.checked_add(1).ok_or_else(|| overflow("resident width"))?;
        }
        Ok(live)
    }

    /// Decode a windowed design into the tree the one design pricer folds.
    ///
    /// The error budget is not read here: every error item is an ordinary charge of the
    /// leaf that incurs it, at the precision that leaf declares, and the design pricer
    /// sets the ledger against the budget.
    pub fn decode(
        &self,
        req: &WindowedRequest,
        adder: AdderChoice,
        collab: &WindowedCollaborators<'_>,
    ) -> Result<WindowedDesign, Refusal> {
        let geo = Self::geometry(req.n)?;
        let knobs = knobs_for_n(req.n);
        let n = u64::from(geo.n);
        let pairs = req.run_pairs();
        let max_windows = Self::max_windows(&geo);
        let exponent_bits = u32::try_from(geo.exponent_bits).map_err(|_| overflow("exponent width"))?;
        match runs_verdict(&pairs, exponent_bits, max_windows) {
            RUNS_OK => {}
            RUNS_WIDTH_OUT_OF_RANGE => {
                return Err(rule(
                    WINDOW_WIDTH_OUT_OF_RANGE,
                    forshor_schema::windowed::window_width_out_of_range_message(),
                ))
            }
            RUNS_SUM_MISMATCH => {
                let mut sum: u64 = 0;
                for (c, w) in &pairs {
                    let bits = u64::from(*c)
                        .checked_mul(u64::from(*w))
                        .ok_or_else(|| overflow("schedule width"))?;
                    sum = sum.checked_add(bits).ok_or_else(|| overflow("schedule width"))?;
                }
                return Err(rule(
                    WINDOW_SUM_MISMATCH,
                    forshor_schema::windowed::window_sum_mismatch_message(sum, geo.exponent_bits),
                ));
            }
            RUNS_COUNT_UNCERTIFIED => {
                return Err(rule(
                    WINDOW_COUNT_UNCERTIFIED,
                    forshor_schema::windowed::window_count_uncertified_message(max_windows),
                ))
            }
            _ => return Err(overflow("schedule verdict")),
        }
        let mut windows: u128 = 0;
        for (c, _) in &pairs {
            windows = windows.checked_add(u128::from(*c)).ok_or_else(|| overflow("window count"))?;
        }
        let windows_certified = max_windows == MAX_WINDOWS_AT_PRIMARY && geo.n == PRIMARY_N;

        let swap_bits = match &req.lookup {
            LookupChoice::SelectSwap { swap_bits } => *swap_bits,
            _ => 0,
        };
        let live = Self::resident_q(&geo, swap_bits, req.readout, req.synthesis)?;
        let topology = window_topology();

        let mut nodes: Vec<PricedNode> = Vec::new();
        fn push(nodes: &mut Vec<PricedNode>, id: &'static str, price: NodePrice) {
            nodes.push(PricedNode { id, price });
        }

        // --- the fixed leaves of every window ---
        let qft_work = qft_t(geo.work_w, knobs.qft_precision)?;
        let qft_data = qft_t(geo.data_carry_w, knobs.qft_precision)?;
        let transform_ws = tsub(knobs.qft_precision, 2);
        push(
            &mut nodes,
            NODE_QFT_WORK,
            price_of(qft_work, u128::from(qft_ands(geo.work_w, knobs.qft_precision)?), live, transform_ws, vec![])?,
        );
        push(
            &mut nodes,
            NODE_QFT_DATA,
            price_of(qft_data, u128::from(qft_ands(geo.data_carry_w, knobs.qft_precision)?), live, transform_ws, vec![])?,
        );

        let priced = adder.priced_adder()?;
        if priced != PricedAdder::Cuccaro {
            return Err(rule(
                WINDOWED_ADDER_UNAVAILABLE,
                format!(
                    "the windowed comparator step has a counted circuit for the cuccaro adder only, and this design selects {}. Fix: select the cuccaro adder",
                    priced.id()
                ),
            ));
        }
        let u3_ands = u3_ands(n)?;
        let u3_t = u128::from(u3_ands).checked_mul(4).ok_or_else(|| overflow("comparator T"))?;
        let u3_ws = n.checked_mul(2).and_then(|v| v.checked_add(1)).ok_or_else(|| overflow("comparator workspace"))?;
        push(&mut nodes, NODE_U3, price_of(u3_t, u128::from(u3_ands), live, u3_ws, vec![])?);

        let (u4_ands, u4_total, u4_basis) = u4_price(n)?;
        push(&mut nodes, NODE_U4, price_of(u4_total, u4_ands, live, u4_workspace(n)?, vec![])?);

        // --- the three sites ---
        let site_eps = req.site_eps.clone();
        let mut site_receipts = serde_json::Map::new();
        let mut any_policy = false;
        for (idx, (role, node_id, site_ref)) in [
            (WindowSiteRole::U1, NODE_SITE_U1, &req.sites.u1),
            (WindowSiteRole::U2, NODE_SITE_U2, &req.sites.u2),
            (WindowSiteRole::U5, NODE_SITE_U5, &req.sites.u5),
        ]
        .into_iter()
        .enumerate()
        {
            let dims = Self::site_dims(&geo, role)?;
            let eps = site_eps
                .as_ref()
                .map(|e| e[idx].clone())
                .unwrap_or_else(ExactRat::zero);
            if matches!(site_ref, SiteRef::Policy { .. }) {
                any_policy = true;
            }
            let request = WindowSiteRequest {
                role,
                dims,
                eps: eps.clone(),
                shifted_add: req.shifted_add,
                source: site_ref.clone(),
            };
            let cert = collab.site.evaluate_typed(&request)?;
            let t = cert_t(&cert)?;
            let ws = cert_workspace(&cert);
            let eps_rat = Rational::parse(&format!("{}/{}", eps.num, eps.den))
                .map_err(|_| rule("windowed_site_eps_malformed", format!("site {} eps", role.as_str())))?;
            let mut errors = Vec::new();
            if eps_rat.num() != &BigUint::from(0u32) {
                errors.push((
                    format!("windowed.site.{}", role.as_str()),
                    ErrorUnit::OperatorNorm,
                    units60(&eps_rat),
                ));
            }
            nodes.push(PricedNode {
                id: node_id,
                price: NodePrice {
                    t: t.clone(),
                    toffoli: 0,
                    peak: live.checked_add(ws).ok_or_else(|| overflow("peak width"))?,
                    live,
                    errors,
                    leaf: None,
                },
            });
            let mut entry = json!({
                "source": match site_ref { SiteRef::Pinned { .. } => "pinned", SiteRef::Policy { .. } => "policy" },
                "provider": cert.provider_id,
                "t_exact": t.to_string(),
                "peak": ws,
                "eps": {"num": eps.num, "den": eps.den},
            });
            match site_ref {
                // a pinned site is named by its catalog id
                SiteRef::Pinned { id } => entry["id"] = Value::String(id.clone()),
                // a policy site is named by the digest of the program that priced it
                SiteRef::Policy { .. } => {
                    entry["programDigest"] = Value::String(cert.plan_sha256.clone());
                    entry["rotations"] = json!(cert.ty.cost.rotations);
                }
            }
            site_receipts.insert(role.as_str().to_ascii_uppercase(), entry);
        }

        // --- lookup and erase, one pair per distinct window width ---
        let widths: Vec<u8> = {
            let mut w: Vec<u8> = pairs.iter().map(|(_, w)| *w).collect();
            w.sort_unstable();
            w.dedup();
            w
        };
        let mut lookup_receipt = serde_json::Map::new();
        for c in &widths {
            let idx = width_index(*c)?;
            let (t, ands, ws, note) = self.lookup_price(req, &geo, *c, topology.clone(), collab)?;
            let mut note = note;
            note["t_exact"] = Value::String(t.to_string());
            note["peak"] = json!(ws);
            lookup_receipt.insert(c.to_string(), note);
            push(&mut nodes, NODE_LOOKUP[idx], price_of(t, ands, live, ws, vec![])?);
            let (et, eands, ews) = self.erase_price(&geo, *c, topology.clone(), collab)?;
            lookup_receipt[&c.to_string()]["erase_t_exact"] = Value::String(et.to_string());
            push(&mut nodes, NODE_ERASE[idx], price_of(et, eands, live, ews, vec![])?);
        }

        // --- the readout and the catalyst preparation ---
        let prep = catalyst_prep()?;
        let prep_errors = word_error_items("windowed.prep.words", &prep.error)?;
        push(&mut nodes, NODE_PREP, price_of(prep.t, 0, live, 0, prep_errors)?);

        let chain = geo.exponent_bits;
        let (readout_t, readout_rots, readout_exact, errors) =
            self.readout_price_at(req, chain, knobs.readout_cutoff)?;
        nodes.push(PricedNode {
            id: NODE_READOUT,
            price: NodePrice {
                t: readout_t.clone(),
                toffoli: 0,
                peak: live,
                live,
                errors,
                leaf: None,
            },
        });

        // --- the tree ---
        let mut root: Vec<Tree> = vec![leaf(NODE_PREP)];
        for (count, c) in &pairs {
            let idx = width_index(*c)?;
            let window = Tree::Conn {
                conn: Connector::Seq,
                children: vec![
                    leaf(NODE_LOOKUP[idx]),
                    leaf(NODE_SITE_U1),
                    leaf(NODE_QFT_WORK),
                    leaf(NODE_QFT_DATA),
                    leaf(NODE_SITE_U2),
                    leaf(NODE_QFT_DATA),
                    leaf(NODE_U3),
                    leaf(NODE_U4),
                    leaf(NODE_QFT_WORK),
                    leaf(NODE_SITE_U5),
                    leaf(NODE_ERASE[idx]),
                ],
            };
            root.push(Tree::Conn {
                conn: Connector::WindowStep { windows: u64::from(*count) },
                children: vec![window],
            });
        }
        root.push(leaf(NODE_READOUT));
        root.push(leaf(NODE_PREP));
        let tree = DesignTree {
            schema: DESIGN_TREE_SCHEMA.to_string(),
            geometry: Some(geo),
            root: Tree::Conn { conn: Connector::Seq, children: root },
        };
        tree.validate()?;

        let mut registry = Registry::new();
        for node in nodes {
            let id = node.id;
            registry
                .register(Box::new(node))
                .map_err(|e| rule(e, format!("two prices for the node {id}")))?;
        }

        let site_kind = if any_policy { USER_SITE_OPTION_ID } else { CATALOG_OPTION_ID };
        let option_id = if geo.n == PRIMARY_N { site_kind } else { ANY_N_OPTION_ID };
        // the run's T is a bound when any of its terms is: the signed step away from the
        // certified layout, or a window count nobody certified at this width
        let t_kind = if u4_basis == U4Basis::WorstCaseBound || !windows_certified {
            "bound"
        } else if readout_exact {
            "exact"
        } else {
            "expected"
        };
        let mut receipt = json!({
            "schema": forshor_schema::windowed::WINDOWED_SCHEMA,
            "n": geo.n,
            "windows": windows,
            "runs": pairs.iter().map(|(c, w)| json!([c, w])).collect::<Vec<_>>(),
            "max_windows": max_windows,
            "work_extra": knobs.work_pad,
            "precision_bits": knobs.qft_precision,
            "lookup": Value::Object(lookup_receipt),
            "sites": Value::Object(site_receipts),
            "readout": {
                "mode": match req.readout { Readout::Coherent => "coherent", Readout::Semiclassical => "semiclassical" },
                "rotations": readout_rots,
                "t_exact": readout_t.to_string(),
                "t_kind": if readout_exact { "exact" } else { "expected" },
                "cutoff": knobs.readout_cutoff,
            },
            "synthesis": match req.synthesis {
                Synthesis::RossSelinger => "ross_selinger",
                Synthesis::Fallback => "fallback",
                Synthesis::MixedFallback => "mixed_fallback",
            },
            "adder": priced.id(),
            "u4_basis": match u4_basis { U4Basis::PinnedExact => "exact", U4Basis::WorstCaseBound => "bound" },
            "max_windows_basis": if windows_certified { "certificate" } else { "bound" },
            "t_kind": t_kind,
            "precision_schedule": {
                "k": knobs.k,
                "eps_exp": knobs.eps_exp,
                "work_pad": knobs.work_pad,
                "qft_precision": knobs.qft_precision,
                "readout_cutoff": knobs.readout_cutoff,
                "site_row_precision": knobs.site_row_precision,
            },
            // the recovery certificate's failure bound is a ledger of real terms, not a
            // closed rational: it is named here and not charged until its certificate is
            // recorded, so no number is invented for it
            "recovery": {
                "basis": "certificate_pending",
                "certificate": "node_sound_windowed_recovery_n",
                "max_n": RECOVERY_MAX_N,
                "k_min": knobs.k,
            },
            "option": option_id,
            "site_kind": site_kind,
            "rankable": false,
            "at_primary_width": geo.n == PRIMARY_N,
        });
        if knobs.k > 0 {
            receipt["class"] = Value::String("wait".to_string());
            receipt["reason"] = Value::String(WINDOWED_PRECISION_SCHEDULE_PENDING.to_string());
        }

        Ok(WindowedDesign { tree, registry, receipt, option_id, rankable: false, windows })
    }

    /// The operand widths one site is installed at, from the one geometry.
    fn site_dims(geo: &OrderFindingGeometry, role: WindowSiteRole) -> Result<WindowSiteDims, Refusal> {
        let n = u64::from(geo.n);
        let data = geo.data_carry_w;
        let work = geo.work_w;
        Ok(match role {
            // the two-operand site multiplies the work register into the data register
            WindowSiteRole::U2 => WindowSiteDims::Pair([work, data]),
            WindowSiteRole::U1 => WindowSiteDims::Triple([n, n, work]),
            WindowSiteRole::U5 => WindowSiteDims::Triple([data, n, work]),
        })
    }

    /// The window's table lookup: `(t, and pairs, workspace, receipt)`.
    fn lookup_price(
        &self,
        req: &WindowedRequest,
        geo: &OrderFindingGeometry,
        c: u8,
        readout: ReadoutTopology,
        collab: &WindowedCollaborators<'_>,
    ) -> Result<(u128, u128, u64, Value), Refusal> {
        let n = u64::from(geo.n);
        match &req.lookup {
            LookupChoice::SelectSwap { swap_bits } => {
                let data_bits = u32::try_from(n).map_err(|_| overflow("table word"))?;
                let t = kernel_lookup_t(c, *swap_bits, data_bits)
                    .ok_or_else(|| overflow("lookup T"))?;
                // the swap network iterates over the unary helpers of the address above
                // the block bits
                let ws = tsub(u64::from(c), u64::from(*swap_bits).checked_add(1).unwrap_or(u64::MAX));
                // the kernel's law is four T per AND, so the AND count is exact
                let ands = exact_quarter(t).ok_or_else(|| overflow("lookup AND count"))?;
                Ok((
                    t,
                    ands,
                    ws,
                    json!({"kind": "select_swap", "swap_bits": swap_bits, "kernel": "forshor-kernel-windowed"}),
                ))
            }
            LookupChoice::Merged {} | LookupChoice::Anf { .. } => {
                let (variant, family, addr_bits, n1, skip_prefix_bits, cross_nnz, merged) = match &req.lookup {
                    LookupChoice::Merged {} => (
                        QromLookupVariant::MergedWindow,
                        TableFamily::SelectSwap,
                        u64::from(c),
                        None,
                        0,
                        None,
                        Some(forshor_components::MergedWindowPlan {
                            max_register_id: 2,
                            persistent_q: 2 * n + u64::from(c),
                            steps: vec![forshor_components::MergedStep {
                                target_register_id: 1,
                                slices: vec![forshor_components::MergedSlice {
                                    register_id: 2,
                                    lo_bit: 0,
                                    hi_bit: u64::from(c),
                                }],
                                table_width_out: 2 * n,
                                requires_clean_target_before: true,
                                leaves_clean_after: true,
                                redefinition: forshor_components::MergedRedefinition::CoherentQrom,
                                anf_and_nodes: 0,
                                anf_clean_uncompute: true,
                            }],
                        }),
                    ),
                    LookupChoice::Anf { family } => {
                        let tf = match family {
                            AnfFamily::UnaryShared => TableFamily::UnaryShared,
                            AnfFamily::SelectSwap => TableFamily::SelectSwap,
                            AnfFamily::RollingAnf => TableFamily::RollingAnf,
                            AnfFamily::BilinearAnf => TableFamily::BilinearAnf,
                            AnfFamily::PackedZeroTail => TableFamily::PackedZeroTail,
                            AnfFamily::SelectiveSkip => TableFamily::SelectiveSkip,
                            AnfFamily::ExhaustiveTruthTable { .. } => TableFamily::ExhaustiveTruthTable,
                        };
                        match family {
                            AnfFamily::BilinearAnf => {
                                let eff_a = u64::from(c.min(16));
                                let split_n1 = eff_a / 2;
                                let split_n2 = eff_a - split_n1;
                                let cross = ((1u64 << split_n1) - 1) * ((1u64 << split_n2) - 1);
                                (
                                    QromLookupVariant::AnfMonomial { degree: c.min(16) },
                                    tf,
                                    eff_a,
                                    Some(split_n1),
                                    0,
                                    Some(cross),
                                    None,
                                )
                            }
                            AnfFamily::PackedZeroTail => {
                                let skip = if c > 16 { u64::from(c - 16) } else { 1 };
                                let deg = (u64::from(c) - skip) as u8;
                                (
                                    QromLookupVariant::AnfMonomial { degree: deg },
                                    tf,
                                    u64::from(c),
                                    None,
                                    skip,
                                    None,
                                    None,
                                )
                            }
                            _ => (
                                QromLookupVariant::AnfMonomial { degree: c.min(16) },
                                tf,
                                u64::from(c.min(16)),
                                None,
                                0,
                                None,
                                None,
                            ),
                        }
                    }
                    LookupChoice::SelectSwap { .. } => unreachable!("handled above"),
                };
                let shape = TableShape {
                    addr_bits,
                    n1,
                    num_lanes: 1,
                    lane_width: 2 * n,
                    skip_prefix_bits,
                    swap_c: None,
                    cross_nnz,
                    family,
                    target_table_sha256: match &req.lookup {
                        LookupChoice::Anf {
                            family: AnfFamily::ExhaustiveTruthTable { target_table_sha256 },
                        } => Some(target_table_sha256.clone()),
                        _ => None,
                    },
                };
                let lookup_req = QromLookupRequest {
                    variant,
                    shape,
                    require_coherent_control: false,
                    require_adjoint: false,
                    claimed_assurance: AssuranceGrade::S3,
                    readout,
                    merged,
                };
                let cert = collab.lookup.evaluate_qrom_lookup(&lookup_req)?;
                let t = cert_t(&cert)?;
                if t.den() != &BigUint::from(1u32) {
                    return Err(overflow("lookup T"));
                }
                let t_int = u128::try_from(t.num().clone()).map_err(|_| overflow("lookup T"))?;
                let note = match &req.lookup {
                    LookupChoice::Merged {} => json!({
                        "kind": "merged_window",
                        "provider": cert.provider_id,
                        "variant": cert.variant,
                        "adapter": "window_trim",
                    }),
                    LookupChoice::Anf { .. } => json!({
                        "kind": "anf_monomial",
                        "family": family.as_str(),
                        "provider": cert.provider_id,
                        "variant": cert.variant,
                        "adapter": "anf_uncompute",
                    }),
                    LookupChoice::SelectSwap { .. } => unreachable!(),
                };
                Ok((
                    t_int,
                    cert.ty.cost.and_pairs,
                    cert_workspace(&cert),
                    note,
                ))
            }
        }
    }

    /// The window's table erase, priced by the injected collaborator. The table register
    /// is erased by measurement and phase fixup under every readout: the readout decides
    /// what happens to the exponent register, not to the table.
    fn erase_price(
        &self,
        geo: &OrderFindingGeometry,
        c: u8,
        readout: ReadoutTopology,
        collab: &WindowedCollaborators<'_>,
    ) -> Result<(u128, u128, u64), Refusal> {
        let request = UnlookupRequest {
            variant: UnlookupVariant::MeasuredGeneralSplit,
            addr_bits: u64::from(c),
            n1: None,
            require_coherent_control: false,
            handles_const_term_under_ctrl: false,
            claimed_assurance: AssuranceGrade::S3,
            readout,
            under_adjoint: false,
            // every erase acts on a table register, so its width travels with the request
            table_width_out: Some(2 * u64::from(geo.n)),
        };
        let cert = collab.erase.evaluate_unlookup(&request)?;
        let t = cert_t(&cert)?;
        if t.den() != &BigUint::from(1u32) {
            return Err(overflow("erase T"));
        }
        let t_int = u128::try_from(t.num().clone()).map_err(|_| overflow("erase T"))?;
        Ok((t_int, cert.ty.cost.and_pairs, cert_workspace(&cert)))
    }

    /// The readout: `(t, rotations, exact?, error items)`.
    ///
    /// Ross-Selinger synthesis spends the frozen words: T and synthesis error both come
    /// from the one frozen-word pricer, and the T is exact. A sampled protocol (fallback,
    /// mixed) is charged the measured mean T per rotation at the precision the design
    /// declares for its readout rotations, which is an expected count, and each rotation
    /// charges that precision to the ledger.
    fn readout_price_at(
        &self,
        req: &WindowedRequest,
        chain: u64,
        cutoff: u64,
    ) -> Result<(Rational, u128, bool, Vec<(String, ErrorUnit, BigUint)>), Refusal> {
        let chains: u128 = if req.readout == Readout::Coherent { 2 } else { 1 };
        let rotations = readout_rotations_at(chain, cutoff)?
            .checked_mul(chains)
            .ok_or_else(|| overflow("readout rotations"))?;
        match rotation_mode(req.synthesis) {
            RotationMode::FrozenWords => {
                let words = readout_words_at(chain, cutoff)?;
                let t = words.t.checked_mul(chains).ok_or_else(|| overflow("readout T"))?;
                let error = words.error.mul_u128(chains);
                Ok((
                    Rational::from_int(t),
                    rotations,
                    true,
                    word_error_items("windowed.readout.words", &error)?,
                ))
            }
            mode => {
                let declared = req.readout_eps.as_ref().ok_or_else(|| {
                    rule(
                        WINDOWED_READOUT_EPS_REQUIRED,
                        "rule: a sampled readout protocol is priced at the precision its rotations are held to, and this design declares none. Fix: set readout_eps to the per-rotation synthesis error".to_string(),
                    )
                })?;
                let eps = Rational::parse(&format!("{}/{}", declared.num, declared.den))
                    .map_err(|_| rule("windowed_readout_eps_malformed", "readout_eps is not an exact rational".to_string()))?;
                if eps.num() == &BigUint::from(0u32) {
                    return Err(rule(
                        "windowed_readout_eps_malformed",
                        "readout_eps must be positive: no sampled protocol synthesises a rotation exactly".to_string(),
                    ));
                }
                let eps_big = BigRat::parse_str_pair(&eps.num().to_string(), &eps.den().to_string())?;
                let mean = sampled_mean_t(mode, &eps_big)?;
                let per = big_to_rational(&mean.mean_T)?;
                // an expected count over the readout's rotations, rounded up once to a whole
                // gate count: the sampled means carry denominators the fold's integers do
                // not hold, and rounding up never under-charges
                let expected = per.checked_mul_int(rotations);
                let t = Rational::from_int(
                    u128::try_from(expected.ceil()).map_err(|_| overflow("readout T"))?,
                );
                let charged = eps.checked_mul_int(rotations);
                Ok((
                    t,
                    rotations,
                    false,
                    vec![(
                        "windowed.readout.synthesis".to_string(),
                        ErrorUnit::OperatorNorm,
                        units60(&charged),
                    )],
                ))
            }
        }
    }

    #[allow(dead_code)]
    fn readout_price(
        &self,
        req: &WindowedRequest,
        chain: u64,
    ) -> Result<(Rational, u128, bool, Vec<(String, ErrorUnit, BigUint)>), Refusal> {
        self.readout_price_at(req, chain, READOUT_CUTOFF)
    }
}

impl Default for WindowedModExp {
    fn default() -> Self {
        Self::new()
    }
}

impl ModExpSlotProvider for WindowedModExp {
    fn slot_id(&self) -> &'static str {
        WINDOWED_SLOT_ID
    }

    /// The windowed engine is selected by a windowed design, not by the generic slot
    /// request: the schedule, the lookup, the three sites and the readout are all part
    /// of the design, and none of them has a default this crate would be entitled to
    /// invent. The slot request is refused with the design it is missing.
    fn evaluate_modexp_slot(&self, _req: &ModExpSlotRequest) -> Result<SubroutineCert, Refusal> {
        Err(rule(
            WINDOWED_DESIGN_REQUIRED,
            format!(
                "the windowed engine prices a declared windowed design. Fix: send it as the full board's modular-exponentiation submission, with schema {}",
                forshor_schema::windowed::WINDOWED_SCHEMA
            ),
        ))
    }
}

/// The receipt block, completed with the fold's totals. `strict_qubits` is the run's
/// strict count: one wire more than the live peak.
pub fn receipt_with_cost(design: &WindowedDesign, cost: &Cost) -> Result<Value, Refusal> {
    let mut block = design.receipt.clone();
    block["t_exact"] = Value::String(cost.t_exact.to_string());
    block["t_ceil"] = Value::String(cost.t_exact.ceil().to_string());
    block["toffoli"] = json!(cost.toffoli);
    block["peak_qubits"] = json!(cost.peak_qubits);
    block["strict_qubits"] = json!(cost
        .peak_qubits
        .checked_add(1)
        .ok_or_else(|| overflow("strict width"))?);
    let mut expanded_items = Vec::new();
    for item in &cost.error_items {
        if item.name.starts_with("windowed.site.") && item.occurrences > 1 {
            for _ in 0..item.occurrences {
                let mut single = item.clone();
                single.occurrences = 1;
                expanded_items.push(single);
            }
        } else {
            expanded_items.push(item.clone());
        }
    }
    block["error_items"] = serde_json::to_value(&expanded_items)
        .map_err(|_| overflow("error ledger"))?;
    block["ledger_total"] = Value::String(cost.ledger_total().to_string());
    Ok(block)
}

/// The sites a design names, for a caller that has to resolve them before pricing.
pub fn site_refs(sites: &Sites) -> [(WindowSiteRole, &SiteRef); 3] {
    [
        (WindowSiteRole::U1, &sites.u1),
        (WindowSiteRole::U2, &sites.u2),
        (WindowSiteRole::U5, &sites.u5),
    ]
}

/// True when a design names at least one policy site.
pub fn has_policy_site(sites: &Sites) -> bool {
    site_refs(sites)
        .iter()
        .any(|(_, r)| matches!(r, SiteRef::Policy { .. }))
}

/// The board a policy site is written for, as it appears in a receipt.
pub fn site_board_name(board: SiteBoard) -> &'static str {
    match board {
        SiteBoard::Pp => "pp",
        SiteBoard::Ptp => "ptp",
    }
}

/// The exact rational of an `ExactRat`, or a refusal naming the field.
pub fn parse_exact(r: &ExactRat, what: &str) -> Result<Rational, Refusal> {
    Rational::parse(&format!("{}/{}", r.num, r.den))
        .map_err(|_| rule("windowed_rational_malformed", format!("{what} is not an exact rational")))
}

/// An exact rational as the wire's `{num, den}` pair.
pub fn to_exact(r: &Rational) -> ExactRat {
    exact_rat(r)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_transform_count_is_the_published_one() {
        assert_eq!(qft_t(2106, 31).expect("work"), 242_785);
        assert_eq!(qft_t(2049, 31).expect("data"), 236_173);
    }

    #[test]
    fn the_comparator_and_signed_steps_are_the_published_ones() {
        assert_eq!(u3_ands(2048).expect("u3") * 4, 16_388);
        assert_eq!(u4_price(2048).expect("u4"), (1_437_149, 5_748_596, U4Basis::PinnedExact));
        assert_eq!(U4_ANDS_AT_PRIMARY * 4, U4_T_AT_PRIMARY);
        assert_eq!(u4_workspace(2048).expect("ws"), 8_270);
    }

    #[test]
    fn the_signed_step_bounds_every_other_width() {
        let (ands, t, basis) = u4_price(4096).expect("u4 at another width");
        assert_eq!(ands * 4, t);
        assert_eq!(basis, U4Basis::WorstCaseBound);
        // every row plan of a 4096-bit modulus is covered: more rows and wider rows
        // than the published 2048-bit one
        assert!(t > 2 * 5_748_596, "{t}");
    }

    #[test]
    fn the_words_give_the_published_readout_and_catalyst() {
        assert_eq!(catalyst_prep().expect("prep").t, 3_917);
        assert_eq!(readout_words(4096).expect("readout").t, 12_119_450);
        assert_eq!(readout_rotations(4096).expect("rotations"), 102_075);
    }

    #[test]
    fn the_window_count_bound_is_the_certificate_at_the_primary_width() {
        let geo = WindowedModExp::geometry(2048).expect("geometry");
        assert_eq!(geo.work_w, 2106);
        assert_eq!(geo.data_carry_w, 2049);
        assert_eq!(geo.exponent_bits, 4096);
        assert_eq!(WindowedModExp::max_windows(&geo), 158);
        let other = WindowedModExp::geometry(4096).expect("geometry");
        assert_eq!(WindowedModExp::max_windows(&other), 8192 / 9);
    }

    #[test]
    fn the_resident_width_is_the_published_base() {
        let geo = WindowedModExp::geometry(2048).expect("geometry");
        assert_eq!(
            WindowedModExp::resident_q(&geo, 7, Readout::Semiclassical, Synthesis::RossSelinger)
                .expect("resident"),
            528_504
        );
    }
    // --- stand-in collaborators -----------------------------------------------------
    //
    // The design under test is the decode, not the collaborators: each stub answers
    // with a count this test knows, so what the decode asks for and what it does with
    // the answer are both visible.

    use forshor_schema::windowed::{Run, Sites};
    use forshor_schema::{
        AncillaDiscipline, AssuranceCert, ContextAlgebra, CostAlgebra, CostBasis, ErrorChannel,
        MetricBasis, MetricBasisVec, PhaseVerifierKind, RegisterSig, SubroutineTy,
    };
    use std::sync::Mutex;

    /// The refusal of a decode that must not succeed.
    fn err(r: Result<WindowedDesign, Refusal>) -> Refusal {
        match r {
            Err(e) => e,
            Ok(_) => panic!("the design was priced where it had to be refused"),
        }
    }

    fn cert_with(t: u128, ands: u128, workspace: u64, variant: String) -> SubroutineCert {
        let bases = MetricBasisVec {
            t_arith: MetricBasis::Basis(CostBasis::Exact),
            t_rot: MetricBasis::Unpriced,
            live_q: MetricBasis::Basis(CostBasis::Exact),
            disjoint_q: MetricBasis::Basis(CostBasis::Exact),
            clifford_2q: MetricBasis::Unpriced,
            err: MetricBasis::Basis(CostBasis::Exact),
            p_keep: MetricBasis::Basis(CostBasis::Exact),
            c_post: MetricBasis::Unpriced,
        };
        SubroutineCert {
            schema: forshor_components::SUBROUTINE_CERT_SCHEMA.to_string(),
            provider_id: "test/stub@0".to_string(),
            implementation_rev: "stub".to_string(),
            variant,
            ty: SubroutineTy {
                domain: RegisterSig { pins: vec![] },
                codomain: RegisterSig { pins: vec![] },
                context: ContextAlgebra {
                    supports_coherent_control: false,
                    global_phase_exact: true,
                    supports_adjoint: false,
                    uses_midcircuit_mx: false,
                    phase_verifier: PhaseVerifierKind::None,
                },
                ancilla: AncillaDiscipline {
                    clean_peak: workspace,
                    clean_disjoint: workspace,
                    dirty_borrowed: 0,
                    catalytic_resident: 0,
                    measured_scratch: 0,
                    restoration_verified: true,
                },
                error: ErrorChannel::exact_zero(),
                cost: CostAlgebra {
                    and_pairs: ands,
                    toffoli_ccx: 0,
                    t_single: t,
                    rotations: 0,
                    t_rot_num: "0".to_string(),
                    t_rot_den: "1".to_string(),
                    clifford_1q: 0,
                    clifford_2q: 0,
                    meas_mx: 0,
                    live_q: workspace,
                    disjoint_q: workspace,
                    forward_extent_q: workspace,
                    c_post: "UNPRICED".to_string(),
                    bases,
                },
                cert: AssuranceCert {
                    grade: AssuranceGrade::S3,
                    ceiling: AssuranceGrade::S3,
                    used_fallback: false,
                    kernel_crate: "stub".to_string(),
                    binding_sha256: "0".repeat(64),
                },
            },
            plan_sha256: "0".repeat(64),
            notes: vec![],
        }
    }

    #[derive(Default)]
    struct StubLookup {
        seen: Mutex<Vec<QromLookupVariant>>,
    }

    impl QromLookupProvider for StubLookup {
        fn lookup_provider_id(&self) -> &'static str {
            "test/lookup@0"
        }
        fn evaluate_qrom_lookup(&self, req: &QromLookupRequest) -> Result<SubroutineCert, Refusal> {
            self.seen.lock().expect("lock").push(req.variant);
            Ok(cert_with(0, 7, 11, "stub-lookup".into()))
        }
    }

    #[derive(Default)]
    struct StubErase {
        seen: Mutex<Vec<(UnlookupVariant, Option<u64>, u64)>>,
        controlled: Mutex<Vec<bool>>,
    }

    impl UnlookupPhaseFixupProvider for StubErase {
        fn unlookup_provider_id(&self) -> &'static str {
            "test/erase@0"
        }
        fn evaluate_unlookup(&self, req: &UnlookupRequest) -> Result<SubroutineCert, Refusal> {
            self.seen
                .lock()
                .expect("lock")
                .push((req.variant, req.table_width_out, req.addr_bits));
            self.controlled.lock().expect("lock").push(req.under_coherent_control());
            // the published measured erase of a c-bit window
            let c = req.addr_bits;
            let ands = (1u128 << (c / 2)) + (1u128 << ((c + 1) / 2)) - 4;
            Ok(cert_with(0, ands, 3, "stub-erase".into()))
        }
    }

    struct StubSites {
        t: u128,
        workspace: u64,
    }

    impl TypedSubroutineProvider for StubSites {
        type Request = WindowSiteRequest;
        fn provider_id(&self) -> &'static str {
            "test/site@0"
        }
        fn implementation_rev(&self) -> &'static str {
            "stub"
        }
        fn context_algebra(&self, _req: &Self::Request) -> ContextAlgebra {
            ContextAlgebra {
                supports_coherent_control: false,
                global_phase_exact: true,
                supports_adjoint: false,
                uses_midcircuit_mx: false,
                phase_verifier: PhaseVerifierKind::None,
            }
        }
        fn evaluate_typed(&self, req: &Self::Request) -> Result<SubroutineCert, Refusal> {
            Ok(cert_with(self.t, 0, self.workspace, req.role.as_str().to_string()))
        }
    }

    fn pinned(id: &str) -> SiteRef {
        SiteRef::Pinned { id: id.to_string() }
    }

    fn policy() -> SiteRef {
        SiteRef::Policy { board: SiteBoard::Pp, policy: serde_json::json!({"leaf": "signed"}) }
    }

    fn design(n: u32, runs: &[(u32, u8)], site: SiteRef) -> WindowedRequest {
        WindowedRequest {
            schema: forshor_schema::windowed::WINDOWED_SCHEMA.to_string(),
            n,
            runs: runs.iter().map(|(count, width)| Run { count: *count, width: *width }).collect(),
            lookup: LookupChoice::SelectSwap { swap_bits: 7 },
            sites: Sites { u1: site.clone(), u2: site.clone(), u5: site },
            shifted_add: false,
            readout: Readout::Semiclassical,
            synthesis: Synthesis::RossSelinger,
            site_eps: None,
            readout_eps: None,
        }
    }

    fn delta() -> Rational {
        Rational::new(BigUint::from(1u32), BigUint::from(100u32)).expect("delta")
    }

    fn decode_with(
        req: &WindowedRequest,
        lookup: &StubLookup,
        erase: &StubErase,
        site: &StubSites,
    ) -> Result<WindowedDesign, Refusal> {
        let collab = WindowedCollaborators { lookup, erase, site };
        WindowedModExp::new().decode(req, AdderChoice::Cuccaro, &collab)
    }

    fn price_of_node(d: &WindowedDesign, id: &str) -> NodePrice {
        let node = Node {
            provider: id.to_string(),
            params: BTreeMap::new(),
            coherent: false,
            adjointable: false,
        };
        let ctx = forshor_components::Ctx {
            controlled: false,
            overlay: None,
            delta: delta(),
            rotation_groups: Default::default(),
            multiplicity: 1,
            geometry: None,
        };
        d.registry.get(id).expect("registered").price(&node, &ctx).expect("priced")
    }

    const NATIVE: [(u32, u8); 2] = [(14, 27), (143, 26)];

    #[test]
    fn the_run_is_a_sequence_of_window_steps_between_the_catalyst_and_the_readout() {
        let lookup = StubLookup::default();
        let erase = StubErase::default();
        let site = StubSites { t: 0, workspace: 1 };
        let d = decode_with(&design(2048, &NATIVE, pinned("native")), &lookup, &erase, &site)
            .expect("decodes");
        let Tree::Conn { conn, children } = &d.tree.root else { panic!("root is a connector") };
        assert_eq!(*conn, Connector::Seq);
        assert_eq!(children.len(), 5, "catalyst, a step per width, readout, catalyst");
        assert_eq!(children[0], leaf(NODE_PREP));
        assert_eq!(children[3], leaf(NODE_READOUT));
        assert_eq!(children[4], leaf(NODE_PREP));
        let Tree::Conn { conn, children: window } = &children[1] else { panic!("window step") };
        assert_eq!(*conn, Connector::WindowStep { windows: 14 });
        let Tree::Conn { conn, children: steps } = &window[0] else { panic!("window") };
        assert_eq!(*conn, Connector::Seq);
        assert_eq!(steps.len(), 11, "lookup, three sites, four transforms, u3, u4, erase");
        assert_eq!(steps[1], leaf(NODE_SITE_U1));
        assert_eq!(steps[4], leaf(NODE_SITE_U2));
        assert_eq!(steps[9], leaf(NODE_SITE_U5));
        assert_eq!(d.windows, 157);
    }

    #[test]
    fn the_erase_request_carries_the_table_width_and_measures_under_every_readout() {
        let lookup = StubLookup::default();
        let site = StubSites { t: 0, workspace: 1 };
        for readout in [Readout::Semiclassical, Readout::Coherent] {
            let mut req = design(2048, &NATIVE, pinned("native"));
            req.readout = readout;
            let erase = StubErase::default();
            decode_with(&req, &lookup, &erase, &site).expect("decodes");
            let seen = erase.seen.lock().expect("lock").clone();
            assert_eq!(seen.len(), 2, "one erase price per distinct window width");
            for (variant, width, _) in &seen {
                // the readout decides the exponent register's fate, never the table's
                assert_eq!(*variant, UnlookupVariant::MeasuredGeneralSplit, "{readout:?}");
                assert_eq!(*width, Some(4096), "the width of the table being erased");
            }
            // the exponent window is the table's address, never its control
            assert!(erase.controlled.lock().expect("lock").iter().all(|c| !c), "{readout:?}");
        }
    }

    #[test]
    fn a_select_swap_lookup_does_not_consult_the_lookup_option() {
        let lookup = StubLookup::default();
        let erase = StubErase::default();
        let site = StubSites { t: 0, workspace: 1 };
        let d = decode_with(&design(2048, &NATIVE, pinned("native")), &lookup, &erase, &site)
            .expect("decodes");
        assert!(lookup.seen.lock().expect("lock").is_empty());
        // the published lookup count of a 27-bit window at the primary width
        let p = price_of_node(&d, NODE_LOOKUP[27 - usize::from(MIN_WINDOW_WIDTH)]);
        assert_eq!(p.t.to_string(), "6275064/1");
    }

    #[test]
    fn a_merged_lookup_is_priced_by_the_lookup_option() {
        let lookup = StubLookup::default();
        let erase = StubErase::default();
        let site = StubSites { t: 0, workspace: 1 };
        let mut req = design(2048, &NATIVE, pinned("native"));
        req.lookup = LookupChoice::Merged {};
        decode_with(&req, &lookup, &erase, &site).expect("decodes");
        assert_eq!(
            lookup.seen.lock().expect("lock").as_slice(),
            &[QromLookupVariant::MergedWindow, QromLookupVariant::MergedWindow]
        );
    }

    #[test]
    fn every_leaf_holds_the_run_resident_and_its_own_workspace() {
        let lookup = StubLookup::default();
        let erase = StubErase::default();
        let site = StubSites { t: 0, workspace: 358_579 };
        let d = decode_with(&design(2048, &NATIVE, pinned("native")), &lookup, &erase, &site)
            .expect("decodes");
        for id in [NODE_PREP, NODE_U3, NODE_U4, NODE_QFT_WORK, NODE_SITE_U1] {
            let p = price_of_node(&d, id);
            assert_eq!(p.live, 528_504, "{id}");
            assert!(p.live <= p.peak, "{id}");
        }
        assert_eq!(price_of_node(&d, NODE_SITE_U1).peak, 528_504 + 358_579);
    }

    #[test]
    fn a_schedule_outside_the_certificate_is_refused_by_the_kernel() {
        let lookup = StubLookup::default();
        let erase = StubErase::default();
        let site = StubSites { t: 0, workspace: 1 };
        for (runs, code) in [
            (vec![(121u32, 26u8), (38, 25)], WINDOW_COUNT_UNCERTIFIED),
            (vec![(256, 16)], WINDOW_COUNT_UNCERTIFIED),
            (vec![(1, 28), (156, 26), (1, 12)], WINDOW_WIDTH_OUT_OF_RANGE),
            (vec![(14, 27), (142, 26)], WINDOW_SUM_MISMATCH),
        ] {
            let e = err(decode_with(&design(2048, &runs, pinned("native")), &lookup, &erase, &site));
            assert_eq!(e.code, code, "{runs:?}");
        }
    }

    #[test]
    fn a_policy_site_prices_at_another_certified_width() {
        let lookup = StubLookup::default();
        let erase = StubErase::default();
        let site = StubSites { t: 1_000, workspace: 7 };
        // 1024 bits: an exponent of 2048 bits read as 78 x 26 + 1 x 20
        let d = decode_with(&design(1024, &[(78, 26), (1, 20)], policy()), &lookup, &erase, &site)
            .expect("prices at another width");
        assert_eq!(d.option_id, ANY_N_OPTION_ID);
        assert_eq!(d.receipt["site_kind"], USER_SITE_OPTION_ID);
        assert_eq!(d.receipt["u4_basis"], "bound");
        assert_eq!(d.receipt["max_windows_basis"], "bound");
        assert_eq!(d.receipt["t_kind"], "bound", "a bound term makes the run's T a bound");
        assert_eq!(d.receipt["at_primary_width"], false);
        assert!(!d.rankable);
        let d = decode_with(&design(2048, &NATIVE, pinned("native")), &lookup, &erase, &site)
            .expect("decodes");
        assert_eq!(d.option_id, CATALOG_OPTION_ID);
        assert_eq!(d.receipt["site_kind"], CATALOG_OPTION_ID);
        assert_eq!(d.receipt["u4_basis"], "exact");
        assert_eq!(d.receipt["t_kind"], "exact");
    }

    #[test]
    fn a_modulus_above_the_certified_precisions_waits_for_the_schedule() {
        let lookup = StubLookup::default();
        let erase = StubErase::default();
        let site = StubSites { t: 1_000, workspace: 7 };
        // Check all kMin interval boundaries:
        for (n, want_k) in [
            (128, 0),
            (2048, 0),
            (2086, 0),
            (2087, 1),
            (2902, 1),
            (2903, 2),
            (3982, 2),
            (3983, 3),
            (4096, 3),
            (5427, 3),
            (5428, 4),
            (7317, 4),
            (7318, 5),
            (9801, 5),
            (9802, 6),
            (13018, 6),
            (13019, 7),
            (16384, 7),
        ] {
            assert_eq!(k_min(n), want_k, "n = {n}");
        }
        // 2086 is the widest k=0 modulus: it prices without wait class
        let d2086 = decode_with(&design(2086, &[(160, 26), (1, 12)], policy()), &lookup, &erase, &site)
            .expect("the widest k=0 width prices");
        assert_eq!(d2086.receipt["precision_schedule"]["k"], 0);
        assert!(d2086.receipt.get("class").is_none());

        // Above 2086 (e.g., 4096 with k=3, 2087 with k=1): prices at Package-2 precisions via kMin(n)
        // with basis certificate_pending, rankable false, and class wait (windowed_precision_schedule_pending).
        let d4096 = decode_with(&design(4096, &[(313, 26), (2, 27)], policy()), &lookup, &erase, &site)
            .expect("4096 prices at k=3");
        assert_eq!(d4096.receipt["precision_schedule"]["k"], 3);
        assert_eq!(d4096.receipt["precision_schedule"]["eps_exp"], 24);
        assert_eq!(d4096.receipt["precision_schedule"]["work_pad"], 67);
        assert_eq!(d4096.receipt["precision_schedule"]["qft_precision"], 34);
        assert_eq!(d4096.receipt["precision_schedule"]["readout_cutoff"], 29);
        assert_eq!(d4096.receipt["precision_schedule"]["site_row_precision"], 35);
        assert_eq!(d4096.receipt["work_extra"], 67);
        assert_eq!(d4096.receipt["precision_bits"], 34);
        assert_eq!(d4096.receipt["readout"]["cutoff"], 29);
        assert_eq!(d4096.receipt["recovery"]["basis"], "certificate_pending");
        assert_eq!(d4096.receipt["rankable"], false);
        assert!(!d4096.rankable);
        assert_eq!(d4096.receipt["class"], "wait");
        assert_eq!(d4096.receipt["reason"], WINDOWED_PRECISION_SCHEDULE_PENDING);

        let d2087 = decode_with(&design(2087, &[(160, 26), (1, 14)], policy()), &lookup, &erase, &site)
            .expect("2087 prices at k=1");
        assert_eq!(d2087.receipt["precision_schedule"]["k"], 1);
        assert_eq!(d2087.receipt["work_extra"], 61);
        assert_eq!(d2087.receipt["precision_bits"], 32);
        assert_eq!(d2087.receipt["readout"]["cutoff"], 27);
        assert_eq!(d2087.receipt["recovery"]["basis"], "certificate_pending");
        assert_eq!(d2087.receipt["rankable"], false);
        assert_eq!(d2087.receipt["class"], "wait");
        assert_eq!(d2087.receipt["reason"], WINDOWED_PRECISION_SCHEDULE_PENDING);
    }

    fn closed_form(c: u32) -> u128 {
        8_803_668 + 4 * ((1u128 << (c - 7)) - 2) + 4 * ((1u128 << (c / 2)) + (1u128 << ((c + 1) / 2)) - 4)
    }

    #[test]
    fn one_window_with_free_sites_costs_the_published_closed_form() {
        let lookup = StubLookup::default();
        let erase = StubErase::default();
        let site = StubSites { t: 0, workspace: 1 };
        for c in 9u8..=27 {
            // 157 windows, one of them c bits wide
            let runs = [(1u32, c), (40 - u32::from(c), 27), (116 + u32::from(c), 26)];
            let d = decode_with(&design(2048, &runs, pinned("native")), &lookup, &erase, &site)
                .expect("decodes");
            let idx = usize::from(c - MIN_WINDOW_WIDTH);
            let mut window = Rational::from_int(0u128);
            for id in [
                NODE_LOOKUP[idx], NODE_SITE_U1, NODE_QFT_WORK, NODE_QFT_DATA, NODE_SITE_U2,
                NODE_QFT_DATA, NODE_U3, NODE_U4, NODE_QFT_WORK, NODE_SITE_U5, NODE_ERASE[idx],
            ] {
                window = window.add(&price_of_node(&d, id).t);
            }
            assert_eq!(window, Rational::from_int(closed_form(u32::from(c))), "c = {c}");
        }
    }

    #[test]
    fn the_frozen_words_charge_their_synthesis_error_and_nothing_is_invented() {
        let lookup = StubLookup::default();
        let erase = StubErase::default();
        let site = StubSites { t: 0, workspace: 1 };
        let d = decode_with(&design(2048, &NATIVE, pinned("native")), &lookup, &erase, &site)
            .expect("decodes");
        let readout = price_of_node(&d, NODE_READOUT);
        assert_eq!(readout.errors.len(), 1);
        assert_eq!(readout.errors[0].0, "windowed.readout.words");
        let prep = price_of_node(&d, NODE_PREP);
        assert_eq!(prep.errors[0].0, "windowed.prep.words");
        // the recovery bound is named, not charged with a number nobody proved
        assert_eq!(d.receipt["recovery"]["basis"], "certificate_pending");
        for id in [NODE_READOUT, NODE_PREP, NODE_U4, NODE_SITE_U1] {
            assert!(price_of_node(&d, id).errors.iter().all(|(n, _, _)| n != "windowed.recovery"));
        }
    }

    #[test]
    fn a_sampled_readout_charges_its_declared_precision_per_rotation() {
        let lookup = StubLookup::default();
        let erase = StubErase::default();
        let site = StubSites { t: 0, workspace: 1 };
        let mut req = design(2048, &NATIVE, pinned("native"));
        req.synthesis = Synthesis::Fallback;
        let e = err(decode_with(&req, &lookup, &erase, &site));
        assert_eq!(e.code, WINDOWED_READOUT_EPS_REQUIRED);
        req.readout_eps = Some(ExactRat { num: "1".into(), den: "10207500".into() });
        let d = decode_with(&req, &lookup, &erase, &site).expect("decodes");
        let readout = price_of_node(&d, NODE_READOUT);
        // 102075 rotations, each charged 1/10207500: exactly 1/100
        let charged = Rational::new(BigUint::from(1u32), BigUint::from(100u32)).expect("rat");
        assert_eq!(readout.errors, vec![(
            "windowed.readout.synthesis".to_string(),
            ErrorUnit::OperatorNorm,
            units60(&charged),
        )]);
        assert_eq!(d.receipt["t_kind"], "expected");
    }

    #[test]
    fn the_receipt_keys_sites_by_role_and_lookups_by_width() {
        let lookup = StubLookup::default();
        let erase = StubErase::default();
        let site = StubSites { t: 5, workspace: 1 };
        let d = decode_with(&design(2048, &NATIVE, pinned("native")), &lookup, &erase, &site)
            .expect("decodes");
        for role in ["U1", "U2", "U5"] {
            let s = &d.receipt["sites"][role];
            assert_eq!(s["source"], "pinned", "{role}");
            assert_eq!(s["id"], "native", "{role}");
            assert_eq!(s["t_exact"], "5/1", "{role}");
            assert!(s.get("peak").is_some());
        }
        let lookups = d.receipt["lookup"].as_object().expect("a map");
        assert_eq!(lookups.keys().cloned().collect::<Vec<_>>(), vec!["26".to_string(), "27".to_string()]);
        assert_eq!(lookups["27"]["t_exact"], "6275064");
        assert_ne!(lookups["26"]["t_exact"], lookups["27"]["t_exact"]);
    }

    #[test]
    fn an_adder_without_a_counted_comparator_is_refused_with_a_fix() {
        let lookup = StubLookup::default();
        let erase = StubErase::default();
        let site = StubSites { t: 0, workspace: 1 };
        let collab = WindowedCollaborators { lookup: &lookup, erase: &erase, site: &site };
        let e = err(WindowedModExp::new().decode(
            &design(2048, &NATIVE, pinned("native")),
            AdderChoice::Gidney,
            &collab,
        ));
        assert_eq!(e.code, WINDOWED_ADDER_UNAVAILABLE);
        assert!(e.reason.contains("cuccaro"), "{}", e.reason);
    }

    #[test]
    fn the_slot_asks_for_the_design_it_is_missing() {
        let e = WindowedModExp::new()
            .evaluate_modexp_slot(&ModExpSlotRequest {
                group: forshor_components::ModExpGroupDomain::ZModN {
                    n_bits: 2048,
                    modulus_class: "rsa".to_string(),
                },
                exponent: forshor_schema::ExponentSpec::single(4096, true).expect("exponent"),
                base_count: 1,
                require_coherent_control: false,
                require_adjoint: false,
                target_output_enc: forshor_schema::RegisterEncoding::Unsigned { width: 2048 },
                claimed_assurance: AssuranceGrade::S3,
            })
            .expect_err("refused");
        assert_eq!(e.code, WINDOWED_DESIGN_REQUIRED);
        assert!(e.reason.contains("forshor.windowed/v1"), "{}", e.reason);
    }
}
