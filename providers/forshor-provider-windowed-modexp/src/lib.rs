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
use forshor_schema::rotation_pricing::{sampled_mean_t, BigRat, RotationMode};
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
/// The signed U4 step's T at the primary width, from the published construction.
pub const U4_T_AT_PRIMARY: u128 = 5_748_596;
/// Readout word index the semiclassical chain stops at.
pub const READOUT_CUTOFF: u64 = 26;
/// Catalyst width the preparation (and its inverse) covers.
pub const CATALYST_WIDTH: u64 = 33;

/// T of the frozen synthesis word `j` (`j = 2..=33`), as published with the windowed
/// construction. `WORD_T[0]` is `j = 2`.
pub const WORD_T: [u64; 32] = [
    0, 1, 132, 124, 126, 128, 130, 128, 128, 130, 130, 132, 130, 130, 130, 128, 130, 130, 132, 126,
    132, 130, 130, 126, 126, 130, 134, 130, 138, 138, 138, 140,
];

// --- refusal codes -----------------------------------------------------------------

/// The windowed design asks for an adder whose U3 circuit this binary does not build.
pub const WINDOWED_ADDER_UNAVAILABLE: &str = "windowed_adder_unavailable";
/// A count did not fit, and is refused rather than wrapped.
pub const WINDOWED_COST_OVERFLOW: &str = "windowed_cost_overflow";
/// The modular-exponentiation slot was asked without a windowed design.
pub const WINDOWED_DESIGN_REQUIRED: &str = "windowed_design_required";
/// The lookup family depends on the modulus.
pub const WINDOWED_LOOKUP_N_DEPENDENT: &str = "anf_n_dependent";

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

/// T of the signed U4 step, and the basis that number stands on.
///
/// The step's row plan follows the modulus's signed digits, and an order-finding board
/// never sees the modulus. At the certified layout the published construction's own
/// count is used. At any other width the worst case over all moduli of that width is
/// charged: signed digits are never adjacent, so at most every other position opens a
/// row, and no row is wider than the comparison width.
pub fn u4_t(n: u64) -> Result<(u128, U4Basis), Refusal> {
    if n == u64::from(PRIMARY_N) {
        return Ok((U4_T_AT_PRIMARY, U4Basis::PinnedExact));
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
    let t = rows
        .checked_mul(8)
        .and_then(|v| {
            v.checked_add(
                4u128
                    .checked_mul(u128::from(wc).checked_mul(2)?.checked_sub(1)?)
                    .unwrap_or(u128::MAX),
            )
        })
        .ok_or_else(|| overflow("signed step T"))?;
    Ok((t, U4Basis::WorstCaseBound))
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

/// T of the frozen word `j`, or `None` outside the pinned pool.
pub fn word_t(j: u64) -> Option<u64> {
    if !(2..=CATALYST_WIDTH).contains(&j) {
        return None;
    }
    WORD_T.get((j - 2) as usize).copied()
}

/// T of the catalyst preparation (and, equally, of its inverse): `Σ_{j=2}^{33} wordT j`.
pub fn catalyst_prep_t() -> Result<u128, Refusal> {
    let mut acc: u128 = 0;
    for j in 2..=CATALYST_WIDTH {
        let w = word_t(j).ok_or_else(|| overflow("catalyst word"))?;
        acc = acc.checked_add(u128::from(w)).ok_or_else(|| overflow("catalyst T"))?;
    }
    Ok(acc)
}

/// Rotations of one semiclassical readout chain of `chain` wires:
/// `Σ_{j=2}^{cutoff} (chain + 1 - j)`.
pub fn readout_rotations(chain: u64) -> Result<u128, Refusal> {
    let mut acc: u128 = 0;
    for j in 2..=READOUT_CUTOFF {
        let count = tsub(chain.checked_add(1).ok_or_else(|| overflow("readout chain"))?, j);
        acc = acc
            .checked_add(u128::from(count))
            .ok_or_else(|| overflow("readout rotations"))?;
    }
    Ok(acc)
}

/// T of one semiclassical readout chain synthesized from the frozen words:
/// `Σ_{j=2}^{cutoff} (chain + 1 - j) * wordT j`.
pub fn readout_words_t(chain: u64) -> Result<u128, Refusal> {
    let mut acc: u128 = 0;
    for j in 2..=READOUT_CUTOFF {
        let count = u128::from(tsub(chain.checked_add(1).ok_or_else(|| overflow("readout chain"))?, j));
        let w = u128::from(word_t(j).ok_or_else(|| overflow("readout word"))?);
        acc = acc
            .checked_add(count.checked_mul(w).ok_or_else(|| overflow("readout T"))?)
            .ok_or_else(|| overflow("readout T"))?;
    }
    Ok(acc)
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
        Ok(NodeShape { rotations: 0, group: None })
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
    let mut t = c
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
        t = 0;
        let _ = t;
    }
    Ok(acc)
}

/// Qubits a collaborator's leaf holds beyond the run's resident registers.
fn cert_workspace(cert: &SubroutineCert) -> u64 {
    cert.ty.ancilla.clean_peak
}

fn readout_topology(readout: Readout) -> ReadoutTopology {
    match readout {
        Readout::Coherent => ReadoutTopology::Coherent,
        Readout::Semiclassical => ReadoutTopology::SemiclassicalSequential { control_wires: 1 },
    }
}

fn rotation_mode(synthesis: Synthesis) -> Option<RotationMode> {
    match synthesis {
        Synthesis::RossSelinger => None,
        Synthesis::Fallback => Some(RotationMode::Fallback),
        Synthesis::MixedFallback => Some(RotationMode::Mixed),
    }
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
    /// windowed run's own work-register padding. One geometry pricer, no parallel
    /// width arithmetic.
    pub fn geometry(n: u32) -> Result<OrderFindingGeometry, Refusal> {
        OrderFindingGeometry::for_n_with(n, WORK_EXTRA, 2 * u64::from(n)).map_err(|e| {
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
    pub fn decode(
        &self,
        req: &WindowedRequest,
        adder: AdderChoice,
        delta: &Rational,
        collab: &WindowedCollaborators<'_>,
    ) -> Result<WindowedDesign, Refusal> {
        let geo = Self::geometry(req.n)?;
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
                let sum: u64 = pairs.iter().map(|(c, w)| u64::from(*c) * u64::from(*w)).sum();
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
        let windows: u128 = pairs.iter().map(|(c, _)| u128::from(*c)).sum();

        let swap_bits = match &req.lookup {
            LookupChoice::SelectSwap { swap_bits } => *swap_bits,
            _ => 0,
        };
        let live = Self::resident_q(&geo, swap_bits, req.readout, req.synthesis)?;
        let topology = readout_topology(req.readout);

        let mut nodes: Vec<PricedNode> = Vec::new();
        fn push(nodes: &mut Vec<PricedNode>, id: &'static str, price: NodePrice) {
            nodes.push(PricedNode { id, price });
        }

        // --- the fixed leaves of every window ---
        let qft_work = qft_t(geo.work_w, PRECISION_BITS)?;
        let qft_data = qft_t(geo.data_carry_w, PRECISION_BITS)?;
        let transform_ws = tsub(PRECISION_BITS, 2);
        push(
            &mut nodes,
            NODE_QFT_WORK,
            price_of(qft_work, u128::from(qft_ands(geo.work_w, PRECISION_BITS)?), live, transform_ws, vec![])?,
        );
        push(
            &mut nodes,
            NODE_QFT_DATA,
            price_of(qft_data, u128::from(qft_ands(geo.data_carry_w, PRECISION_BITS)?), live, transform_ws, vec![])?,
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

        let (u4_total, u4_basis) = u4_t(n)?;
        push(&mut nodes, NODE_U4, price_of(u4_total, u4_total / 4, live, u4_workspace(n)?, vec![])?);

        // --- the three sites ---
        let site_eps = req.site_eps.clone();
        let mut site_receipts: Vec<Value> = Vec::new();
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
            site_receipts.push(json!({
                "role": role.as_str(),
                "source": match site_ref { SiteRef::Pinned { .. } => "pinned", SiteRef::Policy { .. } => "policy" },
                "id": match site_ref { SiteRef::Pinned { id } => Value::String(id.clone()), SiteRef::Policy { .. } => Value::Null },
                "programDigest": Value::Null,
                "provider": cert.provider_id,
                "t_exact": t.to_string(),
                "peak": ws,
                "eps": {"num": eps.num, "den": eps.den},
            }));
        }

        // --- lookup and erase, one pair per distinct window width ---
        let widths: Vec<u8> = {
            let mut w: Vec<u8> = pairs.iter().map(|(_, w)| *w).collect();
            w.sort_unstable();
            w.dedup();
            w
        };
        let mut lookup_receipt = json!({});
        for c in &widths {
            let idx = width_index(*c)?;
            let (t, ands, ws, note) = self.lookup_price(req, &geo, *c, topology.clone(), collab)?;
            lookup_receipt = note;
            push(&mut nodes, NODE_LOOKUP[idx], price_of(t, ands, live, ws, vec![])?);
            let (et, eands, ews) = self.erase_price(&geo, *c, topology.clone(), collab)?;
            push(&mut nodes, NODE_ERASE[idx], price_of(et, eands, live, ews, vec![])?);
        }

        // --- the readout and the catalyst preparation ---
        let prep = catalyst_prep_t()?;
        push(&mut nodes, NODE_PREP, price_of(prep, 0, live, 0, vec![])?);

        let chain = geo.exponent_bits;
        let (readout_t, readout_rots, readout_exact, readout_errors) =
            self.readout_price(req, chain, delta)?;
        let recovery = Rational::new(BigUint::from(1u32), BigUint::from(2u32))
            .map_err(|_| overflow("recovery bound"))?
            .mul(delta);
        let mut errors = readout_errors;
        errors.push((
            "windowed.recovery".to_string(),
            ErrorUnit::OperatorNorm,
            units60(&recovery),
        ));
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

        let option_id = if any_policy { USER_SITE_OPTION_ID } else { CATALOG_OPTION_ID };
        let receipt = json!({
            "schema": forshor_schema::windowed::WINDOWED_SCHEMA,
            "n": geo.n,
            "windows": windows,
            "runs": pairs.iter().map(|(c, w)| json!([c, w])).collect::<Vec<_>>(),
            "max_windows": max_windows,
            "work_extra": WORK_EXTRA,
            "precision_bits": PRECISION_BITS,
            "lookup": lookup_receipt,
            "sites": site_receipts,
            "readout": {
                "mode": match req.readout { Readout::Coherent => "coherent", Readout::Semiclassical => "semiclassical" },
                "rotations": readout_rots,
                "t_exact": readout_t.to_string(),
                "t_kind": if readout_exact { "exact" } else { "expected" },
            },
            "synthesis": match req.synthesis {
                Synthesis::RossSelinger => "ross_selinger",
                Synthesis::Fallback => "fallback",
                Synthesis::MixedFallback => "mixed_fallback",
            },
            "adder": priced.id(),
            "u4_basis": match u4_basis { U4Basis::PinnedExact => "exact", U4Basis::WorstCaseBound => "bound" },
            "option": option_id,
            "rankable": false,
            "at_primary_width": geo.n == PRIMARY_N,
        });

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
                Ok((
                    t,
                    t / 4,
                    ws,
                    json!({"kind": "select_swap", "swap_bits": swap_bits, "kernel": "forshor-kernel-windowed"}),
                ))
            }
            LookupChoice::Merged {} | LookupChoice::Anf { .. } => {
                let (variant, family) = match &req.lookup {
                    LookupChoice::Merged {} => (QromLookupVariant::MergedWindow, TableFamily::SelectSwap),
                    LookupChoice::Anf { family } => (
                        QromLookupVariant::AnfMonomial { degree: c },
                        match family {
                            AnfFamily::UnaryShared => TableFamily::UnaryShared,
                            AnfFamily::SelectSwap => TableFamily::SelectSwap,
                            AnfFamily::RollingAnf => TableFamily::RollingAnf,
                            AnfFamily::BilinearAnf => TableFamily::BilinearAnf,
                            AnfFamily::PackedZeroTail => TableFamily::PackedZeroTail,
                            AnfFamily::SelectiveSkip => TableFamily::SelectiveSkip,
                            AnfFamily::ExhaustiveTruthTable { .. } => TableFamily::ExhaustiveTruthTable,
                        },
                    ),
                    LookupChoice::SelectSwap { .. } => unreachable!("handled above"),
                };
                let shape = TableShape {
                    addr_bits: u64::from(c),
                    n1: None,
                    num_lanes: 1,
                    lane_width: 2 * n,
                    skip_prefix_bits: 0,
                    swap_c: None,
                    cross_nnz: None,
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
                    merged: None,
                };
                let cert = collab.lookup.evaluate_qrom_lookup(&lookup_req)?;
                let t = cert_t(&cert)?;
                if t.den() != &BigUint::from(1u32) {
                    return Err(overflow("lookup T"));
                }
                let t_int = u128::try_from(t.num().clone()).map_err(|_| overflow("lookup T"))?;
                Ok((
                    t_int,
                    cert.ty.cost.and_pairs,
                    cert_workspace(&cert),
                    json!({"kind": "provider", "provider": cert.provider_id, "variant": cert.variant}),
                ))
            }
        }
    }

    /// The window's table erase, priced by the injected collaborator. The erase form is
    /// DERIVED from the readout: a coherent readout keeps the exponent register live, so
    /// the table is erased coherently; a semiclassical readout measures the table out.
    fn erase_price(
        &self,
        geo: &OrderFindingGeometry,
        c: u8,
        readout: ReadoutTopology,
        collab: &WindowedCollaborators<'_>,
    ) -> Result<(u128, u128, u64), Refusal> {
        let coherent = matches!(readout, ReadoutTopology::Coherent);
        let request = UnlookupRequest {
            variant: if coherent {
                UnlookupVariant::CoherentUnaryAdjoint
            } else {
                UnlookupVariant::MeasuredGeneralSplit
            },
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
    /// Ross-Selinger synthesis spends the frozen words, whose T counts are pinned data,
    /// so the count is exact. The fallback protocols are charged the measured mean T per
    /// rotation at the precision each rotation is held to, which is an expected count.
    fn readout_price(
        &self,
        req: &WindowedRequest,
        chain: u64,
        delta: &Rational,
    ) -> Result<(Rational, u128, bool, Vec<(String, ErrorUnit, BigUint)>), Refusal> {
        let chains: u128 = if req.readout == Readout::Coherent { 2 } else { 1 };
        let rotations = readout_rotations(chain)?
            .checked_mul(chains)
            .ok_or_else(|| overflow("readout rotations"))?;
        match rotation_mode(req.synthesis) {
            None => {
                let t = readout_words_t(chain)?
                    .checked_mul(chains)
                    .ok_or_else(|| overflow("readout T"))?;
                Ok((Rational::from_int(t), rotations, true, vec![]))
            }
            Some(mode) => {
                // the readout's share of the budget, spread evenly over its own
                // rotations: each is held to delta / (2 * rotations)
                let denom = BigUint::from(2u32) * BigUint::from(rotations);
                let eps = Rational::new(delta.num().clone(), delta.den() * denom)
                    .map_err(|_| overflow("readout precision"))?;
                let eps_big = BigRat::parse_str_pair(&eps.num().to_string(), &eps.den().to_string())?;
                let mean = sampled_mean_t(mode, &eps_big)?;
                let per = big_to_rational(&mean.mean_T)?;
                let t = per.checked_mul_int(rotations);
                let half = Rational::new(BigUint::from(1u32), BigUint::from(2u32))
                    .map_err(|_| overflow("budget"))?
                    .mul(delta);
                Ok((
                    t,
                    rotations,
                    false,
                    vec![(
                        "windowed.readout.synthesis".to_string(),
                        ErrorUnit::OperatorNorm,
                        units60(&half),
                    )],
                ))
            }
        }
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
    block["error_items"] = serde_json::to_value(&cost.error_items)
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
        assert_eq!(u4_t(2048).expect("u4"), (5_748_596, U4Basis::PinnedExact));
        assert_eq!(u4_workspace(2048).expect("ws"), 8_270);
    }

    #[test]
    fn the_signed_step_bounds_every_other_width() {
        let (t, basis) = u4_t(4096).expect("u4 at another width");
        assert_eq!(basis, U4Basis::WorstCaseBound);
        // every row plan of a 4096-bit modulus is covered: more rows and wider rows
        // than the published 2048-bit one
        assert!(t > 2 * 5_748_596, "{t}");
    }

    #[test]
    fn the_words_give_the_published_readout_and_catalyst() {
        assert_eq!(catalyst_prep_t().expect("prep"), 3_917);
        assert_eq!(readout_words_t(4096).expect("readout"), 12_119_450);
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
        WindowedModExp::new().decode(req, AdderChoice::Cuccaro, &delta(), &collab)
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
    fn the_erase_request_carries_the_table_width_and_the_derived_form() {
        let lookup = StubLookup::default();
        let erase = StubErase::default();
        let site = StubSites { t: 0, workspace: 1 };
        decode_with(&design(2048, &NATIVE, pinned("native")), &lookup, &erase, &site)
            .expect("decodes");
        let seen = erase.seen.lock().expect("lock").clone();
        assert_eq!(seen.len(), 2, "one erase price per distinct window width");
        for (variant, width, _) in &seen {
            assert_eq!(*variant, UnlookupVariant::MeasuredGeneralSplit);
            assert_eq!(*width, Some(4096), "the width of the table being erased");
        }
        // a coherent readout keeps the exponent register live, so the table cannot be
        // measured out: the erase form is derived, never declared
        let mut req = design(2048, &NATIVE, pinned("native"));
        req.readout = Readout::Coherent;
        let erase = StubErase::default();
        decode_with(&req, &lookup, &erase, &site).expect("decodes");
        assert!(erase
            .seen
            .lock()
            .expect("lock")
            .iter()
            .all(|(v, _, _)| *v == UnlookupVariant::CoherentUnaryAdjoint));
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
    fn a_policy_site_prices_at_any_certified_width() {
        let lookup = StubLookup::default();
        let erase = StubErase::default();
        let site = StubSites { t: 1_000, workspace: 7 };
        let d = decode_with(&design(4096, &[(313, 26), (2, 27)], policy()), &lookup, &erase, &site)
            .expect("prices at another width");
        assert_eq!(d.option_id, USER_SITE_OPTION_ID);
        assert_eq!(d.receipt["u4_basis"], "bound");
        assert_eq!(d.receipt["at_primary_width"], false);
        assert!(!d.rankable);
        let d = decode_with(&design(2048, &NATIVE, pinned("native")), &lookup, &erase, &site)
            .expect("decodes");
        assert_eq!(d.option_id, CATALOG_OPTION_ID);
        assert_eq!(d.receipt["u4_basis"], "exact");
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
            &delta(),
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
