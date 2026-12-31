//! The full board's windowed modular-exponentiation option.
//!
//! A full-board submission may name a windowed design as its modular exponentiation.
//! This module is the one place that wires that design up: it injects every collaborator
//! the windowed provider composes (the table lookup, the table erase and the three window
//! sites) as a trait object, decodes the design into the typed design tree, and prices
//! that tree with the one design pricer. Nothing here composes a price: the run's T and
//! its peak are the fold's, and this module only reads them off.
//!
//! No board is added. The design arrives on the existing full board, as its submitted
//! modular exponentiation.

use forshor_components::adapters::anf_uncompute::{AnfUncompute, AnfUncomputeWrap};
use forshor_components::adapters::window_trim::TrimAdapter;
use forshor_components::{
    QromLookupProvider, QromLookupRequest, QromLookupVariant, TypedSubroutineProvider,
    UnlookupPhaseFixupProvider, WindowSiteRequest,
};
use forshor_provider_lookup_anf::AnfLookupProvider;
use forshor_provider_merged_window::MergedWindowProvider;
use forshor_provider_pinned_site::PinnedSiteProvider;
use forshor_provider_windowed_modexp::{
    has_policy_site, is_wait, receipt_with_cost, WindowedCollaborators, WindowedModExp,
};
use forshor_schema::adder_choice::AdderChoice;
use forshor_schema::budget::BudgetRule;
use forshor_schema::rational::Rational;
use forshor_schema::windowed::{SiteRef, WindowedRequest};
use forshor_schema::{ContextAlgebra, Refusal, RefusalClass, SubroutineCert};
use num_bigint::BigUint;
use serde_json::{json, Value};

use crate::accounting::DeltaSpec;
use crate::design::tokens_sha256;
use crate::windowed_site::ProductSessionSite;

/// A full-board request that names a windowed design and a historical head: the windowed
/// option has no historical form to replay.
pub const WINDOWED_HISTORICAL_UNSUPPORTED: &str = "windowed_historical_unsupported";
/// The windowed error ledger reaches or exceeds the error pool bound (strict `<` required).
pub const LEDGER_NOT_STRICTLY_BELOW: &str = "ledger_not_strictly_below";

/// Routes a lookup request to the option that prices that variant, wrapped in its
/// typed domain-trim (`window_trim`) or uncompute (`anf_uncompute`) adapter.
struct LookupRouter {
    merged: TrimAdapter<MergedWindowProvider>,
    anf: AnfUncomputeWrap<AnfLookupProvider>,
}

impl QromLookupProvider for LookupRouter {
    fn lookup_provider_id(&self) -> &'static str {
        "forshor/lookup-router@1.1.1"
    }

    fn evaluate_qrom_lookup(&self, req: &QromLookupRequest) -> Result<SubroutineCert, Refusal> {
        match req.variant {
            QromLookupVariant::MergedWindow => self.merged.evaluate_qrom_lookup(req),
            _ => self.anf.evaluate_qrom_lookup(req),
        }
    }
}

/// Routes a site request to the provider that holds it: the built-in catalog for a
/// pinned site, the board session (`ProductSessionSite`) for a participant policy.
struct SiteRouter {
    pinned: PinnedSiteProvider,
    session: ProductSessionSite,
}

impl TypedSubroutineProvider for SiteRouter {
    type Request = WindowSiteRequest;

    fn provider_id(&self) -> &'static str {
        "forshor/window-site-router@1.1.1"
    }

    fn implementation_rev(&self) -> &'static str {
        "window_site_router_v1"
    }

    fn context_algebra(&self, req: &Self::Request) -> ContextAlgebra {
        match &req.source {
            SiteRef::Pinned { .. } => self.pinned.context_algebra(req),
            SiteRef::Policy { .. } => self.session.context_algebra(req),
        }
    }

    fn evaluate_typed(&self, req: &Self::Request) -> Result<SubroutineCert, Refusal> {
        match &req.source {
            SiteRef::Pinned { .. } => self.pinned.evaluate_typed(req),
            SiteRef::Policy { .. } => self.session.evaluate_typed(req),
        }
    }
}

fn refusal_reply(stage: &str, r: &Refusal) -> Value {
    let mut reply = json!({
        "ok": false,
        "stage": stage,
        "state": "refused",
        "board": "full",
        "reason": r.code,
        "refusal": r,
        "refusal_object": crate::refusal_object::refusal_object(&r.code),
    });
    if is_wait(&r.code) {
        // waits for a later release; the design itself is not rejected
        reply["class"] = Value::String("wait".to_string());
    }
    reply
}

/// The reply to a windowed design sent with a historical head.
pub fn historical_refusal() -> Value {
    refusal_reply(
        "parse",
        &Refusal::new(
            WINDOWED_HISTORICAL_UNSUPPORTED,
            RefusalClass::Rejection,
            "rule: a windowed modular exponentiation is priced as submitted, and a historical head has no windowed form to replay. Fix: drop head from the request",
        ),
    )
}

/// Price a windowed design submitted on the full board. The adder is selected on the
/// request, exactly as it is everywhere else.
pub fn evaluate(
    submitted: &Value,
    delta: &DeltaSpec,
    msg: &serde_json::Map<String, Value>,
) -> Value {
    let adder = match AdderChoice::from_request(msg) {
        Ok(a) => a,
        Err(e) => return refusal_reply("parse", &e),
    };
    let req = match WindowedRequest::from_value(submitted) {
        Ok(r) => r,
        Err(e) => return refusal_reply("parse", &e),
    };
    let delta_rat = match Rational::new(delta.num.clone(), delta.den.clone()) {
        Ok(d) => d,
        Err(e) => {
            return refusal_reply(
                "parse",
                &Refusal::new(e, RefusalClass::Rejection, "delta is not an exact rational"),
            )
        }
    };
    let lookup = LookupRouter {
        merged: TrimAdapter::new(MergedWindowProvider::new(), 1, 1),
        anf: AnfUncomputeWrap::new(AnfLookupProvider::new(), AnfUncompute::Bennett),
    };
    let erase = MergedWindowProvider::new();
    let site = SiteRouter {
        pinned: PinnedSiteProvider::new(),
        session: ProductSessionSite::new(),
    };
    let collab = WindowedCollaborators {
        lookup: &lookup,
        erase: &erase as &dyn UnlookupPhaseFixupProvider,
        site: &site,
    };
    let design = match WindowedModExp::new().decode(&req, adder, &collab) {
        Ok(d) => d,
        Err(e) => return refusal_reply("pricing", &e),
    };
    let cost = match forshor_cost::design::price(&design.tree, &design.registry, &delta_rat) {
        Ok(c) => c,
        Err(e) => return refusal_reply("pricing", &e),
    };
    let rule = BudgetRule::ACTIVE;
    let pool_rat = match rule {
        BudgetRule::V111BLite => match Rational::new(delta.num.clone(), &delta.den * 2u32) {
            Ok(p) => p,
            Err(e) => {
                return refusal_reply(
                    "pricing",
                    &Refusal::new(e, RefusalClass::Rejection, "pool is not an exact rational"),
                )
            }
        },
        BudgetRule::V120PoolDelta => delta_rat.clone(),
    };
    let one60 = forshor_cost::exact_ledger::one();
    let pool_units = (pool_rat.num() * &one60) / pool_rat.den();
    let ledger_items: Vec<(BigUint, forshor_schema::budget::ErrorUnit)> = cost
        .error_items
        .iter()
        .map(|it| (&it.units60 * BigUint::from(it.occurrences), it.unit))
        .collect();
    let fits_units = forshor_cost::exact_ledger::total(&ledger_items, rule)
        .is_some_and(|tot| forshor_cost::exact_ledger::fits(&tot, &pool_units));
    if (has_policy_site(&req.sites) || req.site_eps.is_some())
        && (!fits_units || cost.ledger_total() >= pool_rat)
    {
        return refusal_reply(
            "pricing",
            &Refusal::new(
                LEDGER_NOT_STRICTLY_BELOW,
                RefusalClass::Rejection,
                format!(
                    "rule: the windowed error ledger total {} is not strictly below the error pool bound {}/{}. Fix: lower site_eps or readout_eps so the total stays strictly below {}/{}",
                    cost.ledger_total(),
                    pool_rat.num(),
                    pool_rat.den(),
                    pool_rat.num(),
                    pool_rat.den()
                ),
            ),
        );
    }
    let block = match receipt_with_cost(&design, &cost) {
        Ok(b) => b,
        Err(e) => return refusal_reply("pricing", &e),
    };
    let (tokens, table) = match design.tree.to_tokens() {
        Ok(t) => t,
        Err(e) => return refusal_reply("pricing", &e),
    };
    static DEFAULT_EMITTER: forshor_cost::DefaultSubroutineIrEmitter =
        forshor_cost::DefaultSubroutineIrEmitter;
    let ir_v2 = match forshor_cost::emit_subroutine_ir_v2(&design.tree, &|_| {
        Some(&DEFAULT_EMITTER as &dyn forshor_components::SubroutineIrEmit)
    }) {
        Ok(ir) => ir,
        Err(e) => return refusal_reply("pricing", &e),
    };
    // the block is the one place the strict count and the run's T kind are computed
    let strict = block["strict_qubits"].clone();
    let t_kind = block["t_kind"].clone();
    let mut reply = json!({
        "ok": true,
        "stage": "resolved",
        "state": "windowed",
        "board": "full",
        "bill": {
            "Q": cost.peak_qubits,
            "Q_strict": strict,
            "T_num": cost.t_exact.num().to_string(),
            "T_den": cost.t_exact.den().to_string(),
            "T_ceil": cost.t_exact.ceil().to_string(),
            "T_kind": t_kind,
            "toffoli": cost.toffoli,
        },
        "receipt": {"windowed": block},
        "subroutine_ir_v2_sha256": ir_v2.subroutine_ir_v2_sha256,
        // the record the cross-check consumes: the design tree this price was folded over
        "circuit_ir": {
            "schema": crate::design::TOKENS_SCHEMA,
            "tokens_sha256": tokens_sha256(&tokens),
            "tokens": tokens.len(),
            "nodes": table.len(),
        },
        "rankable": design.rankable,
        "option": design.option_id,
        "hosted_verdict": false,
        "qualified": false,
    });
    if let Some(c) = reply["receipt"]["windowed"].get("class").cloned() {
        reply["class"] = c;
    }
    if let Some(r) = reply["receipt"]["windowed"].get("reason").cloned() {
        reply["reason"] = r;
    }
    reply
}

/// Whether a full-board submission names a windowed modular exponentiation.
pub fn submitted_modexp(choices: &Value) -> Option<&Value> {
    choices.get("submitted_modexp")
}
