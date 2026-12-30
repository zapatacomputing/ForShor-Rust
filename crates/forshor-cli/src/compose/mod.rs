//! Resolve named, participant-selected kernels once. Geometry, error spending
//! and price are separate passes over the same ordered, size-bound ledger.
mod budget;
pub mod contract;
mod exact_ledger;
mod extended;
pub mod fourier;
pub mod mlowgate;
pub(crate) mod overlays;
mod refinement;
pub mod standalone_leaf;
pub mod substitute;
mod transforms;

use crate::json::{object, tag, Object, Result};
use crate::size::algebra::{small, width, Charge};
use crate::size::yield_bound::Scenario;
use crate::{bytes, digest, normalized_request, schedule_order, size};
use budget::Budget;
use native_assembly::Tail;
use num_bigint::BigUint as Nat;
use num_traits::{One, ToPrimitive, Zero};
use serde_json::{json, Value};
use std::collections::BTreeSet;

use contract::BODY;

struct Program<'a> {
    preparations: crate::certify::preparations::Programs,
    roles: Value,
    measured: bool,
    order: &'a str,
    direct: Option<fourier::Program>,
    budget: Budget,
    transforms: transforms::Selection,
    plan: Value,
}

/// The top-level `leaf: {"form": "signed_product"}` selects the signed shell
/// for every PhaseProduct leaf of the design. It is applied as the module
/// field `leaf_method: "signed"` on every module that has product leaves, so
/// the engines price the shell at exactly the leaves they price (including
/// balanced HRS squares and native Fourier twiddles), once. A module that
/// already chose a leaf keeps its own choice. Shave modules use grid leaves,
/// which have no product register for a shell to replace.
fn sign_module(req: &mut Value) -> &'static str {
    if req == "leaf" {
        *req = json!({"terminal": true, "leaf_method": "signed"});
        return "signed";
    }
    if extended::signed_terminal(req) {
        return "already_signed";
    }
    let Some(obj) = req.as_object_mut() else {
        return "not_applicable";
    };
    match obj.get("leaf_method").and_then(Value::as_str) {
        Some("signed") => return "already_signed",
        Some(_) => return "module_leaf_kept",
        None => (),
    }
    if !matches!(obj.get("overflow").and_then(Value::as_str), Some("grow" | "shave")) {
        return "not_applicable_grid_leaf";
    }
    obj.insert("leaf_method".into(), json!("signed"));
    "signed"
}

fn checked_roles(
    msg: &Object,
    sites: &[&str],
    validator: &mut forshor_product::Session,
    sign_all: bool,
) -> Result<(Value, Value)> {
    let modules = msg
        .get("modules")
        .and_then(Value::as_object)
        .filter(|m| !m.is_empty() && m.len() <= sites.len())
        .ok_or("modules")?;
    if bytes(&msg["modules"]).len() > 2 * 1024 * 1024 {
        return Err("module_volume");
    }
    let selectors = msg
        .get("use")
        .and_then(Value::as_object)
        .ok_or("site_selectors")?;
    if selectors
        .keys()
        .any(|key| key != "default" && !sites.contains(&key.as_str()))
    {
        return Err("inactive_role");
    }
    let mut used = BTreeSet::new();
    let mut owners = json!({});
    let mut defaults = 0;
    for &key in sites {
        let owner = match selectors.get(key) {
            Some(owner) => owner,
            None => {
                defaults += 1;
                selectors.get("default").ok_or("unbound_role")?
            }
        }
        .as_str()
        .filter(|s| modules.contains_key(*s))
        .ok_or("unknown_module")?;
        used.insert(owner);
        owners[key] = json!(owner);
    }
    if used.len() != modules.len() || (defaults == 0 && selectors.contains_key("default")) {
        return Err("unused_module_or_default");
    }
    let mut checked = json!({});
    let mut evidence = json!({});
    let mut signing = json!({});
    for (id, raw_value) in modules {
        // A band's `inv_cert` is checked exactly as on the standalone boards and
        // then removed: it certifies the points and never changes the price.
        let (stripped, inv_cert_proofs) = extended::take_inv_certs(raw_value)?;
        let value = &stripped;
        if id.is_empty()
            || id.len() > 48
            || !id
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == b'-')
        {
            return Err("module_id");
        }
        if value == "leaf" && !sign_all {
            checked[id] = json!("leaf");
            evidence[id] = json!({"kernel":"unbalanced_terminal/v1"});
        } else if msg.contains_key("contract_version") {
            let (mut req, source) = if value == "leaf" {
                // Only reached when signing: the terminal leaf becomes the
                // signed terminal below.
                (json!("leaf"), json!("inline"))
            } else {
                contract::resolve(value)?
            };
            if sign_all {
                signing[id] = json!(sign_module(&mut req));
            }
            if req.is_object() {
                let cfg =
                    native_borrow::parse_node_cfg(&req).map_err(|_| "invalid_or_unsupported_kernel")?;
                let honoured = native_borrow::NodeCfg {
                    tap_merge: req["overflow"] == "shave" && cfg.tap_merge,
                    adder: if req["overflow"] == "shave" {
                        cfg.adder
                    } else {
                        forshor_schema::PricedAdder::Cuccaro
                    },
                    ..native_borrow::NodeCfg::default()
                };
                if cfg != honoured {
                    return Err("module_node_option_ignored");
                }
            }
            extended::validate_module(&req)?;
            evidence[id] = json!({"kernel":contract::family(&req),"source":source,"program_sha256":digest(&bytes(&req)),
                "scope":"structural validation; implementation qualification separate"});
            if let Some(proofs) = &inv_cert_proofs {
                evidence[id]["inv_cert_proofs"] = proofs.clone();
            }
            checked[id] = req;
        } else {
            let req = normalized_request(value.clone())?;
            let plan = size::evaluate(
                &json!({"board":"symbolic","target":"pp","request":req}),
                validator,
            )?;
            if plan["ok"] != true {
                return Err("invalid_or_unavailable_pp");
            }
            evidence[id] = json!({"kernel":plan["formula"]["kernel"]["id"],"program_sha256":digest(&bytes(&req)),
                "check":plan["table_check"],"scope":"structural table replay; lowerer equivalence open"});
            if let Some(proofs) = &inv_cert_proofs {
                evidence[id]["inv_cert_proofs"] = proofs.clone();
            }
            checked[id] = req;
        }
    }
    let mut roles = json!({});
    for &key in sites {
        let id = owners[key].as_str().ok_or("role_owner")?;
        roles[key] = checked[id].clone();
    }
    let mut plan = json!({"owners":owners,"modules":evidence});
    if sign_all {
        plan["leaf_selection"] = json!({"form":"signed_product","applied_as":"module leaf_method",
            "modules":signing});
    }
    Ok((roles, plan))
}

fn bounded_width(v: &Value) -> Result<u32> {
    let n = small(&width(v)?)?;
    if n > 1 << 20 {
        return Err("component_width_limit");
    }
    Ok(n as u32)
}

struct Instance {
    output: Value,
    charge: Charge,
    peak: Nat,
    loss_ppb: u64,
    loss_units60: Nat,
}

impl<'a> Program<'a> {
    /// See `Budget::reservable`: the IQFT tail and preparation ceilings are
    /// charged outside the transform reservations, so they come off first.
    fn reservable(&self, certified: &Nat) -> Result<u64> {
        let scale = Nat::one() << 128usize;
        let tail_ppb = ((certified * 1_000_000_000u64 + &scale - 1u32) / &scale)
            .to_u64()
            .ok_or("error_range")?;
        let prep_ppb = small(&crate::certify::settle::ppb(&self.preparations.error()))?;
        Ok(self
            .budget
            .reservable(tail_ppb.checked_add(prep_ppb).ok_or("error_range")?))
    }

    fn parse(
        msg: &'a Object,
        validator: &mut forshor_product::Session,
        sign_all: bool,
    ) -> Result<Self> {
        let readout = tag(msg, "readout", "coherent")?;
        let order = schedule_order(msg, readout)?;
        let measured = readout == "semiclassical";
        let direct = msg.get("iqft").map(fourier::Program::parse).transpose()?;
        if measured && direct.is_some() {
            return Err("measured_has_no_iqft");
        }
        let mut sites = BODY.to_vec();
        if !measured && direct.is_none() {
            sites.push("exponent");
        }
        let (roles, mut plan) = checked_roles(msg, &sites, validator, sign_all)?;
        let transforms = transforms::Selection::parse(msg, &roles)?;
        if msg.contains_key("contract_version") {
            plan["contract_version"] = json!(contract::VERSION);
            plan["contracts"] = contract::bind(&roles, &plan["owners"], msg)?;
            plan["transforms"] = transforms.describe();
            plan["symbolic"] = transforms.symbolic();
            if let Some(pv) = transforms.provider() {
                plan["provider"] = pv.describe();
            }
            if let Some(mult) = transforms.multiplier() {
                plan["multiplier"] = mult.describe();
            }
            if let Some(mlg) = msg.get("mlowgate") {
                plan["mlowgate_import"] = mlowgate::parse_and_import_overlay(mlg)?;
            }
            if msg.contains_key("fourier") {
                plan["fourier_construction"]=json!("selected-v1: direct before owner maxima; kick reference uses selected rotation inventory");
            }
            sites.extend(transforms.extra_sites());
        }
        if measured {
            sites.push("feedback");
        }
        let preparations = crate::certify::preparations::Programs::parse(msg, &mut sites)?;
        let mut fixed_ppb = transforms.fixed_reservation()?;
        if msg.contains_key("preparations") {
            plan["preparations"] = preparations.manifest();
            let prep_ppb = small(&crate::certify::settle::ppb(&preparations.error()))?;
            transforms
                .check_preparation_width(plan["preparations"]["fourier_prep"]["width"].as_u64())?;
            fixed_ppb = prep_ppb.checked_add(fixed_ppb).ok_or("error_range")?;
            plan["preparation_ceiling_ppb"] = json!(prep_ppb);
            plan["binding_status"]=json!("table and known lower limits checked; actual widths, eligibility, remaining errors and price coverage require substitution");
            plan["transforms"]["budget_rule"]=json!("only unresolved synthesis uses the pool. Verified words, catalytic reservations, driver cuts, kick deviation and IQFT error are additional.");
        }
        let budget = Budget::parse(msg, &sites, fixed_ppb)?;
        transforms.check_methods(&budget, preparations.contains("fourier_prep"))?;
        plan["budget"] = budget.plan(&sites);
        plan["domain"] = json!({"n":"2 <= n < work", "widths":"n+work+4 and rounds <= 2^20; positive rounds",
            "batch":"omit sizes or supply 1..16 entries","substitution":"per-kernel count and placement guards checked at actual widths"});
        plan["readout"] = json!(readout);
        plan["power_order"] = json!(order);
        plan["exponent"] = json!(if measured {
            "causal_feedback"
        } else if direct.is_some() {
            "parity_iqft"
        } else {
            "split_iqft"
        });
        plan["interfaces"] = json!({
            "step1":"controlled PP(n+1,w+1)","step5":"controlled PP(n+2,w+1)",
            "step2":"PP(w+1,n+2)","step4":"PP(w+1,n+w+4) twice",
            "data":"transform(n+1) and adjoint", "work":"transform(w) and adjoint",
            "scratch":"two transform(n+w+3) / adjoint pairs", "own":"fixed one-qubit-scratch add/negate shell",
            "rounds":"repeat body m times; use fresh control only after measurement and reset",
            "layout":"disjoint static reserves plus sequential arithmetic and synthesis temporary budgets"});
        if let Some(driver) = msg.get("fourier").and_then(|v| v.get("exponent")) {
            if driver["choice"] != "exact"
                && !(driver["target"] == "exact" && driver["backend"] == "ross_selinger")
            {
                plan["exponent"] = json!("fourier_driver");
            }
        }
        if transforms.hrs() {
            plan["interfaces"]["step4"] = json!("four P4ab products (w+1,n+2)");
            plan["interfaces"]["scratch"] =
                json!("HRS comparator bundle: P3 and CT transforms, no scratch register");
            plan["interfaces"]["own"] = json!("two Toffolis and odd gradients per round");
        } else if let Some(mult) = transforms.multiplier() {
            if mult.is_quotient_stream() {
                plan["interfaces"]["step4"] = json!("PP(w+1,n+2) twice (streamed quotient, no scratch)");
                plan["interfaces"]["scratch"] =
                    json!("eliminated by quotient_stream (1 streamed quotient bit)");
                plan["interfaces"]["own"] =
                    json!("quotient_stream shell: streamed quotient reduction, zero scratch register");
            } else {
                plan["interfaces"]["step4"] =
                    json!("split Step 4: PP(w+1,split_lo+1) + PP(w+1,split_hi+1) twice");
                plan["interfaces"]["own"] =
                    json!("split_step_compare shell: 1 split_carry bit across split Step 4 halves");
            }
        }
        Ok(Self {
            preparations,
            roles,
            measured,
            order,
            direct,
            budget,
            transforms,
            plan,
        })
    }

    fn specialize(&self, args: &Value, h: Option<u32>) -> Result<Instance> {
        let obj = object(
            args,
            &[
                "n",
                "work",
                "rounds",
                "exponents",
                "readout_mode",
                "control_wires",
                "round_order",
            ],
        )?;
        let multi_mode = obj.contains_key("exponents")
            || obj.contains_key("readout_mode")
            || obj.contains_key("control_wires")
            || obj.contains_key("round_order");
        if multi_mode {
            return self.specialize_multi(args, obj, h);
        }
        let n = bounded_width(&args["n"])?;
        let w = bounded_width(&args["work"])?;
        let m = bounded_width(&args["rounds"])?;
        if n < 2 || w <= n || n + w + 4 > 1 << 20 {
            return Err("geometry");
        }
        if let Some(h) = h {
            if native_guards::dyadic_work(n, h) != Some(w) {
                return Err("precision_refinement");
            }
        }
        let single_spec =
            forshor_schema::ExponentSpec::single(u64::from(m), self.measured).map_err(|_| "geometry")?;
        self.transforms.check_multi_register(&single_spec)?;
        let tail = if self.measured {
            Tail::Feedback
        } else if self.direct.is_some() {
            Tail::External
        } else {
            Tail::Split
        };
        let mut ledger = self.transforms.assemble(&self.roles, n, w, m, tail)?;
        let claims = if self.transforms.hrs() || self.transforms.uses_custom_multiplier() {
            ledger["evidence"]["reserve_claims"].clone()
        } else {
            contract::reserve_claims(&ledger)?
        };
        let capacity = ledger["reserve_need"].clone();
        let mut certified = Nat::zero();
        if let Some(program) = &self.direct {
            let tail = program.apply(m)?;
            let parts = ledger["parts"].as_array_mut().ok_or("missing_parts")?;
            let mut word_part = json!({"role":"exponent","count":1,"base_T":tail.t,"rotations":0,"parity_iqft":tail.evidence});
            if self.plan.get("contract_version").is_some() {
                word_part["phase_extra"] = json!(0);
            }
            parts.push(word_part);
            certified = tail.error;
        }
        let mut refinement = if self.transforms.hrs() {
            transforms::validate_hrs(&ledger, n, w, m, tail)?
        } else if let Some(mult) = self.transforms.multiplier() {
            transforms::validate_multiplier_topology(&ledger, mult, n, w, &single_spec)?
        } else {
            refinement::check(&self.roles, n, w, m, self.order, tail, h, &ledger)?
        };
        if let Some(required) = ledger["fourier_effects"]["required_synthesis"].as_object() {
            for (role, method) in required {
                // fourier_prep permits global fallback / mixed_fallback / direct synthesis
                if role == "fourier_prep" {
                    continue;
                }
                let declared = self.transforms.profile_rotations(role);
                if !self.preparations.contains(role)
                    && method != self.budget.method(role)
                    && declared != Some(self.budget.method(role))
                {
                    return Err("fourier_synthesis_conflict");
                }
            }
        }
        let reservable = self.reservable(&certified)?;
        self.preparations.assign(&mut ledger, true)?;
        let (mut receipt, transform_ppb) =
            self.transforms
                .apply(&self.roles, &mut ledger, self.budget.pool(), reservable)?;
        self.preparations.assign(&mut ledger, false)?;
        if self.plan.get("preparations").is_some() && receipt.get("selective_kick").is_some() {
            receipt["selective_kick"]["inventory_scope"]=json!("historical RS eligibility screen only: pre-phase rotation inventory and isolated kick projection, not settled prices or preparation charges; use charges and price.role_prices");
        }
        if self.preparations.contains("fourier_prep") {
            for evidence in [
                &mut ledger["fourier_effects"],
                &mut receipt["fourier"]["details"],
            ] {
                evidence["required_synthesis"]["fourier_prep"] = json!("verified_words");
            }
        } else if ledger["fourier_effects"]["required_synthesis"]
            .get("fourier_prep")
            .is_some()
        {
            let fp_method = self.budget.method("fourier_prep");
            ledger["fourier_effects"]["required_synthesis"]["fourier_prep"] = json!(fp_method);
            if receipt["fourier"]["details"]["required_synthesis"].is_object() {
                receipt["fourier"]["details"]["required_synthesis"]["fourier_prep"] =
                    json!(fp_method);
            }
        }
        let q = ledger["Q_disjoint"].as_u64().ok_or("disjoint_allocation")?;
        let live = ledger["Q_live"].as_u64().ok_or("live_allocation")?;
        let parts = ledger["parts"].as_array().ok_or("missing_parts")?;
        let settlement = self.budget.settle(parts)?;
        let peak = q + u64::from(settlement.ancilla);
        let scale = Nat::one() << 128usize;
        let tail_ppb = ((&certified * 1_000_000_000u64 + &scale - 1u32) / &scale)
            .to_u64()
            .ok_or("error_range")?;
        let prep_error = self.preparations.error();
        let prep_ppb = small(&crate::certify::settle::ppb(&prep_error))?;
        let specific_ppb = tail_ppb
            .checked_add(transform_ppb)
            .and_then(|v| v.checked_add(prep_ppb))
            .ok_or("error_range")?;
        let loss_ppb = settlement
            .allowance
            .checked_add(specific_ppb)
            .ok_or("error_range")?;
        // The same ledger with each item's own bound (triangle inequality, exact sum).
        let mut exact = exact_ledger::Ledger::default();
        exact.push_exact("rotation_pool", settlement.allowance, exact_ledger::from_ppb(settlement.allowance));
        exact.push_exact("iqft_tail", tail_ppb, exact_ledger::from_2neg128(&certified));
        exact.push_exact("preparations", prep_ppb, exact_ledger::from_2neg128(&prep_error));
        exact.push_transforms(&receipt, transform_ppb)?;
        let loss_units60 = exact.total();
        let fits = self.budget.limit.map(|limit| {
            native_guards::error_fits(settlement.allowance, specific_ppb, limit).is_some()
        });
        if self.transforms.active() {
            refinement["scope"]=json!("selected Fourier and comparator terms before phase transformations; effective charges and final intervals are in ledger");
            refinement["open"] = json!([
                "changed-site operator, phase, inverse and workspace transfer",
                "initialization, error transfer and decoder proof for selected implementation"
            ]);
        }
        let mut output = json!({"dimensions":args,"Q":peak,"Q_live":live+u64::from(settlement.ancilla),
            "synthesis_ancilla":settlement.ancilla,"synthesis_half_open":[q,peak],"charges":settlement.charge.terms(),"price":settlement.evidence,
            "ledger":ledger,"refinement":refinement,
            "error":{"checked_iqft_units":certified.to_string(),"unit":"2^-128","iqft_ceiling_ppb":tail_ppb,
                "conditional_residual_ppb":settlement.allowance,"combined_ceiling_ppb":loss_ppb,
                "limit_ppb":self.budget.limit,"within_limit":fits,
                "scope":"additional synthesis and Fourier loss only; assumes residual site contracts and common reference, excludes algorithmic precision loss"}});
        output["error"]["exact"] = exact.evidence();
        if let Some(rp) = settlement.rotation_price {
            output["rotation_price"] = rp;
        }
        if self.plan.get("contract_version").is_some() {
            if self.plan.get("preparations").is_some() {
                output["error"]["checked_preparation_units"] = json!(prep_error.to_string());
                output["error"]["preparation_ceiling_ppb"] = json!(prep_ppb);
                output["error"]["preparation_premise"]=json!("same joint encoding and restoration on every ideal use; per-use faults are separate");
            }
            output["workspace"] = refinement::peaks(&ledger, live, settlement.ancilla)?;
            output["refinement"]["direction_scope"]=json!("required consumer labels; not proofs of emitted forward, controlled or adjoint operations");
            output["error"]["conditional_transform_ppb"] = json!(transform_ppb);
            output["error"]["scope"]=json!("conditional_residual_ppb includes only unresolved rotations; verified preparation ceilings, transform reservations and IQFT error are additive outside that pool. Algorithmic loss separate.");
            output["contracts"] = json!({"base_capacity":capacity,"reserve_claims":claims,
                "scope":"selected comparator owner maxima before static floors and additional transform windows",
                "transform_evidence":receipt,"logical_ledger":"calculated","whole_program_proof":"open",
                "pricing":settlement.evidence["kind"],"historical_eligibility":"not_inferred"});
            if let Some(pv) = output["contracts"]["transform_evidence"].get("provider").cloned() {
                output["contracts"]["provider"] = pv;
            }
        }
        Ok(Instance {
            output,
            charge: settlement.charge,
            peak: peak.into(),
            loss_ppb,
            loss_units60,
        })
    }

    /// Multi-register specialization over `ExponentSpec` (arbitrary `widths: [m_0..]`,
    /// coherent `⊗_j IQFT_{m_j}`, sequential 1-wire or participant-interleaved semiclassical readout).
    fn specialize_multi(
        &self,
        args: &Value,
        obj: &Object,
        h: Option<u32>,
    ) -> Result<Instance> {
        let n = bounded_width(&args["n"])?;
        let w = bounded_width(&args["work"])?;
        if n < 2 || w <= n || n + w + 4 > 1 << 20 {
            return Err("geometry");
        }
        if let Some(h) = h {
            if native_guards::dyadic_work(n, h) != Some(w) {
                return Err("precision_refinement");
            }
        }
        let spec = forshor_schema::parse_exponent_spec(obj, self.measured).map_err(|e| match e.as_str() {
            "conflicting_exponents" => "conflicting_exponents",
            "invalid_control_wires" => "invalid_control_wires",
            "noncausal_interleaving" => "noncausal_interleaving",
            "invalid_readout_mode" => "invalid_readout_mode",
            _ => "invalid_exponents",
        })?;
        // Verus kernel guards on multi-register causality & feedback invariants.
        let widths_u32: Vec<u32> = spec
            .widths
            .iter()
            .map(|&v| u32::try_from(v).map_err(|_| "invalid_exponents"))
            .collect::<Result<Vec<_>>>()?;
        let seq = spec.round_sequence(self.order == "descending");
        let regs_u32: Vec<u32> = seq.iter().map(|&(r, _)| r).collect();
        let bits_u32: Vec<u32> = seq.iter().map(|&(_, b)| b).collect();
        if !method_rules::verify_interleaved_schedule(&widths_u32, &regs_u32, &bits_u32, self.measured) {
            return Err("noncausal_interleaving");
        }
        self.transforms.check_multi_register(&spec)?;
        let tail = if self.measured {
            Tail::Feedback
        } else if self.direct.is_some() {
            Tail::External
        } else {
            Tail::Split
        };
        let mut ledger = self.transforms.assemble_multi(&self.roles, n, w, &spec, tail)?;
        let claims = if self.transforms.hrs() || self.transforms.uses_custom_multiplier() {
            ledger["evidence"]["reserve_claims"].clone()
        } else {
            contract::reserve_claims(&ledger)?
        };
        let capacity = ledger["reserve_need"].clone();
        let mut certified = Nat::zero();
        if let Some(program) = &self.direct {
            let parts = ledger["parts"].as_array_mut().ok_or("missing_parts")?;
            for (j, &m_j) in spec.widths.iter().enumerate() {
                let m32 = u32::try_from(m_j).map_err(|_| "invalid_exponents")?;
                let res = program.apply(m32)?;
                let role_key = if spec.num_registers() == 1 {
                    "exponent".to_string()
                } else {
                    format!("exponent_{j}")
                };
                let mut word_part = json!({"role": role_key, "count": 1, "base_T": res.t, "rotations": 0, "parity_iqft": res.evidence});
                if self.plan.get("contract_version").is_some() {
                    word_part["phase_extra"] = json!(0);
                }
                parts.push(word_part);
                certified += res.error;
            }
        }
        let mut refinement = if self.transforms.hrs() {
            transforms::validate_hrs_multi(&ledger, n, w, &spec, tail)?
        } else if let Some(mult) = self.transforms.multiplier() {
            transforms::validate_multiplier_topology(&ledger, mult, n, w, &spec)?
        } else {
            refinement::check_multi(&self.roles, n, w, &spec, self.order, tail, h, &ledger)?
        };
        if let Some(required) = ledger["fourier_effects"]["required_synthesis"].as_object() {
            for (role, method) in required {
                if role == "fourier_prep" {
                    continue;
                }
                let m_role = if role.starts_with("exponent_") {
                    self.budget.method("exponent")
                } else {
                    self.budget.method(role)
                };
                let declared = self.transforms.profile_rotations(role);
                if !self.preparations.contains(role) && method != m_role && declared != Some(m_role) {
                    return Err("fourier_synthesis_conflict");
                }
            }
        }
        let reservable = self.reservable(&certified)?;
        self.preparations.assign(&mut ledger, true)?;
        let (mut receipt, transform_ppb) =
            self.transforms
                .apply(&self.roles, &mut ledger, self.budget.pool(), reservable)?;
        self.preparations.assign(&mut ledger, false)?;
        if self.plan.get("preparations").is_some() && receipt.get("selective_kick").is_some() {
            receipt["selective_kick"]["inventory_scope"] = json!("historical RS eligibility screen only: pre-phase rotation inventory and isolated kick projection, not settled prices or preparation charges; use charges and price.role_prices");
        }
        if self.preparations.contains("fourier_prep") {
            for evidence in [
                &mut ledger["fourier_effects"],
                &mut receipt["fourier"]["details"],
            ] {
                evidence["required_synthesis"]["fourier_prep"] = json!("verified_words");
            }
        } else if ledger["fourier_effects"]["required_synthesis"]
            .get("fourier_prep")
            .is_some()
        {
            let fp_method = self.budget.method("fourier_prep");
            ledger["fourier_effects"]["required_synthesis"]["fourier_prep"] = json!(fp_method);
            if receipt["fourier"]["details"]["required_synthesis"].is_object() {
                receipt["fourier"]["details"]["required_synthesis"]["fourier_prep"] =
                    json!(fp_method);
            }
        }
        let q = ledger["Q_disjoint"].as_u64().ok_or("disjoint_allocation")?;
        let live = ledger["Q_live"].as_u64().ok_or("live_allocation")?;
        let parts = ledger["parts"].as_array().ok_or("missing_parts")?;
        let settlement = self.budget.settle(parts)?;
        let peak = q + u64::from(settlement.ancilla);
        let scale = Nat::one() << 128usize;
        let tail_ppb = ((&certified * 1_000_000_000u64 + &scale - 1u32) / &scale)
            .to_u64()
            .ok_or("error_range")?;
        let prep_error = self.preparations.error();
        let prep_ppb = small(&crate::certify::settle::ppb(&prep_error))?;
        let specific_ppb = tail_ppb
            .checked_add(transform_ppb)
            .and_then(|v| v.checked_add(prep_ppb))
            .ok_or("error_range")?;
        let loss_ppb = settlement
            .allowance
            .checked_add(specific_ppb)
            .ok_or("error_range")?;
        // The same ledger with each item's own bound (triangle inequality, exact sum).
        let mut exact = exact_ledger::Ledger::default();
        exact.push_exact("rotation_pool", settlement.allowance, exact_ledger::from_ppb(settlement.allowance));
        exact.push_exact("iqft_tail", tail_ppb, exact_ledger::from_2neg128(&certified));
        exact.push_exact("preparations", prep_ppb, exact_ledger::from_2neg128(&prep_error));
        exact.push_transforms(&receipt, transform_ppb)?;
        let loss_units60 = exact.total();
        let fits = self.budget.limit.map(|limit| {
            native_guards::error_fits(settlement.allowance, specific_ppb, limit).is_some()
        });
        if self.transforms.active() {
            refinement["scope"] = json!("selected Fourier and comparator terms before phase transformations; effective charges and final intervals are in ledger");
            refinement["open"] = json!([
                "changed-site operator, phase, inverse and workspace transfer",
                "initialization, error transfer and decoder proof for selected implementation"
            ]);
        }
        let mut output = json!({
            "dimensions": args,
            "exponent_spec": spec.to_manifest(),
            "Q": peak,
            "Q_live": live + u64::from(settlement.ancilla),
            "synthesis_ancilla": settlement.ancilla,
            "synthesis_half_open": [q, peak],
            "charges": settlement.charge.terms(),
            "price": settlement.evidence,
            "ledger": ledger,
            "refinement": refinement,
            "error": {
                "checked_iqft_units": certified.to_string(),
                "unit": "2^-128",
                "iqft_ceiling_ppb": tail_ppb,
                "conditional_residual_ppb": settlement.allowance,
                "combined_ceiling_ppb": loss_ppb,
                "limit_ppb": self.budget.limit,
                "within_limit": fits,
                "scope": "multi-register additional synthesis and Fourier loss only; algorithmic precision loss separate"
            }
        });
        output["error"]["exact"] = exact.evidence();
        if let Some(rp) = settlement.rotation_price {
            output["rotation_price"] = rp;
        }
        if self.plan.get("contract_version").is_some() {
            if self.plan.get("preparations").is_some() {
                output["error"]["checked_preparation_units"] = json!(prep_error.to_string());
                output["error"]["preparation_ceiling_ppb"] = json!(prep_ppb);
                output["error"]["preparation_premise"] = json!("same joint encoding and restoration on every ideal use; per-use faults are separate");
            }
            output["workspace"] = refinement::peaks(&ledger, live, settlement.ancilla)?;
            output["refinement"]["direction_scope"] = json!("required consumer labels; not proofs of emitted forward, controlled or adjoint operations");
            output["error"]["conditional_transform_ppb"] = json!(transform_ppb);
            output["error"]["scope"] = json!("conditional_residual_ppb includes only unresolved rotations; verified preparation ceilings, transform reservations and IQFT error are additive outside that pool. Algorithmic loss separate.");
            output["contracts"] = json!({
                "base_capacity": capacity,
                "reserve_claims": claims,
                "scope": "selected comparator owner maxima before static floors and additional transform windows",
                "transform_evidence": receipt,
                "logical_ledger": "calculated",
                "whole_program_proof": "open",
                "pricing": settlement.evidence["kind"],
                "historical_eligibility": "not_inferred"
            });
            if let Some(pv) = output["contracts"]["transform_evidence"].get("provider").cloned() {
                output["contracts"]["provider"] = pv;
            }
        }
        Ok(Instance {
            output,
            charge: settlement.charge,
            peak: peak.into(),
            loss_ppb,
            loss_units60,
        })
    }

    fn bind(&self, input: &Value) -> Result<(Value, bool)> {
        self.transforms.instance(input)?;
        let scenario = if input.get("bits").is_some() || input.get("modulus").is_some() {
            object(input, &["bits", "modulus", "h"])?;
            Some(Scenario::parse(input)?)
        } else {
            None
        };
        let dimensions = scenario
            .as_ref()
            .map_or(std::slice::from_ref(input), |s| s.dimensions.as_slice());
        let mut instances = Vec::new();
        let mut costs = Vec::new();
        let mut ceiling = 0;
        let mut exact_ceiling = Nat::zero();
        for args in dimensions {
            let result = self.specialize(args, input["h"].as_u64().map(|v| v as u32))?;
            ceiling = ceiling.max(result.loss_ppb);
            exact_ceiling = exact_ceiling.max(result.loss_units60.clone());
            costs.push((result.charge, result.peak));
            instances.push(result.output);
        }
        // Every board's delta is at most 1e-2, so the whole additional-loss
        // ledger (rotation pool, transforms, preparations, IQFT) must stay
        // strictly below delta/2 = 5,000,000 ppb, whatever `limit_ppb` says.
        // The test is on the exact ledger: each item's own bound, summed by
        // the triangle inequality (not the sum of whole-ppb ceilings).
        let fits = exact_ledger::strictly_below_half_delta(&exact_ceiling)
            && self
                .budget
                .limit
                .is_none_or(|limit| exact_ceiling <= exact_ledger::from_ppb(limit));
        let success = if fits && !self.transforms.active() {
            scenario
                .map(|s| s.with_event_loss(&costs, ceiling))
                .transpose()?
        } else {
            None
        };
        let mut item = json!({"input":input,"instances":instances,"additional_loss_ceiling_ppb":ceiling,
            "additional_loss_exact_units60":exact_ceiling.to_string(),
            "verified_factor_bound":success});
        if self.transforms.active() {
            item["success_scope"] =
                json!("withheld: no implementation-to-success transfer for transformed circuit");
        }
        Ok((item, fits))
    }
}

/// A `quotient-*` multiplier profile is a named design (Lean
/// `Shor.FullRunDesign`): the quotient_stream topology plus Fourier and
/// synthesis choices. Those choices are applied here so the profile is priced,
/// never a label. An explicit request field that contradicts the profile is
/// refused; one that agrees is kept. quotient_stream has no Step 4 product, so
/// a Step 4 transform beside it is refused up front.
fn apply_multiplier_profile(msg: &mut Object) -> Result<()> {
    let Some(mult) = msg.get("multiplier") else {
        return Ok(());
    };
    let spec = extended::MultiplierSpec::parse(mult)?;
    if spec.is_quotient_stream()
        && msg
            .get("transforms")
            .and_then(Value::as_object)
            .is_some_and(|t| t.values().any(|v| v.get("step4").is_some()))
    {
        return Err("quotient_has_no_step4");
    }
    let exact = json!({"backend": "ross_selinger", "target": "exact"});
    let catalytic = json!({"backend": "catalytic", "target": "approximate", "max_error": "25e-5"});
    let banded = json!({"backend": "ross_selinger", "target": "approximate", "max_error": "25e-5"});
    let (fourier, synthesis): (Vec<(&str, Value)>, Vec<(&str, &str)>) = match spec.profile.as_str() {
        "quotient-exact" => (vec![("data", exact.clone()), ("work", exact)], vec![]),
        "quotient-catalytic" => (vec![("data", catalytic.clone()), ("work", catalytic)], vec![]),
        "quotient-banded-data-catalytic-work" => (vec![("data", banded), ("work", catalytic)], vec![]),
        "quotient-fallback-data-catalytic-work" => {
            (vec![("data", banded), ("work", catalytic)], vec![("data", "fallback")])
        }
        "quotient-step2-fallback" => {
            (vec![("data", catalytic.clone()), ("work", catalytic)], vec![("step2", "fallback")])
        }
        _ => return Ok(()),
    };
    for (family, choice) in fourier {
        let f = msg
            .entry("fourier")
            .or_insert_with(|| json!({}))
            .as_object_mut()
            .ok_or("fourier")?;
        match f.get(family) {
            None => {
                f.insert(family.to_owned(), choice);
            }
            Some(given) if given == &choice => {}
            Some(_) => return Err("multiplier_profile_conflict"),
        }
    }
    for (site, method) in synthesis {
        let s = msg
            .entry("synthesis")
            .or_insert_with(|| json!({}))
            .as_object_mut()
            .ok_or("synthesis")?;
        match s.get(site).and_then(Value::as_str) {
            None => {
                s.insert(site.to_owned(), json!(method));
            }
            Some(given) if given == method => {}
            Some(_) => return Err("multiplier_profile_conflict"),
        }
    }
    Ok(())
}

pub fn evaluate(data: &Value, validator: &mut forshor_product::Session) -> Result<Value> {
    let msg = object(
        data,
        &[
            "board",
            "modules",
            "use",
            "readout",
            "power_order",
            "iqft",
            "synthesis",
            "pool_ppb",
            "shares_ppb",
            "limit_ppb",
            "sizes",
            "plan_sha256",
            "contract_version",
            "comparator",
            "multiplier",
            "mlowgate",
            "transforms",
            "fourier",
            "preparations",
            "primitive",
            "leaf",
            "provider",
            "disabled_providers",
            "composeSpec",
        ],
    )?;
    if let Some(value) = msg.get("contract_version") {
        contract::version(value)?;
    } else if msg.contains_key("comparator")
        || msg.contains_key("multiplier")
        || msg.contains_key("mlowgate")
        || msg.contains_key("preparations")
        || msg.contains_key("transforms")
        || msg.contains_key("fourier")
        || msg.contains_key("primitive")
        || msg.contains_key("leaf")
        || msg.contains_key("provider")
        || msg.contains_key("disabled_providers")
    {
        return Err("contract_version_required");
    }
    // A signed_product leaf is a per-module leaf choice (see `sign_module`),
    // never a saving subtracted from an already-priced bill.
    let leaf_spec = msg
        .get("leaf")
        .map(overlays::LeafSpec::parse)
        .transpose()?;
    let sign_all = matches!(leaf_spec, Some(overlays::LeafSpec::SignedProduct));
    let mut normalized = msg.clone();
    if sign_all {
        normalized.remove("leaf");
    }
    apply_multiplier_profile(&mut normalized)?;
    let program = Program::parse(&normalized, validator, sign_all)?;
    let mut spec = msg.clone();
    spec.remove("sizes");
    spec.remove("plan_sha256");
    if let Some(mods) = spec.get_mut("modules").and_then(Value::as_object_mut) {
        for m in mods.values_mut() {
            forshor_product::normalize_tree_in_value(m);
        }
    }
    let language = if msg.contains_key("contract_version") {
        "ForShor-Rust/component-v1"
    } else {
        "I1/compose-v1"
    };
    let id = digest(&bytes(&json!([language, spec, program.plan])));
    if let Some(expected) = msg.get("plan_sha256") {
        if expected != &json!(id) {
            return Err("plan_mismatch");
        }
    }
    let inputs = match msg.get("sizes") {
        None => &[][..],
        Some(Value::Array(items)) if !items.is_empty() && items.len() <= 16 => items.as_slice(),
        _ => return Err("composition_batch"),
    };
    let mut results = Vec::new();
    let mut derived: Option<u64> = None;
    for (index, input) in inputs.iter().enumerate() {
        let mut bound = program.bind(input);
        // With no declared `pool_ppb`, the rotation pool gives up what the
        // fixed reservations (transforms, preparations, IQFT, driver cuts)
        // take beyond delta/2, so the ledger fits instead of being refused.
        if let Ok((value, false)) = &bound {
            let ceiling = value["additional_loss_ceiling_ppb"].as_u64().unwrap_or(u64::MAX);
            // Only a ledger whose exact total misses delta/2 is re-fitted.
            let exact_fits = value["additional_loss_exact_units60"]
                .as_str()
                .and_then(|u| u.parse::<Nat>().ok())
                .is_some_and(|u| exact_ledger::strictly_below_half_delta(&u));
            if !msg.contains_key("pool_ppb")
                && !exact_fits
                && ceiling >= HALF_DELTA_PPB
                && ceiling < u64::MAX
            {
                let pool = HALF_DELTA_PPB
                    .checked_sub(ceiling - HALF_DELTA_PPB + 1)
                    .filter(|p| *p >= 1);
                if let Some(pool) = pool {
                    let mut retry = normalized.clone();
                    retry.insert("pool_ppb".into(), json!(pool));
                    let again = Program::parse(&retry, validator, sign_all)?;
                    bound = again.bind(input).map(|(mut v, ok)| {
                        v["derived_pool_ppb"] = json!(pool);
                        (v, ok)
                    });
                    derived = Some(pool);
                }
            }
        }
        match bound {
            Ok((mut value, true)) => {
                // The binary prices any size; only these are the Order
                // Finding board's instance (A7). A publisher ranks a result on
                // that board only when this is true.
                value["order_finding_board"] = json!(input["n"] == 2048
                    && input["work"] == 2347
                    && input["rounds"] == 4096);
                value["geometry_instance"] = json!(crate::geometry_cli::size_is_instance(input));
                attach_ws2_compose_metadata(&mut value, &program, msg, sign_all)?;
                results.push(value)
            }
            Ok((value, false)) => {
                // The same ledger comparison refused it; when a fixed seed's deterministic
                // rounding is in the ledger, the refusal names that bound.
                if let Some(rounding) = fixed_seed_rounding(&value, msg.contains_key("pool_ppb")) {
                    let ceiling = &value["additional_loss_ceiling_ppb"];
                    let detail = fixed_seed_detail(ceiling, &rounding);
                    let mut reply = if msg.contains_key("contract_version") {
                        contract::decision("seed_not_fresh")
                    } else {
                        json!({"ok":false,"state":"refused","reason":"seed_not_fresh"})
                    };
                    reply["stage"] = json!("budget");
                    reply["index"] = json!(index);
                    reply["required_ppb"] = ceiling.clone();
                    reply["plan_sha256"] = json!(id);
                    reply["detail"] = json!(detail);
                    return Ok(reply);
                }
                if msg.contains_key("contract_version") {
                    let mut reply = contract::decision("error_limit");
                    reply["stage"] = json!("budget");
                    reply["index"] = json!(index);
                    reply["required_ppb"] = value["additional_loss_ceiling_ppb"].clone();
                    reply["plan_sha256"] = json!(id);
                    reply["detail"] = json!(budget_detail(&value["additional_loss_ceiling_ppb"]));
                    return Ok(reply);
                }
                return Ok(
                    json!({"ok":false,"state":"refused","stage":"budget","reason":"error_limit",
                "index":index,"required_ppb":value["additional_loss_ceiling_ppb"],"plan_sha256":id,
                "detail":budget_detail(&value["additional_loss_ceiling_ppb"])}),
                );
            }
            Err(reason) => {
                if msg.contains_key("contract_version") {
                    let mut reply = contract::decision(reason);
                    reply["index"] = json!(index);
                    reply["plan_sha256"] = json!(id);
                    return Ok(reply);
                }
                // A spent census budget is a limit, as in the versioned reply.
                let state = if reason == "census_budget_exceeded" { "resource_limit" } else { "refused" };
                return Ok(
                    json!({"ok":false,"state":state,"stage":"composition","reason":reason,"index":index,"plan_sha256":id}),
                );
            }
        }
    }
    Ok(
        json!({"ok":true,"state":if inputs.is_empty(){"composition_plan"}else{"composition_evaluation"},
        "qualified":false,"hosted_verdict":false,"board":"compose","binding":data,"binding_sha256":digest(&bytes(data)),
        "plan":program.plan,"plan_sha256":id,"evaluations":results,
        "derived_pool_ppb":derived}),
    )
}

/// Post-pricing checks and metadata for lifted compose options:
/// - `node_options` when an ancilla-free module declares `tap_merge`/`u4_merge`;
/// - `refinement` on the evaluation object for `split_step_compare`;
/// - `composeSpec.ancillaFree` with typed census site kinds on lifted AF designs,
///   and `ancilla_free_census_mismatch` verification when `composeSpec` is supplied
///   or when an AF product site disagrees with its ledger.
fn attach_ws2_compose_metadata(
    value: &mut Value,
    program: &Program,
    msg: &Object,
    sign_all: bool,
) -> Result<()> {
    let any_tap_merge = program
        .roles
        .as_object()
        .is_some_and(|m| {
            m.values().any(|v| {
                v.get("tap_merge") == Some(&Value::Bool(true))
                    || v.get("u4_merge") == Some(&Value::Bool(true))
            })
        });
    let any_shave = program
        .roles
        .as_object()
        .is_some_and(|m| m.values().any(|v| v.get("overflow").and_then(Value::as_str) == Some("shave")));
    let is_split = program
        .transforms
        .multiplier()
        .is_some_and(|m| !m.is_reference() && !m.is_quotient_stream());
    let is_quotient = program
        .transforms
        .multiplier()
        .is_some_and(extended::MultiplierSpec::is_quotient_stream);
    let is_quotient_profile = program
        .transforms
        .multiplier()
        .is_some_and(|m| m.is_quotient_stream() && m.profile != "quotient_stream");
    let has_lifted_af_option = sign_all
        || any_tap_merge
        || msg.contains_key("comparator")
        || msg.contains_key("transforms")
        || is_quotient
        || is_split
        || msg.contains_key("composeSpec")
        || program.roles.as_object().is_some_and(|m| {
            m.values()
                .any(|v| v.get("overflow") == Some(&json!("shave")) && v.get("leaf_method").is_some())
        });

    if is_split {
        if let Some(refinement) = value["instances"]
            .get(0)
            .and_then(|inst| inst.get("refinement"))
            .cloned()
        {
            value["refinement"] = refinement;
        }
    }

    let mut first_af_sites: Option<Vec<Value>> = None;
    if let Some(instances) = value["instances"].as_array_mut() {
        for inst in instances.iter_mut() {
            if any_tap_merge {
                inst["node_options"] = json!({
                    "tap_merge": true,
                    "cnot_taps": false,
                    "external_borrow": false,
                    "kick_form": "none"
                });
            }
            if any_shave {
                let parts = inst["ledger"]["parts"]
                    .as_array()
                    .ok_or("ancilla_free_census_mismatch")?;
                let mut sum_base = Nat::zero();
                let mut sum_rot = Nat::zero();
                let mut af_sites = Vec::with_capacity(parts.len());
                for part in parts {
                    let role = part["role"].as_str().ok_or("ancilla_free_census_mismatch")?;
                    let count = part["count"].as_u64().ok_or("ancilla_free_census_mismatch")?;
                    let bt: Nat = part["base_T"]
                        .as_str()
                        .and_then(|s| s.parse().ok())
                        .ok_or("ancilla_free_census_mismatch")?;
                    let rt: Nat = part["rotations"]
                        .as_str()
                        .and_then(|s| s.parse().ok())
                        .ok_or("ancilla_free_census_mismatch")?;
                    let pbt: Nat = part["per_call"]["base_T"]
                        .as_str()
                        .and_then(|s| s.parse().ok())
                        .ok_or("ancilla_free_census_mismatch")?;
                    let prt: Nat = part["per_call"]["rotations"]
                        .as_str()
                        .and_then(|s| s.parse().ok())
                        .ok_or("ancilla_free_census_mismatch")?;
                    if &pbt * count != bt || &prt * count != rt {
                        return Err("ancilla_free_census_mismatch");
                    }
                    sum_base += &bt;
                    sum_rot += &rt;
                    let r = &part["reference"];
                    let kernel = r["kernel"].as_str().unwrap_or("");
                    if matches!(role, "step1" | "step2" | "step4" | "step5")
                        && program.roles[role]["overflow"] == "shave"
                    {
                        if !matches!(kernel, "internal_borrow" | "hrs_p4ab") {
                            return Err("ancilla_free_census_mismatch");
                        }
                    }
                    let kind = if r["leaf_method"] == "signed" {
                        "signed_shell"
                    } else if kernel == "quotient_stream_w1" {
                        if is_quotient_profile {
                            "quotient_profile"
                        } else {
                            "quotient_stream_w1"
                        }
                    } else if kernel == "quotient_stream_eliminated" {
                        "quotient_stream_eliminated"
                    } else if msg.contains_key("comparator")
                        && matches!(role, "scratch" | "own" | "step4")
                    {
                        "hrs_pp"
                    } else if r["overlay"] == "catalytic"
                        || role == "catalyst"
                        || kernel == "phase_gradient_prep"
                    {
                        "catalytic_part"
                    } else if r["overlay"] == "selective_kick" || role == "preparation" {
                        "kick_b2r"
                    } else {
                        "internal_borrow"
                    };
                    af_sites.push(json!({
                        "role": role,
                        "kind": kind,
                        "count": count,
                        "base_T": part["base_T"],
                        "rotations": part["rotations"],
                        "per_call": part["per_call"]
                    }));
                }
                let expected_base: Nat = inst["charges"]["base_T"]
                    .as_str()
                    .and_then(|s| s.parse().ok())
                    .ok_or("ancilla_free_census_mismatch")?;
                let expected_rot: Nat = inst["charges"]["rotations"]
                    .as_str()
                    .and_then(|s| s.parse().ok())
                    .ok_or("ancilla_free_census_mismatch")?;
                if sum_base != expected_base || sum_rot != expected_rot {
                    return Err("ancilla_free_census_mismatch");
                }
                if let Some(declared_af) = msg.get("composeSpec").and_then(|cs| cs.get("ancillaFree")) {
                    let Some(arr) = declared_af.as_array() else {
                        return Err("ancilla_free_census_mismatch");
                    };
                    if arr.len() != af_sites.len() {
                        return Err("ancilla_free_census_mismatch");
                    }
                    for (got, want) in af_sites.iter().zip(arr.iter()) {
                        if got["role"] != want["role"]
                            || got["kind"] != want["kind"]
                            || got["base_T"] != want["base_T"]
                            || got["rotations"] != want["rotations"]
                        {
                            return Err("ancilla_free_census_mismatch");
                        }
                    }
                }
                if first_af_sites.is_none() {
                    first_af_sites = Some(af_sites);
                }
            }
        }
    }
    if has_lifted_af_option {
        if let Some(af_sites) = first_af_sites {
            value["composeSpec"] = json!({"ancillaFree": af_sites});
        }
    }
    Ok(())
}

/// The participant-facing refusal sentence; `required_ppb=<n>` is machine-readable.
fn budget_detail(ceiling: &Value) -> String {
    format!(
        "The design's additional-loss ledger (rotation pool, Fourier and catalytic reservations, \
         preparations and IQFT) totals {ceiling} ppb, not strictly below delta/2; lower pool_ppb or a \
         max_error so the ledger fits (required_ppb={ceiling})."
    )
}

/// The rounding evidence of a fixed-seed mixed-rounding leaf in `value`'s instances, when that
/// seed is what keeps the ledger from fitting: with the leaf's fresh-draw (quadratic) item in
/// place of its deterministic one, the same exact comparison would accept the instance's total.
/// When the design declared no `pool_ppb` the rotation pool is re-fitted (down to 1 ppb), so it
/// is counted at that floor.
fn fixed_seed_rounding(value: &Value, pool_declared: bool) -> Option<Value> {
    let units = |v: &Value| v.as_str().and_then(|s| s.parse::<Nat>().ok());
    value["instances"].as_array()?.iter().find_map(|inst| {
        let ev = &inst["contracts"]["transform_evidence"]["primitive_leaf"];
        if ev["seed_policy"] != "fixed" || ev["mixed_rounding"] != true {
            return None;
        }
        let exact = &inst["error"]["exact"];
        let mut total = Nat::zero();
        for item in exact["items"].as_array()? {
            total += units(&item["units"])?;
        }
        let det = units(&ev["rounding_units60"])?;
        if !pool_declared {
            let pool = exact["items"]
                .as_array()?
                .iter()
                .find(|i| i["item"] == "rotation_pool")
                .and_then(|i| units(&i["units"]))
                .unwrap_or_default();
            total = (pool <= total).then(|| &total - &pool)? + exact_ledger::from_ppb(1);
        }
        let sites = units(&ev["sites"])?;
        let b = ev["catalyst_bits"].as_u64()?;
        let (n, d) = forshor_schema::rounding_bound_per_site(
            &forshor_schema::SeedPolicy::FreshPerSiteShot,
            true,
            b,
        );
        let fresh = (n * sites * Nat::from(10u32).pow(60) + &d - 1u32) / &d;
        let with_fresh = (det <= total).then(|| &total - &det)? + fresh;
        exact_ledger::strictly_below_half_delta(&with_fresh).then(|| ev.clone())
    })
}

/// The participant-facing refusal sentence for a fixed seed whose deterministic total misses
/// the pool; `required_ppb=<n>` is machine-readable.
fn fixed_seed_detail(ceiling: &Value, leaf: &Value) -> String {
    format!(
        "A fixed seed is priced at its deterministic bound: the leaf's rounding over {} sites is \
         {} x 10^-60 ({} ppb, linear pi/2^b per site), and the additional-loss ledger totals \
         {ceiling} ppb, not strictly below the pool delta/2 = {HALF_DELTA_PPB} ppb. Use fresh \
         per-site draws or more catalyst bits (required_ppb={ceiling}).",
        leaf["sites"].as_str().unwrap_or("?"),
        leaf["rounding_units60"].as_str().unwrap_or("?"),
        leaf["rounding_ppb_ceil"],
    )
}

/// delta/2 for the largest board delta (1e-2), in parts per billion.
const HALF_DELTA_PPB: u64 = 5_000_000;

#[cfg(test)]
mod slot3_tests {
    use super::*;

    fn pp_k2_module(overflow: &str) -> Value {
        json!({
            "mode": "PhaseProduct",
            "overflow": overflow,
            "bands": [{
                "k": 2,
                "threshold": 8,
                "points": [[false, 0], [false, -1], [false, 1]],
                "ops": [
                    [4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0],
                    [2, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 0], [4, 0],
                    [3, 0, 1, 1, 0]
                ]
            }]
        })
    }

    #[test]
    fn quotient_stream_all_profiles_grow_shave_and_controls() {
        let mut session = forshor_product::Session::default();
        let ref_req = json!({
            "board": "compose",
            "contract_version": 1,
            "modules": {"m": pp_k2_module("grow")},
            "use": {"default": "m"},
            "readout": "coherent",
            "sizes": [{"n": 16, "work": 24, "rounds": 8}]
        });
        let ref_out = evaluate(&ref_req, &mut session).expect("reference compose");
        assert_eq!(ref_out["ok"], true);
        let ref_q = ref_out["evaluations"][0]["instances"][0]["Q"].as_u64().unwrap();

        let profiles = [
            "quotient_stream",
            "quotient-exact",
            "quotient-catalytic",
            "quotient-banded-data-catalytic-work",
            "quotient-fallback-data-catalytic-work",
            "quotient-step2-fallback",
        ];
        for prof in profiles {
            for overflow in ["grow", "shave"] {
                for readout in ["coherent", "semiclassical"] {
                    let req = json!({
                        "board": "compose",
                        "contract_version": 1,
                        "multiplier": prof,
                        "modules": {"m": pp_k2_module(overflow)},
                        "use": {"default": "m"},
                        "readout": readout,
                        "sizes": [{"n": 16, "work": 24, "rounds": 8}]
                    });
                    let out = evaluate(&req, &mut session)
                        .unwrap_or_else(|e| panic!("quotient_stream failed for {prof}/{overflow}/{readout}: {e}"));
                    assert_eq!(out["ok"], true);
                    let inst = &out["evaluations"][0]["instances"][0];
                    assert_eq!(inst["ledger"]["scratch"], 0);
                    assert_eq!(inst["ledger"]["evidence"]["scratch_eliminated"], true);
                    assert_eq!(inst["refinement"]["topology"], "quotient_stream");
                    if overflow == "grow" && readout == "coherent" {
                        let q_qs = inst["Q"].as_u64().unwrap();
                        assert!(q_qs < ref_q, "quotient_stream ({q_qs}) must save qubits vs reference ({ref_q})");
                    }
                }
            }
        }

        // Steps 3 + 4 are the verified W1 lowering: no Step-4 product pair, `own` = 4 (step3UB + step4UB) T per round
        // with clean peak 2 + indexWidth(w), at a small size and at the board's n = 2048, w = 2347.
        for (n, w, rounds) in [(16u64, 24u64, 8u64), (2048, 2347, 4096)] {
            let req = json!({
                "board": "compose", "contract_version": 1, "multiplier": "quotient_stream",
                "modules": {"m": pp_k2_module("grow")}, "use": {"default": "m"}, "readout": "semiclassical",
                "sizes": [{"n": n, "work": w, "rounds": rounds}]
            });
            let out = evaluate(&req, &mut session).expect("quotient_stream W1");
            let parts = out["evaluations"][0]["instances"][0]["ledger"]["parts"].as_array().unwrap().clone();
            assert!(parts.iter().all(|p| p["role"] != "step4"), "a quotient stream has no Step-4 product pair");
            let own = parts.iter().find(|p| p["role"] == "own").unwrap();
            let c = native_assembly::quotient_census::round(n, w).unwrap();
            assert_eq!(own["per_call"]["base_T"], json!(c.t.to_string()));
            assert_eq!(own["phase_extra"], json!(c.clean_peak));
            assert_eq!(own["reference"]["kernel"], "quotient_stream_w1");
            if n == 2048 {
                assert_eq!(own["per_call"]["base_T"], "3347675716");
                assert_eq!(own["phase_extra"], 14);
                assert_eq!(own["count"], json!(rounds));
            }
        }

        // Negative control: HRS comparator + quotient_stream refused.
        let hrs_conflict = json!({
            "board": "compose",
            "contract_version": 1,
            "comparator": {"kind": "hrs", "step3": "borrowed_helper"},
            "multiplier": "quotient_stream",
            "modules": {"m": "leaf"},
            "use": {"default": "m"}
        });
        assert_eq!(
            evaluate(&hrs_conflict, &mut session).unwrap_err(),
            "comparator_multiplier_conflict"
        );

        // Negative control: quotient_stream + fourier.scratch refused!
        let scratch_fourier = json!({
            "board": "compose",
            "contract_version": 1,
            "multiplier": "quotient-exact",
            "fourier": {"scratch": {"choice": "exact"}},
            "modules": {"m": "leaf"},
            "use": {"default": "m"}
        });
        assert_eq!(
            evaluate(&scratch_fourier, &mut session).unwrap_err(),
            "quotient_has_no_scratch"
        );
    }

    #[test]
    fn split_step_compare_all_profiles_grow_shave_and_controls() {
        let mut session = forshor_product::Session::default();
        for prof in ["split_step_compare", "split-step4-kicks", "split-step2-fallback-step4-kicks"] {
            for overflow in ["grow", "shave"] {
                for readout in ["coherent", "semiclassical"] {
                    let req = json!({
                        "board": "compose",
                        "contract_version": 1,
                        "multiplier": {"topology": "split_step_compare", "profile": prof},
                        "modules": {"m": pp_k2_module(overflow)},
                        "use": {"default": "m"},
                        "readout": readout,
                        "sizes": [{"n": 16, "work": 24, "rounds": 8}]
                    });
                    let out = evaluate(&req, &mut session)
                        .unwrap_or_else(|e| panic!("split_step_compare failed for {prof}/{overflow}/{readout}: {e}"));
                    assert_eq!(out["ok"], true);
                    let inst = &out["evaluations"][0]["instances"][0];
                    assert_eq!(inst["refinement"]["topology"], "split_step_compare");
                    assert_eq!(inst["ledger"]["scratch"], 16 + 24 + 3);
                }
            }
        }

        // Negative control: HRS comparator + split_step_compare refused.
        let bad = json!({
            "board": "compose",
            "contract_version": 1,
            "comparator": {"kind": "hrs", "step3": "borrowed_helper"},
            "multiplier": "split-step4-kicks",
            "modules": {"m": "leaf"},
            "use": {"default": "m"}
        });
        assert_eq!(
            evaluate(&bad, &mut session).unwrap_err(),
            "comparator_multiplier_conflict"
        );
    }

    fn hwp_request(comparator: Option<&str>, measured: bool, readout: &str) -> Value {
        let mut req = json!({
            "board": "compose",
            "contract_version": 1,
            "leaf": {"form": "hwp", "r_cap": 8, "measured_uncompute": measured},
            "modules": {"m": "leaf"},
            "use": {"default": "m"},
            "readout": readout,
            "sizes": [{"n": 16, "work": 24, "rounds": 8}]
        });
        if let Some(kind) = comparator {
            req["comparator"] = json!({"kind": kind});
        }
        req
    }

    #[test]
    fn hwp_measured_controlled_subsite_in_uncontrolled_part_refused() {
        // The HRS comparator folds scratch sub-sites whose evidence carries `controlled = true` into an
        // uncontrolled part; a measured uncompute on them is measurement under coherent control.
        let mut session = forshor_product::Session::default();
        let out = evaluate(&hwp_request(Some("hrs"), true, "semiclassical"), &mut session).expect("refusal envelope");
        assert_eq!(out["ok"], false);
        assert_eq!(out["reason"], "measure_under_control");
    }

    /// The same hwp leaf and sites as the refused measured request, with `measured_uncompute = false` (the
    /// coherent uncompute), under the semiclassical readout: it prices, and the whole reply equals v1.1.0's apart
    /// from `edition` and the additive `detail` / `refusal_object`. v1.1.0 never prices a measured hwp leaf, so
    /// there is no measured price to compare. Set `FORSHOR_V110_BIN` to the v1.1.0 binary; without it the test
    /// is skipped.
    #[test]
    fn hwp_unmeasured_same_site_semiclassical_priced_as_v110() {
        let Some(bin) = std::env::var_os("FORSHOR_V110_BIN") else {
            eprintln!("skipped: set FORSHOR_V110_BIN to the v1.1.0 forshor binary");
            return;
        };
        let mut session = forshor_product::Session::default();
        let req = hwp_request(Some("hrs"), false, "semiclassical");
        let mut now = evaluate(&req, &mut session).expect("priced");
        assert_eq!(now["ok"], true);
        let mut child = std::process::Command::new(&bin)
            .arg("--clean")
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .expect("spawn v1.1.0");
        std::io::Write::write_all(&mut child.stdin.take().unwrap(), req.to_string().as_bytes()).unwrap();
        let out = child.wait_with_output().unwrap();
        let mut old: Value = serde_json::from_slice(&out.stdout).expect("v1.1.0 reply");
        assert_eq!(old["ok"], true);
        for v in [&mut now, &mut old] {
            let o = v.as_object_mut().unwrap();
            for k in ["edition", "detail", "refusal_object"] {
                o.remove(k);
            }
        }
        assert_eq!(serde_json::to_string(&now).unwrap(), serde_json::to_string(&old).unwrap());
    }

    #[test]
    fn load_free_ctrl_phase_fix_is_s_zero_t() {
        // The load-free kickback site, built with its measured temporary ANDs, leaves an
        // exact global phase under control (independent statevector check in
        // tools/qualtran_fit/test_load_free_phase.py, b = 4..8): the receipt says so, carries
        // no phase fix, and the fix gate if one were ever proved is S = diag(1, i) at 0 T.
        let mut session = forshor_product::Session::default();
        for leaf in [
            json!({"form": "load_free_leaf_p", "catalyst_bits": 32, "mixed_rounding": true, "fresh_rng": true}),
            json!({"form": "load_free_leaf_p", "catalyst_bits": 32, "mixed_rounding": true, "fresh_rng": true,
                   "rng_stream_id": "sha256:fresh-stream-001"}),
            json!({"form": "load_free_leaf_p", "catalyst_bits": 32, "mixed_rounding": false, "fresh_rng": true}),
        ] {
            let req = json!({
                "board": "compose",
                "contract_version": 1,
                "leaf": leaf,
                "modules": {"m": "leaf"},
                "use": {"default": "m"},
                "readout": "semiclassical",
                "sizes": [{"n": 16, "work": 24, "rounds": 8}]
            });
            let out = evaluate(&req, &mut session).expect("load_free_leaf_p");
            assert_eq!(out["ok"], true, "{out}");
            let ev = &out["evaluations"][0]["instances"][0]["contracts"]["transform_evidence"]["primitive_leaf"];
            // the compose design's modular steps are controlled, so the key is reported
            assert_eq!(ev["global_phase"], "exact");
            assert!(ev.get("phase_fix").is_none(), "no -i proved, so no phase fix: {ev}");
            // 0 extra T: the phase charge is exactly sites x t_per_site.
            let sites: u128 = ev["sites"].as_str().unwrap().parse().unwrap();
            let per: u128 = ev["t_per_site"].as_u64().unwrap().into();
            assert_eq!(ev["phase_T"].as_str().unwrap().parse::<u128>().unwrap(), sites * per);
        }
    }

    #[test]
    fn hwp_and_load_free_leaf_p_positive_and_negative_controls() {
        let mut session = forshor_product::Session::default();
        // Exact weight-reduction check:
        // m=8 single diag group of 8 => 8 - popcount(8) = 7 Toffolis, floor(log2 8) + 1 = 4 rotations.
        let (ands, tof, rots, sc) = overlays::hwp_leaf_cost(4, 4, None);
        assert_eq!(ands, 16);
        assert!(tof > 0 && rots > 0 && sc >= 4);

        // Positive HWP leaf (coherent uncompute)
        let hwp_ok = json!({
            "board": "compose",
            "contract_version": 1,
            "leaf": {"form": "hwp", "r_cap": 8, "measured_uncompute": false},
            "modules": {"m": "leaf"},
            "use": {"default": "m"},
            "readout": "semiclassical",
            "sizes": [{"n": 16, "work": 24, "rounds": 8}]
        });
        let out_hwp = evaluate(&hwp_ok, &mut session).expect("hwp coherent leaf");
        assert_eq!(out_hwp["ok"], true);
        let inst_hwp = &out_hwp["evaluations"][0]["instances"][0];
        assert_eq!(
            inst_hwp["contracts"]["transform_evidence"]["primitive_leaf"]["kind"],
            "hwp_leaf"
        );

        // Negative control: measured_uncompute on controlled step1/step5 refused.
        let hwp_bad = json!({
            "board": "compose",
            "contract_version": 1,
            "leaf": {"form": "hwp", "r_cap": 8, "measured_uncompute": true},
            "modules": {"m": "leaf"},
            "use": {"default": "m"},
            "readout": "semiclassical",
            "sizes": [{"n": 16, "work": 24, "rounds": 8}]
        });
        let out_hwp_bad = evaluate(&hwp_bad, &mut session).expect("refusal envelope");
        assert_eq!(out_hwp_bad["ok"], false);
        assert_eq!(out_hwp_bad["reason"], "measure_under_control");

        // Positive LoadFreeLeafP (mixed_rounding + fresh_rng=true without rng_stream_id -> honest MODEL)
        let lf_ok = json!({
            "board": "compose",
            "contract_version": 1,
            "leaf": {"form": "load_free_leaf_p", "catalyst_bits": 32, "mixed_rounding": true, "fresh_rng": true},
            "modules": {"m": "leaf"},
            "use": {"default": "m"},
            "readout": "semiclassical",
            "sizes": [{"n": 16, "work": 24, "rounds": 8}]
        });
        let out_lf = evaluate(&lf_ok, &mut session).expect("load_free_leaf_p");
        assert_eq!(out_lf["ok"], true);
        let inst_lf = &out_lf["evaluations"][0]["instances"][0];
        let lf_ev = &inst_lf["contracts"]["transform_evidence"]["primitive_leaf"];
        assert_eq!(lf_ev["kind"], "load_free_leaf_p");
        assert_eq!(lf_ev["loaded_ancillas_eliminated"], 63);
        assert_eq!(lf_ev["preparation_owner"], "load_free_prep");
        assert_eq!(lf_ev["t_per_site"], 128);
        assert_eq!(lf_ev["t_per_site"], tariffs::load_free_site(32, true).unwrap().1);
        assert_eq!(lf_ev["cost_basis"], "MODEL");

        // An rng_stream_id alone is not a committed transcript: the basis stays MODEL.
        let lf_bound = json!({
            "board": "compose",
            "contract_version": 1,
            "leaf": {"form": "load_free_leaf_p", "catalyst_bits": 32, "mixed_rounding": true, "fresh_rng": true, "rng_stream_id": "sha256:fresh-stream-001"},
            "modules": {"m": "leaf"},
            "use": {"default": "m"},
            "readout": "semiclassical",
            "sizes": [{"n": 16, "work": 24, "rounds": 8}]
        });
        let out_lf_b = evaluate(&lf_bound, &mut session).expect("load_free_leaf_p bound");
        assert_eq!(out_lf_b["ok"], true);
        let lf_ev_b = &out_lf_b["evaluations"][0]["instances"][0]["contracts"]["transform_evidence"]["primitive_leaf"];
        assert_eq!(lf_ev_b["cost_basis"], "MODEL");
        assert_eq!(lf_ev_b["rng_stream_id"], "sha256:fresh-stream-001");

        // A fixed seed is priced at its deterministic bound and earns BOUND.
        let fixed_seed = json!({"kind": "fixed", "commitment": "ab".repeat(32)});
        let lf_fixed = json!({
            "board": "compose",
            "contract_version": 1,
            "leaf": {"form": "load_free_leaf_p", "catalyst_bits": 32, "mixed_rounding": true, "seed_policy": fixed_seed},
            "modules": {"m": "leaf"},
            "use": {"default": "m"},
            "readout": "semiclassical",
            "sizes": [{"n": 16, "work": 24, "rounds": 8}]
        });
        let out_fixed = evaluate(&lf_fixed, &mut session).expect("fixed seed");
        assert_eq!(out_fixed["ok"], true);
        let fixed_ev = &out_fixed["evaluations"][0]["instances"][0]["contracts"]["transform_evidence"]["primitive_leaf"];
        assert_eq!(fixed_ev["cost_basis"], "BOUND");
        assert_eq!(fixed_ev["seed_policy"], "fixed");

        // fixed_seed_over_pool_refused: at b = 12 the fresh quadratic item fits delta/2 and the
        // deterministic one does not; the ledger's own comparison refuses it as seed_not_fresh.
        let at_b = |b: u64, policy: Option<Value>| {
            let mut l = json!({"form": "load_free_leaf_p", "catalyst_bits": b, "mixed_rounding": true});
            match policy {
                Some(p) => l["seed_policy"] = p,
                None => l["fresh_rng"] = json!(true),
            }
            json!({"board": "compose", "contract_version": 1, "leaf": l, "modules": {"m": "leaf"},
                   "use": {"default": "m"}, "readout": "semiclassical",
                   "sizes": [{"n": 16, "work": 24, "rounds": 8}]})
        };
        assert_eq!(evaluate(&at_b(12, None), &mut session).expect("fresh b=12")["ok"], true);
        let over = evaluate(&at_b(12, Some(fixed_seed.clone())), &mut session).expect("refusal envelope");
        assert_eq!(over["ok"], false);
        assert_eq!(over["reason"], "seed_not_fresh");
        assert_eq!(over["stage"], "budget");
        let detail = over["detail"].as_str().unwrap();
        assert!(detail.contains("deterministic"), "{detail}");
        assert!(detail.contains("5000000 ppb"), "{detail}");
        // A refusal the seed did not cause keeps its own reason: a declared pool of delta/2 is
        // over with fresh draws too.
        let mut whole_pool = at_b(32, Some(fixed_seed.clone()));
        whole_pool["pool_ppb"] = json!(5_000_000);
        let other = evaluate(&whole_pool, &mut session).expect("refusal envelope");
        assert_eq!(other["ok"], false);
        assert_eq!(other["reason"], "error_limit");

        // Hwp with measured_uncompute=true on HRS comparator (folded scratch with controlled sub-sites) MUST refuse.
        let hwp_hrs_bad = json!({
            "board": "compose",
            "contract_version": 1,
            "comparator": {"kind": "hrs"},
            "leaf": {"form": "hwp", "r_cap": 8, "measured_uncompute": true},
            "modules": {"m": "leaf"},
            "use": {"default": "m"},
            "readout": "semiclassical",
            "sizes": [{"n": 16, "work": 24, "rounds": 8}]
        });
        let out_hwp_hrs_bad = evaluate(&hwp_hrs_bad, &mut session).expect("hrs hwp refusal envelope");
        assert_eq!(out_hwp_hrs_bad["ok"], false);
        assert_eq!(out_hwp_hrs_bad["reason"], "measure_under_control");

        // Negative control: mixed_rounding=true && fresh_rng=false refused as seed_not_fresh.
        let lf_bad = json!({
            "board": "compose",
            "contract_version": 1,
            "leaf": {"form": "load_free_leaf_p", "catalyst_bits": 32, "mixed_rounding": true, "fresh_rng": false},
            "modules": {"m": "leaf"},
            "use": {"default": "m"}
        });
        assert_eq!(evaluate(&lf_bad, &mut session).unwrap_err(), "seed_not_fresh");
    }

    #[test]
    fn mlowgate_overlay_through_compose_evaluate() {
        let mut session = forshor_product::Session::default();
        let mlg_doc = json!({
            "schema": mlowgate::MLOWGATE_SCHEMA,
            "bit_order": mlowgate::BIT_ORDER,
            "angle_unit": mlowgate::ANGLE_UNIT,
            "record": mlowgate::RECORD_TEXT,
            "ff_angle_rule": mlowgate::FF_ANGLE_RULE_TEXT,
            "num_measurements": 1,
            "meta": {"control": 0, "rounds": 1},
            "circuit": {
                "op": "seq",
                "body": [
                    {"op": "H", "q": 0},
                    {"op": "Toffoli", "c1": 0, "c2": 1, "target": 2},
                    {"op": "ffPhase", "q": 0, "j": 0},
                    {"op": "H", "q": 0},
                    {"op": "measureReset", "q": 0}
                ]
            }
        });
        let req = json!({
            "board": "compose",
            "contract_version": 1,
            "mlowgate": mlg_doc,
            "modules": {"m": "leaf"},
            "use": {"default": "m"}
        });
        let out = evaluate(&req, &mut session).expect("compose with mlowgate");
        assert_eq!(out["ok"], true);
        assert_eq!(out["plan"]["mlowgate_import"]["schema"], "forshor.mlowgate/v1");
        assert_eq!(out["plan"]["mlowgate_import"]["resources"]["t_base"], "4");

        // Negative control: non-causal ffPhase rejected through compose!
        let mut bad = req.clone();
        bad["mlowgate"]["circuit"]["body"][2]["j"] = json!(1);
        assert_eq!(
            evaluate(&bad, &mut session).unwrap_err(),
            "mlowgate_noncausal_ffphase"
        );
    }
}
