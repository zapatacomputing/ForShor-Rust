mod check;
mod standard;

use crate::json::{object, Result};
use crate::{bytes, digest};
use check::Contract;
use serde_json::{json, Value};

struct Block {
    spec: Value,
    contract: Contract,
    site: Option<(u64, u8, bool)>,
}

impl Block {
    fn new(spec: Value, site: Option<(u64, u8, bool)>) -> Result<Self> {
        let contract = Contract::parse(&spec)?;
        Ok(Self {
            spec,
            contract,
            site,
        })
    }

    fn emit(&self) -> Result<Value> {
        let mut trace = native_lowering::emit(&self.spec).map_err(|_| "lowering_unavailable")?;
        // No count or approval can be supplied as evidence. The independent
        // recognizer reconstructs all resource fields from the operations.
        let obj = trace.as_object_mut().ok_or("emitter_schema")?;
        obj.retain(|key, _| matches!(key.as_str(), "operations" | "spans"));
        Ok(trace)
    }

    fn inspect(&self, trace: &Value) -> Result<Value> {
        object(trace, &["operations", "spans"])?;
        let mut check = self.contract.inspect(trace)?;
        if let Some((round, step, second)) = self.site {
            let observed = &check["observed"][0];
            let ctrl = observed["controlled"]
                .as_bool()
                .ok_or("control_observation")?;
            let adj = observed["adjoint"]
                .as_bool()
                .ok_or("direction_observation")?;
            if !native_guards::phase_observed(step, ctrl, adj, second) {
                return Err("observed_site_conflict");
            }
            check["occurrence"] = json!({"round":round,"step":step,"second":second});
        }
        check["spec"] = self.spec.clone();
        check["operations_sha256"] = json!(digest(&bytes(&trace["operations"])));
        Ok(check)
    }
}

pub fn evaluate(data: &Value) -> Result<Value> {
    object(
        data,
        &[
            "board",
            "version",
            "spec",
            "reference",
            "trace",
            "implementation_sha256",
        ],
    )?;
    if data["version"] != 1 {
        return Err("refinement_version");
    }
    let (blocks, geometry) = match (data.get("spec"), data.get("reference")) {
        (Some(spec), None) => (vec![Block::new(spec.clone(), None)?], Value::Null),
        (None, Some(r)) => standard::bind(r)?,
        _ => return Err("choose_refinement_source"),
    };
    let size: usize = blocks.iter().map(|v| v.contract.size).sum();
    if size > 100_000 {
        return Err("operation_limit");
    }
    let mut binding = data.clone();
    let msg = binding.as_object_mut().ok_or("refinement_request")?;
    let trace = msg.remove("trace");
    let expected = msg.remove("implementation_sha256");
    let identity = digest(&bytes(&binding));
    let supplied = trace.is_some();
    let trace = match trace {
        Some(t) => {
            object(&t, &["source_sha256", "blocks"])?;
            if t["source_sha256"] != identity {
                return Err("stale_trace_source");
            }
            t
        }
        None => {
            let ops = blocks.iter().map(Block::emit).collect::<Result<Vec<_>>>()?;
            json!({"source_sha256":identity,"blocks":ops})
        }
    };
    let parts = trace["blocks"]
        .as_array()
        .filter(|v| v.len() == blocks.len())
        .ok_or("trace_block_count")?;
    let mut witnesses = Vec::new();
    let mut counts = json!({"Phase":0,"CNOT":0,"Toffoli":0,"operations":0});
    for (index, (block, part)) in blocks.iter().zip(parts).enumerate() {
        let witness = match block.inspect(part) {
            Ok(v) => v,
            Err(reason) => {
                return Ok(
                    json!({"ok":false,"state":"refused","stage":"trace","block":index,"reason":reason}),
                )
            }
        };
        for key in ["Phase", "CNOT", "Toffoli", "operations"] {
            counts[key] = json!(
                counts[key].as_u64().ok_or("counter")?
                    + witness["counts"][key].as_u64().ok_or("counter")?
            );
        }
        witnesses.push(witness);
    }
    let implementation = digest(&bytes(&trace));
    if expected.is_some_and(|v| v != implementation) {
        return Err("implementation_mismatch");
    }
    Ok(
        json!({"ok":true,"board":"refine","state":"checked_phase_trace","qualified":false,"hosted_verdict":false,
        "binding":binding,"binding_sha256":identity,"implementation_sha256":implementation,"verified_supplied_trace":supplied,
        "trace":trace,"geometry":geometry,"checks":witnesses,"counts":counts,
        "scope":"exact signed pair leaves in order, phase angles in pi units; reference mode projects only products at steps 1,2,4,5",
        "assurance":{"checked":["bounded syntax and disjoint wires","pair traversal and occurrence spans","primitive order, physical control, inverse and rational angles","literal primitive counts"],
            "open":["Rust decoder and emitter refinement to Lean","unsigned extension and intervening circuit operations","synthesis and whole-program cost and success"]}}),
    )
}
