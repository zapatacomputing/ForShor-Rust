//! Size-polymorphic logical programs. Issue a plan before substitution;
//! sizes, circuit choices and conditional success assumptions remain separate.
pub(crate) mod algebra;
mod full;
pub(crate) mod yield_bound;

use super::{bytes, digest, normalized_request, schedule_order};
use crate::json::{object, tag, Result};
use algebra::{nat, small, width, Charge};
use num_bigint::BigUint as Nat;
use serde_json::{json, Value};
use yield_bound::Scenario;

struct Program<'a> {
    target: &'a str,
    method: &'a str,
    request: Option<Value>,
    controlled: bool,
    measured: bool,
    disjoint: bool,
}

impl Program<'_> {
    fn formula(&self) -> Value {
        let mut shape = match self.target {
            "full" => full::template(self.measured),
            "pp" => json!({"parameters":{"x":"left width","z":"right width"},"operator":"PP(x,z)",
                "controlled":self.controlled,"Q":"x+z+control+selected_extra+synthesis_ancilla"}),
            _ => {
                json!({"parameters":{"n":"equal operand width"},"operator":"PTP(n)","Q":"standalone PTP peak+synthesis_ancilla"})
            }
        };
        shape["kernel"] = match &self.request {
            None => {
                json!({"id":"unbalanced_terminal/v1","PP":{"base_T":"8*(2*x*z-max(x,z)+2*x+2*z-2)+4*control*(x+z)","rotations":"x+z"},
                "QFT":{"k":"floor_log2(u)","rotations":"u*(k+4)-2^(k+1)-2",
                  "base_T":"sum[d=0..ceil_log2(u)-1] ((2^d-r)*twiddle(q)+r*twiddle(q+1))",
                  "q":"floor(u/2^d)","r":"u mod 2^d","twiddle":"0 at u<2; PP(floor(u/2)+1,ceil(u/2)+1).base_T otherwise"},
                "own":"4*(n+4*(s-1)+6*neg(s)); neg=12s-28 if even, 10s-18 if odd",
                "width_limit":"positive canonical integers up to 192 bits"})
            }
            Some(req) => {
                json!({"id":if self.target=="ptp" {"triple/v1"}else if req["overflow"]=="shave" {"internal_borrow/v1"}else{"policy/v1"},
                "ordered_program_sha256":digest(&bytes(req)),"parameters":"bind dimensions, recompute all guards and child widths",
                "price_source":"arithmetic operations and multiplicities; no size-to-price interpolation"})
            }
        };
        if let Some(req) = &self.request {
            shape["kernel"]["recurrence"] = if self.target == "ptp" {
                json!({"split":"first threshold <= n; u=exact common width; 3k-2 equal children, u<n",
                    "T":"4*(local_toffoli+local_AND)+(3k-2)*T(u)","R":"(3k-2)*R(u)",
                    "leaf":"(4*(12n^2+14n-8),3n-2)","Q":"3n+2+sum(growth)+max(scratch)"})
            } else if req["overflow"] == "shave" {
                json!({"full_sites":"borrowed strip(x-1,z-1); signed twiddles",
                    "count":"sum AF gate counters with exact child multiplicities; no added grow padding"})
            } else {
                json!({"split":"max(x,z) selects first eligible threshold or explicit tree node; u=maximum signed envelope; terminal if u>=max(x,z)",
                  "children":"bands: 2k-1 copies of PP(u,u); tree: one PP per ordered point at its own width",
                  "T":"8*(adds*(u-1)+negates*neg(u))+sum(child.T)","R":"sum(child.R)",
                  "neg":"12u-28 even, 10u-18 odd for u>=7; 0,0,1,9,11,23 for u=1..6",
                  "leaf":"(8*(2xz-max(x,z)+2x+2z-2),x+z)","control":"add 4R once",
                  "peak":"2ku-x-z+max(local_clean,child_peaks)",
                  "full_sites":"use balanced copies if reserve guards pass, otherwise rectangular; provision larger peak"})
            };
        }
        if self.target == "full" {
            shape["QFT_split"] =
                json!("F(1)=0; F(u)=F(l)+F(r)+signed_twiddle(l+1,r+1), l=floor(u/2), r=u-l");
        }
        shape["synthesis"] = json!({"method":self.method,"rotation_pool":"1/200","T_expression":"base_T+R*tau",
            "tau":"method-specific model at 1/(200R), or an independently justified upper bound per rotation"});
        shape["workspace"] = json!(if self.disjoint { "disjoint" } else { "live" });
        shape["domain"] = json!({"encoding":"positive integer token or canonical decimal string; <=192 bits per width",
            "batch":"omit sizes or supply 1..32 substitutions",
            "policy_limits":match &self.request {
                None=>"unbalanced terminal; no table or recursive count cap",
                Some(_) if self.target=="ptp"=>"n in 2..65536, exact grow bands; contracting children required",
                Some(_)=>"PP operands, scratch+1 and coherent rounds <= 2^20; tree depth <=64; checked kernel counts and recursion limits apply"},
            "pricing":"Logical coefficients do not imply pricing coverage. Outside the direct grid T is null.",
            "guards":"Size-dependent guards and count overflow are checked at each substitution"});
        shape
    }

    fn product(&self, input: &Value) -> Result<(Charge, Nat, Value)> {
        if self.target == "ptp" {
            object(input, &["n"])?;
            let n = small(&width(&input["n"])?)?;
            let r = native_triple::derive(self.request.as_ref().ok_or("missing_product")?, n)
                .map_err(|_| "ptp_geometry_or_range")?;
            return Ok((Charge::from_row(&r)?, nat(&r["Q"])?, r));
        }
        object(input, &["x", "z"])?;
        let x = width(&input["x"])?;
        let z = width(&input["z"])?;
        let wires = &x + &z + u32::from(self.controlled);
        if let Some(req) = &self.request {
            let (a, b) = (small(&x)?, small(&z)?);
            if a > 1 << 20 || b > 1 << 20 {
                return Err("policy_width_limit");
            }
            let detail = if req["overflow"] == "shave" {
                native_j5param::product(req, a, b, self.controlled)
            } else {
                native_param::product(req, a, b, self.controlled)
            }
            .map_err(|_| "product_geometry_or_range")?;
            let live = nat(&detail["peak_extra"])?;
            let extra = if self.disjoint {
                live.max(nat(&detail["reserve_x"])? + nat(&detail["reserve_z"])? + 1u32)
            } else {
                live
            };
            Ok((Charge::from_row(&detail)?, wires + extra, detail))
        } else {
            Ok((
                algebra::leaf(&x, &z, self.controlled),
                wires,
                json!({"peak_extra":0,"convention":"terminal outer interface"}),
            ))
        }
    }

    fn bind(&self, input: &Value) -> Result<Value> {
        if self.target == "full" && input["rounds"] == "m" {
            return full::specialize(self.request.as_ref(), input, self.measured, self.disjoint);
        }
        let success_requested = input.get("h").is_some()
            || input.get("bits").is_some()
            || input.get("modulus").is_some();
        let scenario = if success_requested {
            if self.target != "full" || !self.disjoint || self.method != "ross_selinger" {
                return Err("success_requires_disjoint_full_rs");
            }
            Some(Scenario::parse(input)?)
        } else {
            None
        };
        let dimensions = scenario
            .as_ref()
            .map_or(std::slice::from_ref(input), |s| s.dimensions.as_slice());
        let mut instances = Vec::new();
        let mut costs = Vec::new();
        for args in dimensions {
            let (charge, mut q, detail) = if self.target == "full" {
                let d = full::Dimensions::parse(args)?;
                full::evaluate(self.request.as_ref(), &d, self.measured, self.disjoint)?
            } else {
                self.product(args)?
            };
            let ancilla = matches!(self.method, "fallback" | "mixed_fallback")
                && charge.rotations != Nat::default();
            q += u32::from(ancilla);
            let model = algebra::fit(&charge, self.method)?;
            instances.push(
                json!({"dimensions":args,"Q":q.to_string(),"charges":charge.terms(),
                "synthesis_ancilla":ancilla,"price":model,"detail":detail}),
            );
            costs.push((charge, q));
        }
        let success = scenario.map(|s| s.bound(&costs)).transpose()?;
        Ok(json!({"input":input,"instances":instances,"verified_factor_bound":success}))
    }
}

pub fn evaluate(data: &Value, validator: &mut forshor_product::Session) -> Result<Value> {
    let msg = object(
        data,
        &[
            "board",
            "target",
            "kernel",
            "request",
            "controlled",
            "readout",
            "power_order",
            "layout",
            "synthesis",
            "sizes",
            "formula_sha256",
        ],
    )?;
    let target = tag(msg, "target", "")?;
    if !matches!(target, "full" | "pp" | "ptp") {
        return Err("symbolic_target");
    }
    if target != "full" && (msg.contains_key("readout") || msg.contains_key("power_order")) {
        return Err("full_only_fields");
    }
    let readout = tag(msg, "readout", "coherent")?;
    let order = schedule_order(msg, readout)?;
    let layout = tag(msg, "layout", "live")?;
    if !matches!(layout, "live" | "disjoint") || (target == "ptp" && layout != "live") {
        return Err("layout_scope");
    }
    let controlled = match msg.get("controlled") {
        None => false,
        Some(Value::Bool(v)) if target == "pp" => *v,
        _ => return Err("control_scope"),
    };
    let method = tag(msg, "synthesis", "ross_selinger")?;
    if !matches!(
        method,
        "ross_selinger" | "fallback" | "mixed_fallback" | "direct"
    ) {
        return Err("synthesis_method");
    }
    let mut evidence = Value::Null;
    let request = match (tag(msg, "kernel", "policy")?, msg.get("request")) {
        ("leaf", None) if target != "ptp" => None,
        ("policy", Some(v)) => {
            let req = normalized_request(v.clone())?;
            if req["mode"]
                != if target == "ptp" {
                    "PhaseTripleProduct"
                } else {
                    "PhaseProduct"
                }
            {
                return Err("board_product_mismatch");
            }
            if req["exact_widths"] != true
                || (target != "ptp"
                    && (req["scratch_negation"] != false || req.get("sliced_add").is_some()))
                || (req["overflow"] == "shave" && (target == "ptp" || req.get("tree").is_some()))
            {
                return Err("symbolic_product_scope");
            }
            let checked = validator.check(&bytes(&req));
            if checked["ok"] != true {
                return Ok(
                    json!({"ok":false,"stage":"product","state":checked["state"],"reason":checked["reason"]}),
                );
            }
            let valid = if target == "ptp" {
                native_triple::validate(&req)
            } else if req["overflow"] == "shave" {
                native_j5param::validate(&req)
            } else {
                native_param::validate(&req)
            };
            if let Err(reason) = valid {
                return Ok(
                    json!({"ok":false,"state":"unsupported","stage":"symbolic_kernel",
                    "reason":"kernel_representation","detail":reason}),
                );
            }
            evidence = json!({"table_evidence":checked["table_evidence"],"request_sha256":checked["raw_sha256"],
                "matrix_proofs":checked["matrix_proofs"],"scope":"B1.5 verified program; sizes evaluated separately"});
            Some(req)
        }
        _ => return Err("symbolic_kernel"),
    };
    let program = Program {
        target,
        method,
        request,
        controlled,
        measured: readout == "semiclassical",
        disjoint: layout == "disjoint",
    };
    let mut formula = program.formula();
    if target == "full" {
        formula["power_order"] = json!(order);
        formula["readout"] = json!(readout);
    }
    let id = digest(&bytes(
        &json!({"language":"forshor/sizing-v1","target":target,"formula":formula,"request":program.request}),
    ));
    if let Some(expected) = msg.get("formula_sha256") {
        if expected != &json!(id) {
            return Err("formula_mismatch");
        }
    }
    let sizes = match msg.get("sizes") {
        None => &[][..],
        Some(Value::Array(v)) if !v.is_empty() && v.len() <= 32 => v.as_slice(),
        _ => return Err("size_batch"),
    };
    let mut binding = data.clone();
    if let Some(req) = &program.request {
        binding["request"] = req.clone();
    }
    let mut answers = Vec::with_capacity(sizes.len());
    for (index, args) in sizes.iter().enumerate() {
        match program.bind(args) {
            Ok(item) => answers.push(item),
            Err(reason) => {
                return Ok(
                    json!({"ok":false,"state":"refused","stage":"substitution","index":index,"reason":reason,"formula_sha256":id}),
                )
            }
        }
    }
    Ok(
        json!({"ok":true,"board":"symbolic","state":if sizes.is_empty(){"symbolic_plan"}else{"symbolic_evaluation"},
        "stage":"sizing","binding_sha256":digest(&bytes(&binding)),"binding":binding,"formula":formula,"formula_sha256":id,
        "table_check":evidence,"evaluations":answers,"qualified":false,"hosted_verdict":false,
        "scope":"parameterized logical template; outer workspace and synthesis model, not deployed circuit or probability certification"}),
    )
}
