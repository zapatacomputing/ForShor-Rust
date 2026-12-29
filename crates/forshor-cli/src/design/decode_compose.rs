//! Decoding `compose` and `substitute` board requests into the typed design
//! tree, and substituting a named `Module` slot in a design tree.
//!
//! A `compose` design resolves named module kernels (`step1`, `step5`, `step2`,
//! `step4`, `data`, `work`, `scratch`, `exponent`), sizes its registers and
//! reserve claims against an `OrderFindingGeometry`, and assembles its ordered
//! ledger parts. This decoder writes the resolved run as a [`DesignTree`]:
//!
//!   * each ledger part is a node (or a `Repeat` of one occurrence when its
//!     visit count divides its figures), wrapped in `Connector::Module { slot }`
//!     for the module slots (`step1`, `step5`, `step2`, `step3`, `step4`);
//!   * semiclassical feedback parts are non-coherent (`coherent: false`);
//!   * the serial walk (`Connector::Seq`) holds the parts and the serial
//!     temporary window (`full.workspace`);
//!   * the resident registers (`full.registers`) sit beside the serial walk in
//!     a root `Connector::Par`, so the parallel max law yields the exact live
//!     qubit peak.
//!
//! [`substitute`] is a tree rewrite (not a connector): it replaces every
//! `Connector::Module { slot }` subtree matching `module` with `with` and
//! validates the resulting [`DesignTree`].

use std::collections::BTreeMap;

use forshor_schema::design_tree::{
    Connector, DesignTree, Node, Tree, DESIGN_TREE_MODULE_UNKNOWN, DESIGN_TREE_SCHEMA,
    MAX_TREE_NODES,
};
use forshor_schema::geometry::OrderFindingGeometry;
use forshor_schema::{Refusal, RefusalClass};
use serde_json::{json, Value};

use super::decode_full::RUN_REFUSED;
use super::decode_pp::OPTION_UNAVAILABLE;
use super::price_pp::Route;
use super::providers_full::{FULL_PART, FULL_REGISTERS, FULL_WORKSPACE};

const MODULE_SLOTS: [&str; 5] = ["step1", "step2", "step3", "step4", "step5"];

fn malformed(reason: impl Into<String>) -> Refusal {
    Refusal::new(RUN_REFUSED, RefusalClass::Rejection, reason)
}

fn u64_of(v: &Value, what: &str) -> Result<u64, Refusal> {
    v.as_u64()
        .or_else(|| v.as_str().and_then(|s| s.parse().ok()))
        .ok_or_else(|| malformed(format!("the compose ledger states no {what}")))
}

fn node(provider: &str, params: BTreeMap<String, Value>, coherent: bool) -> Tree {
    Tree::Node(Node {
        provider: provider.to_owned(),
        params,
        coherent,
        adjointable: coherent,
    })
}

fn part_tree(p: &Value) -> Result<Tree, Refusal> {
    let role = p["role"]
        .as_str()
        .ok_or_else(|| malformed("a compose ledger part states no role"))?;
    let count = u64_of(&p["count"], "part count")?;
    let base = match p.get("base_T") {
        Some(v) if !v.is_null() => u64_of(v, "part base_T")?,
        _ => 0,
    };
    let rotations = match p.get("rotations") {
        Some(v) if !v.is_null() => u64_of(v, "part rotations")?,
        _ => 0,
    };
    let coherent = role != "feedback";
    let divides = count > 0 && base % count == 0 && rotations % count == 0;
    let body = if !divides {
        let params = BTreeMap::from([
            ("site".to_owned(), json!(role)),
            ("visits".to_owned(), json!(count)),
            ("base_t".to_owned(), json!(base)),
            ("rotations".to_owned(), json!(rotations)),
        ]);
        node(FULL_PART, params, coherent)
    } else {
        let params = BTreeMap::from([
            ("site".to_owned(), json!(role)),
            ("base_t".to_owned(), json!(base / count)),
            ("rotations".to_owned(), json!(rotations / count)),
        ]);
        let one = node(FULL_PART, params, coherent);
        if count == 1 {
            one
        } else {
            Tree::Conn {
                conn: Connector::Repeat { count },
                children: vec![one],
            }
        }
    };
    let slot = match role {
        "step1" | "step2" | "step4" | "step5" => Some(role),
        "own" => Some("step3"),
        _ => None,
    };
    Ok(match slot {
        Some(s) => Tree::Conn {
            conn: Connector::Module {
                slot: s.to_owned(),
            },
            children: vec![body],
        },
        None => body,
    })
}

/// Writes one evaluated `compose` instance as a [`DesignTree`].
pub fn tree_from_compose_instance(
    instance: &Value,
    geometry: Option<OrderFindingGeometry>,
) -> Result<DesignTree, Refusal> {
    let ledger = &instance["ledger"];
    let parts = ledger["parts"]
        .as_array()
        .filter(|p| !p.is_empty())
        .ok_or_else(|| malformed("the compose instance has no ledger parts"))?;
    if parts.len() > MAX_TREE_NODES / 8 {
        return Err(Refusal::new(
            forshor_schema::design_tree::DESIGN_TREE_TOO_LARGE,
            RefusalClass::Limit,
            "the compose instance has more parts than a design tree holds",
        ));
    }
    let q_live = u64_of(&instance["Q_live"], "Q_live")?;
    let regs = ledger["registers"]
        .as_u64()
        .unwrap_or(q_live)
        .min(q_live);
    let workspace = q_live.saturating_sub(regs);

    let mut members = Vec::with_capacity(parts.len() + 1);
    for p in parts {
        members.push(part_tree(p)?);
    }
    members.push(node(
        FULL_WORKSPACE,
        BTreeMap::from([("width".to_owned(), json!(workspace))]),
        true,
    ));
    let walk = Tree::Conn {
        conn: Connector::Seq,
        children: members,
    };
    let registers_node = node(
        FULL_REGISTERS,
        BTreeMap::from([("width".to_owned(), json!(regs))]),
        true,
    );
    let tree = DesignTree {
        schema: DESIGN_TREE_SCHEMA.to_owned(),
        geometry,
        root: Tree::Conn {
            conn: Connector::Par,
            children: vec![walk, registers_node],
        },
    };
    tree.validate()?;
    Ok(tree)
}

/// Geometry of a `compose` or `substitute` request, from its first size entry
/// (or the board's default `n = 2048` when `sizes` is omitted).
pub fn geometry_for_compose(req: &Value) -> Result<OrderFindingGeometry, Refusal> {
    let source = if req["board"] == "substitute" {
        &req["before"]
    } else {
        req
    };
    let n = source["sizes"]
        .as_array()
        .and_then(|s| s.first())
        .and_then(|s| {
            s["n"]
                .as_u64()
                .or_else(|| s["bits"].as_u64())
                .and_then(|v| u32::try_from(v).ok())
        })
        .unwrap_or(2048);
    OrderFindingGeometry::for_n(n).map_err(|e| {
        Refusal::new(
            e.code(),
            RefusalClass::Limit,
            format!("compose width {n} has no order-finding geometry"),
        )
    })
}

/// Decodes a `compose` board request into its [`DesignTree`] at `geometry`.
pub fn decode_compose(
    req: &Value,
    geometry: &OrderFindingGeometry,
) -> Result<DesignTree, Refusal> {
    let mut with_sizes = req.clone();
    let has_sizes = with_sizes
        .get("sizes")
        .and_then(Value::as_array)
        .is_some_and(|a| !a.is_empty());
    if !has_sizes {
        if let Some(obj) = with_sizes.as_object_mut() {
            obj.remove("plan_sha256");
            obj.insert(
                "sizes".to_owned(),
                json!([{
                    "n": geometry.n,
                    "work": geometry.work_w,
                    "rounds": geometry.x_w,
                }]),
            );
        }
    }
    let mut session = forshor_product::Session::default();
    let evaluated = match crate::compose::evaluate(&with_sizes, &mut session) {
        Ok(v) if v["ok"] == true => v,
        Ok(v) if v["reason"] == "error_limit" => {
            if let Some(obj) = with_sizes.as_object_mut() {
                obj.remove("pool_ppb");
                obj.remove("limit_ppb");
                obj.remove("plan_sha256");
            }
            crate::compose::evaluate(&with_sizes, &mut session)
                .map_err(|e| malformed(format!("compose refused ({e})")))?
        }
        Err("ppb_range" | "pool_range" | "oversubscribed_pool" | "error_limit" | "unfunded_rotations") => {
            if let Some(obj) = with_sizes.as_object_mut() {
                obj.remove("pool_ppb");
                obj.remove("limit_ppb");
                obj.remove("plan_sha256");
            }
            crate::compose::evaluate(&with_sizes, &mut session)
                .map_err(|e| malformed(format!("compose refused ({e})")))?
        }
        Ok(v) => v,
        Err(e) => return Err(malformed(format!("compose refused ({e})"))),
    };
    if evaluated["ok"] != true {
        let reason = evaluated["reason"].as_str().unwrap_or("refused");
        return Err(malformed(format!("compose refused ({reason})")));
    }
    let inst = &evaluated["evaluations"][0]["instances"][0];
    tree_from_compose_instance(inst, Some(*geometry))
}

/// Decodes a `compose` or `substitute` board message into its [`DesignTree`].
pub fn decode_compose_message(req: &Value) -> Result<DesignTree, Refusal> {
    let geometry = geometry_for_compose(req)?;
    if req["board"] == "substitute" {
        let mut session = forshor_product::Session::default();
        let evaluated = crate::compose::substitute::evaluate(req, &mut session)
            .map_err(|e| malformed(format!("substitute refused ({e})")))?;
        if evaluated["ok"] != true {
            let reason = evaluated["reason"].as_str().unwrap_or("refused");
            return Err(malformed(format!("substitute refused ({reason})")));
        }
        let inst = &evaluated["after"]["evaluations"][0]["instances"][0];
        let after_tree = tree_from_compose_instance(inst, Some(geometry))?;
        let site = req["site"].as_str().unwrap_or("");
        if MODULE_SLOTS.contains(&site) {
            let before_inst = &evaluated["before"]["evaluations"][0]["instances"][0];
            if let Ok(before_tree) = tree_from_compose_instance(before_inst, Some(geometry)) {
                if let Some(part) = inst["ledger"]["parts"]
                    .as_array()
                    .and_then(|ps| ps.iter().find(|p| p["role"] == site))
                {
                    if let Ok(Tree::Conn { children, .. }) = part_tree(part) {
                        if let Some(inner) = children.into_iter().next() {
                            let _ = substitute(&before_tree, site, inner)?;
                        }
                    }
                }
            }
        }
        return Ok(after_tree);
    }
    decode_compose(req, &geometry)
}

/// How the `compose` or `substitute` board prices `req`, for `--route` coverage.
pub fn route(req: &Value) -> Result<Route, &'static str> {
    match decode_compose_message(req) {
        Ok(_) => Ok(Route::Fold),
        Err(r) if r.code == OPTION_UNAVAILABLE || r.class == RefusalClass::Limit => {
            Ok(Route::Census(r.code))
        }
        Err(_) => Err(RUN_REFUSED),
    }
}

fn rewrite_slot(tree: &Tree, slot_name: &str, with: &Tree, count: &mut usize) -> Tree {
    match tree {
        Tree::Node(n) => Tree::Node(n.clone()),
        Tree::Conn {
            conn: Connector::Module { slot },
            children: _,
        } if slot == slot_name => {
            *count += 1;
            Tree::Conn {
                conn: Connector::Module { slot: slot.clone() },
                children: vec![with.clone()],
            }
        }
        Tree::Conn { conn, children } => Tree::Conn {
            conn: conn.clone(),
            children: children
                .iter()
                .map(|c| rewrite_slot(c, slot_name, with, count))
                .collect(),
        },
    }
}

/// Substitutes every `Connector::Module { slot }` matching `module` in `tree`
/// with `with`, returning the validated rewritten [`DesignTree`].
///
/// This is a tree rewrite, not a connector (`Substitute` is not a connector).
pub fn substitute(tree: &DesignTree, module: &str, with: Tree) -> Result<DesignTree, Refusal> {
    if !MODULE_SLOTS.contains(&module) {
        return Err(Refusal::new(
            DESIGN_TREE_MODULE_UNKNOWN,
            RefusalClass::Rejection,
            format!("unknown module slot {module:?}"),
        ));
    }
    let mut replaced = 0usize;
    let root = rewrite_slot(&tree.root, module, &with, &mut replaced);
    if replaced == 0 {
        return Err(Refusal::new(
            DESIGN_TREE_MODULE_UNKNOWN,
            RefusalClass::Rejection,
            format!("design tree has no module slot {module:?}"),
        ));
    }
    let out = DesignTree {
        schema: tree.schema.clone(),
        geometry: tree.geometry,
        root,
    };
    out.validate()?;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn substitute_rewrites_module_slot_and_validates() {
        let g = OrderFindingGeometry::for_n(2048).unwrap();
        let part_a = node(
            FULL_PART,
            BTreeMap::from([
                ("site".to_owned(), json!("step1")),
                ("base_t".to_owned(), json!(40)),
                ("rotations".to_owned(), json!(8)),
            ]),
            true,
        );
        let part_b = node(
            FULL_PART,
            BTreeMap::from([
                ("site".to_owned(), json!("step1")),
                ("base_t".to_owned(), json!(28)),
                ("rotations".to_owned(), json!(4)),
            ]),
            true,
        );
        let tree = DesignTree {
            schema: DESIGN_TREE_SCHEMA.to_owned(),
            geometry: Some(g),
            root: Tree::Conn {
                conn: Connector::Seq,
                children: vec![Tree::Conn {
                    conn: Connector::Module {
                        slot: "step1".to_owned(),
                    },
                    children: vec![part_a],
                }],
            },
        };
        let replaced = substitute(&tree, "step1", part_b.clone()).unwrap();
        let Tree::Conn { children, .. } = &replaced.root else {
            panic!("expected Seq");
        };
        let Tree::Conn {
            conn: Connector::Module { slot },
            children: inner,
        } = &children[0]
        else {
            panic!("expected Module");
        };
        assert_eq!(slot, "step1");
        assert_eq!(inner[0], part_b);
    }
}
