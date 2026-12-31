//! The `component` probe board: one priced component, as the engines price it,
//! with the qubits that same circuit holds. Every number here comes from the
//! function the pricing engines call (Verus `tariffs`, `forshor_product`
//! leaf tariffs, the hwp overlay law), so an external simulator can check the
//! binary component by component (oracle/tests/test_component_probe.py).
//!
//! Requests:
//!   {"board":"component","component":"adder","width":W,"shift":s,"sliced":b,
//!    "adder":"cuccaro"|"gidney","subtract":b}
//!   {"board":"component","component":"negation","width":w,"method":"oneQubit"|"scratch"}
//!   {"board":"component","component":"leaf","form":"product"|"signed"|"triple"|"hwp"|
//!    "load_free_leaf_p","wx":..,"wz":..,"wy":..,"controlled":b,"adder":..,"r_cap":..,"b":..}
//! Reply: {"ok":true,"component","toffoli","and","rotations","ancilla_peak","T","circuit"}
//! with T = 4*(toffoli+and) (rotations are priced separately by synthesis); a
//! `load_free_leaf_p` leaf also reports any bare T gates as "t_gates", included in T.

use crate::json::{self, Result};
use forshor_schema::PricedAdder;
use serde_json::{json, Map, Value};

const MAX_WIDTH: u64 = forshor_schema::geometry::MAX_N as u64;

fn width(obj: &Map<String, Value>, key: &str) -> Result<u64> {
    let w = json::opt_u64(obj, key)?.ok_or("component_width")?;
    if w == 0 || w > MAX_WIDTH {
        return Err("component_width");
    }
    Ok(w)
}

fn flag(obj: &Map<String, Value>, key: &str) -> Result<bool> {
    match obj.get(key) {
        None => Ok(false),
        Some(Value::Bool(b)) => Ok(*b),
        _ => Err("component_flag"),
    }
}

fn adder(obj: &Map<String, Value>) -> Result<PricedAdder> {
    PricedAdder::priced(obj.get("adder")).ok_or("adder")
}

fn reply(component: &str, toffoli: u64, and: u64, rotations: u64, ancilla: u64, circuit: &str) -> Value {
    json!({"ok":true, "board":"component", "component":component, "toffoli":toffoli, "and":and,
        "rotations":rotations, "ancilla_peak":ancilla, "T":4 * (toffoli + and), "circuit":circuit})
}

/// The product leaf with every row and fold addition the chosen adder:
/// rows along the shorter operand (min T), the row register the longer one.
/// Gidney adds give the priced leaf exactly (`leaf_tariff_rect`); Cuccaro
/// adds give the min-Q leaf, (wx+wz)+max+2 ancillas at +18-24% T.
fn product_leaf(wx: u64, wz: u64, adder: PricedAdder) -> (u64, u64, u64) {
    let gidney = adder.is_gidney();
    let (long, short) = (wx.max(wz), wx.min(wz));
    // Forward block; the uncompute repeats it (ANDs <-> measured ANDs).
    let cells = short * long + wx + wz;
    let adds = [(long + 1, short.saturating_sub(1)), (wz, 1), (wx, 1)];
    let (mut tof, mut ands) = (0u64, cells);
    for (e, n) in adds {
        let (u, _) = tariffs::add_circuit(e as u32, 0, false, gidney);
        if gidney {
            ands += n * u;
        } else {
            tof += n * u;
        }
    }
    let need = if gidney {
        tariffs::leaf_need(wx as u32, wz as u32, false)
    } else {
        wx + wz + long + 2
    };
    (2 * tof, 2 * ands, need)
}

pub fn evaluate(data: &Value) -> Result<Value> {
    let obj = data.as_object().ok_or("request_object")?;
    let allowed = [
        "board", "component", "width", "shift", "sliced", "adder", "subtract", "method", "form",
        "wx", "wy", "wz", "controlled", "r_cap", "b", "measured_uncompute",
    ];
    if obj.keys().any(|k| !allowed.contains(&k.as_str())) {
        return Err("unknown_component_field");
    }
    match json::opt_str(obj, "component")?.ok_or("component")? {
        "adder" => {
            let w = width(obj, "width")?;
            let shift = json::opt_u64(obj, "shift")?.unwrap_or(0);
            let sliced = flag(obj, "sliced")?;
            if shift > w || (!sliced && shift != 0) {
                return Err("component_shift");
            }
            let _ = flag(obj, "subtract")?; // a subtraction is the same circuit
            let g = adder(obj)?.is_gidney();
            let (units, anc) = tariffs::add_circuit(w as u32, shift as u32, sliced, g);
            let (tof, and) = if g { (0, units) } else { (units, 0) };
            Ok(reply("adder", tof, and, 0, anc, if g { "gidney2018-add" } else { "cuccaro2004-modadd" }))
        }
        "negation" => {
            let w = width(obj, "width")?;
            let scratch = match json::opt_str(obj, "method")?.unwrap_or("oneQubit") {
                "scratch" => true,
                "oneQubit" => false,
                _ => return Err("negation_method"),
            };
            let tof = tariffs::negation(w as u32, scratch);
            let anc = tariffs::negation_ancilla(w as u32, scratch);
            let circuit = if scratch {
                "complement+cuccaro2004-const1"
            } else {
                "complement+gidney2015-increment"
            };
            Ok(reply("negation", tof, 0, 0, anc, circuit))
        }
        "leaf" => {
            let wx = width(obj, "wx")?;
            let wz = width(obj, "wz")?;
            let controlled = flag(obj, "controlled")?;
            let ctrl_ands = |rot: u64| if controlled { rot } else { 0 };
            let ctrl_q = |need: u64, reg: u64| if controlled { need.max(reg + 1) } else { need };
            match json::opt_str(obj, "form")?.unwrap_or("product") {
                "product" => {
                    let g = adder(obj)?.is_gidney();
                    let rot = wx + wz;
                    let (tof, ands, need) = if g {
                        let (t, a, _) = forshor_product::leaf_tariff_rect(&[wx as u32, wz as u32], false);
                        (t, a, forshor_product::leaf_need_rect(&[wx as u32, wz as u32], false))
                    } else {
                        product_leaf(wx, wz, PricedAdder::Cuccaro)
                    };
                    let circuit = if g { "product-leaf/gidney-rows-min" } else { "product-leaf/cuccaro-min-q" };
                    Ok(reply("leaf", tof, ands + ctrl_ands(rot), rot, ctrl_q(need, wx + wz), circuit))
                }
                "signed" => {
                    // The one shell law, as both shave walks charge it.
                    let (tof, rot, need) =
                        tariffs::signed_shell(wx as u32, wz as u32).ok_or("component_width")?;
                    Ok(reply("leaf", tof, ctrl_ands(rot), rot, ctrl_q(need, wx + wz), "signed-shell/gidney"))
                }
                "triple" => {
                    let wy = width(obj, "wy")?;
                    let ws = [wx as u32, wy as u32, wz as u32];
                    let (t, a, rot) = forshor_product::leaf_tariff_rect(&ws, true);
                    let need = forshor_product::leaf_need_rect(&ws, true);
                    let reg = wx + wy + wz;
                    Ok(reply("leaf", t, a + ctrl_ands(rot), rot, ctrl_q(need, reg), "ptp-leaf/gidney"))
                }
                "hwp" => {
                    let measured = flag(obj, "measured_uncompute")?;
                    if controlled && measured {
                        return Err("measure_under_control");
                    }
                    let r_cap = json::opt_u64(obj, "r_cap")?;
                    let (cells, hw_tof, rot, scratch) =
                        crate::compose::overlays::hwp_leaf_cost(wx, wz, r_cap);
                    // A coherent site undoes every AND (cells and tree) with a coherent Toffoli;
                    // a measured site undoes them by measurement, at no Toffoli.
                    let uncompute = if measured { 0 } else { cells + hw_tof };
                    Ok(reply("leaf", hw_tof + uncompute, cells + ctrl_ands(rot), rot, scratch,
                             "hwp/gidney2018-kivlichan2020"))
                }
                "load_free_leaf_p" => {
                    let b = json::opt_u64(obj, "b")?.ok_or("catalyst_bits")?;
                    let b = u32::try_from(b).map_err(|_| "catalyst_bits")?;
                    // The product leaf, then one site kick per product bit instead of a
                    // rotation (`tariffs::load_free_site`, deterministic rounding). The kicks
                    // run while the product register is held, one site's carries at a time;
                    // the catalyst wires stay live throughout.
                    let (ands, site_t, resident, transient) =
                        tariffs::load_free_site(b, false).ok_or("catalyst_bits")?;
                    let (t, a, _) = forshor_product::leaf_tariff_rect(&[wx as u32, wz as u32], false);
                    let sites = wx + wz;
                    let leaf_need = forshor_product::leaf_need_rect(&[wx as u32, wz as u32], false);
                    let need = leaf_need.max(sites + transient) + resident;
                    let mut r = reply("leaf", t, a + sites * ands + ctrl_ands(sites), 0, need,
                                      "load-free-leaf/site-kick");
                    // Any T the site law charges beyond its ANDs is reported as bare T gates.
                    let t_gates = sites * (site_t - 4 * ands);
                    r["t_gates"] = json!(t_gates);
                    r["T"] = json!(4 * (t + a + sites * ands + ctrl_ands(sites)) + t_gates);
                    Ok(r)
                }
                _ => Err("leaf_form"),
            }
        }
        _ => Err("component"),
    }
}

#[cfg(test)]
mod tests {
    use super::evaluate;
    use serde_json::json;

    #[test]
    fn load_free_leaf_probe_takes_max_over_product_and_site_carries() {
        let product = evaluate(&json!({
            "board": "component", "component": "leaf", "form": "product",
            "adder": "gidney", "wx": 6, "wz": 9, "controlled": false
        }))
        .unwrap();
        let got = evaluate(&json!({
            "board": "component", "component": "leaf", "form": "load_free_leaf_p",
            "wx": 6, "wz": 9, "controlled": false, "b": 32
        }))
        .unwrap();
        let leaf_need = product["ancilla_peak"].as_u64().unwrap();
        let (_, _, resident, transient) = tariffs::load_free_site(32, false).unwrap();
        let sites_plus_carries = (6 + 9) + transient;
        assert!(sites_plus_carries > leaf_need);
        assert_eq!(got["ancilla_peak"], json!(sites_plus_carries + resident));
    }

    fn hwp(wx: u64, wz: u64, measured: bool) -> serde_json::Value {
        evaluate(&json!({"board": "component", "component": "leaf", "form": "hwp", "wx": wx, "wz": wz,
                         "r_cap": 3, "measured_uncompute": measured}))
        .unwrap()
    }

    #[test]
    fn hwp_coherent_site_pays_uncompute() {
        // 4 T per Toffoli: a coherent site pays one Toffoli to compute and one to uncompute
        // every AND, 8 T per AND (oracle/sim/hwp.py measures 2 * ANDs Toffoli-cost gates).
        for (wx, wz) in [(1, 1), (3, 4), (4, 4), (16, 9)] {
            let (cells, tree, _, _) = crate::compose::overlays::hwp_leaf_cost(wx, wz, Some(3));
            let got = hwp(wx, wz, false);
            assert_eq!(got["T"], json!(8 * (cells + tree)), "{got}");
            assert_eq!(got["toffoli"], json!(2 * tree + cells), "{got}");
            assert_eq!(got["and"], json!(cells), "{got}");
            assert_eq!(got["toffoli"].as_u64().unwrap() + got["and"].as_u64().unwrap(), 2 * (cells + tree));
        }
    }

    #[test]
    fn hwp_measured_site_stays_compute_only() {
        for (wx, wz) in [(1, 1), (3, 4), (4, 4), (16, 9)] {
            let (cells, tree, _, _) = crate::compose::overlays::hwp_leaf_cost(wx, wz, Some(3));
            let got = hwp(wx, wz, true);
            assert_eq!(got["T"], json!(4 * (cells + tree)), "{got}");
            assert_eq!(got["toffoli"], json!(tree), "{got}");
            assert_eq!(got["and"], json!(cells), "{got}");
        }
        let row = crate::rules_table::find_rule("leaf.hwp.measured_uncompute").expect("measured hwp row");
        assert_eq!(row.class, forshor_schema::VerdictClass::Rule);
        assert!(row.rankable);
        assert!(row.s4_build_sha256.is_some());
    }
}
