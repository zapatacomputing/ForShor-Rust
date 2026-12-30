use forshor_components::adder_choice::{AdderChoice, AdderChoiceSlot};
use forshor_schema::PricedAdder;
use forshor_components::{AdderSlot, AdderSlotOutput};
use forshor_schema::toffoli::ToffoliVariant;
use forshor_schema::{QuantumOpKind, Refusal};
use serde_json::json;
use std::path::Path;

struct Stub(&'static str);
impl AdderSlot for Stub {
    fn slot_id(&self) -> &'static str {
        self.0
    }
    fn evaluate_adder(&self, w: u64, _c: bool) -> Result<AdderSlotOutput, Refusal> {
        Ok(AdderSlotOutput {
            op_kind: QuantumOpKind::CuccaroAdd,
            toffoli_and_per_add: w,
            ancilla_qubits: 1,
            borrowed_dirty_qubits: 0,
            toffoli_variant: None,
            rotations_per_add: 0,
            rot_t_per_rot: 0,
        })
    }
}

#[test]
fn archived_requests_decode_to_the_same_adder() {
    // Decode equivalence only: the price-level byte parity is the parity corpus run.
    assert_eq!(PricedAdder::from_bool(false), PricedAdder::Cuccaro);
    assert_eq!(PricedAdder::from_bool(true), PricedAdder::Gidney);
    for (req, want) in [
        (json!({}), AdderChoice::Cuccaro),
        (json!({"adder": "cuccaro"}), AdderChoice::Cuccaro),
        (json!({"adder": "gidney"}), AdderChoice::Gidney),
        (json!({"gidney": true}), AdderChoice::Gidney),
        (json!({"gidney": false}), AdderChoice::Cuccaro),
    ] {
        assert_eq!(AdderChoice::from_request(req.as_object().unwrap()).unwrap(), want, "{req}");
    }
    assert_eq!(serde_json::to_value(AdderChoice::Gidney).unwrap(), json!("gidney"));
    assert_eq!(serde_json::from_value::<AdderChoice>(json!("cuccaro")).unwrap(), AdderChoice::Cuccaro);
}

#[test]
fn pricing_adder_refuses_instead_of_collapsing() {
    assert_eq!(AdderChoice::Cuccaro.priced_adder().unwrap(), PricedAdder::Cuccaro);
    assert_eq!(AdderChoice::Gidney.priced_adder().unwrap(), PricedAdder::Gidney);
    let t = AdderChoice::TakahashiDirty { variant: ToffoliVariant::AncillaFree7T };
    assert_eq!(t.priced_adder().unwrap_err().code, "adder_unavailable");
    // anything but cuccaro/gidney is not a pricing adder, never a silent Cuccaro
    for v in [json!("takahashi_dirty"), json!("Gidney"), json!(true), json!(null)] {
        assert_eq!(PricedAdder::priced(Some(&v)), None, "{v}");
    }
    assert_eq!(PricedAdder::priced(None), Some(PricedAdder::Cuccaro));
    assert!(serde_json::from_value::<PricedAdder>(json!("takahashi_dirty")).is_err());
}

#[test]
fn no_gidney_bool_left() {
    fn walk(dir: &Path, hits: &mut Vec<String>) {
        for e in std::fs::read_dir(dir).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                // The Verus kernels (tariffs, guard, borrow_primitive) are sealed Lean-bridged
                // sources whose primitive takes the plain circuit fact; callers pass the priced adder's `is_gidney()`.
                if p.ends_with("kernel") {
                    continue;
                }
                walk(&p, hits);
            } else if p.extension().is_some_and(|x| x == "rs") && !p.ends_with("tests/adder_choice.rs") {
                let text = std::fs::read_to_string(&p).unwrap();
                for (i, l) in text.lines().enumerate() {
                    if l.contains(&["gidney", ": bool"].concat()) {
                        hits.push(format!("{}:{}", p.display(), i + 1));
                    }
                }
            }
        }
    }
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut hits = Vec::new();
    walk(&crates, &mut hits);
    assert!(hits.is_empty(), "{hits:?}");
}

#[test]
fn takahashi_without_variant_refused() {
    let req = json!({"adder": "takahashi_dirty"});
    let r = AdderChoice::from_request(req.as_object().unwrap()).unwrap_err();
    assert_eq!(r.code, "adder_variant_required");
    assert!(r.reason.starts_with("rule:"), "{}", r.reason);
    assert!(r.reason.contains("clean_helper_4t") && r.reason.contains("ancilla_free_7t"), "{}", r.reason);
    let ok = json!({"adder": "takahashi_dirty", "variant": "ancilla_free_7t"});
    assert_eq!(
        AdderChoice::from_request(ok.as_object().unwrap()).unwrap(),
        AdderChoice::TakahashiDirty { variant: ToffoliVariant::AncillaFree7T }
    );
}

#[test]
fn slot_resolves_registered_and_refuses_unregistered() {
    let cuccaro = Stub("cuccaro");
    let gidney = Stub("gidney");
    let lookup = |id: &str| -> Option<&dyn AdderSlot> {
        match id {
            "cuccaro" => Some(&cuccaro),
            "gidney" => Some(&gidney),
            _ => None,
        }
    };
    assert_eq!(AdderChoice::Cuccaro.slot(&lookup).unwrap().slot_id(), "cuccaro");
    assert_eq!(AdderChoice::Gidney.slot(&lookup).unwrap().slot_id(), "gidney");
    let t = AdderChoice::TakahashiDirty { variant: ToffoliVariant::CleanHelper4T };
    let r = t.slot(&lookup).err().unwrap();
    assert_eq!(r.code, "adder_unavailable");
    assert!(r.reason.starts_with("rule:"));
}
