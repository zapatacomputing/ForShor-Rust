use crate::row::Side;
use forshor_schema::AdderChoice;
use borrow_primitive::{compensation, taps, triple_grid};
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use serde_json::{json, Value};

pub fn integer(n: &BigUint) -> Value {
    n.to_u64().map_or_else(|| Value::String(n.to_string()), Value::from)
}

// Primary phases are CP; every nested slice phase is CCP. The latter
// includes the controlled grid and all compensation and overflow taps.
#[derive(Default)]
pub struct Census {
    tof: BigUint,
    ands: BigUint,
    peak: u32,
    cnot: BigUint,
    phase: BigUint,
    linear: BigUint,
    leaves: BigUint,
    correction: BigUint,
    correction_lin: BigUint,
    borrowed: BigUint,
    masked: BigUint,
    adders: BigUint,
}

impl Census {
    pub fn departure_return(&mut self, side: &Side, calls: &BigUint) {
        self.tof += calls * side.tof;
        self.ands += calls * side.ands;
        self.peak = self.peak.max(side.peak);
        self.cnot += calls * side.cnot;
        self.borrowed += calls * side.borrowed;
        self.masked += calls * side.masked;
        self.adders += calls * side.adders;
    }

    pub fn tap(&mut self, blocks: u32, partners: u32, calls: &BigUint) {
        let (phase, lin) = taps(blocks, partners);
        self.phase += calls * phase;
        self.linear += calls * lin;
    }

    pub fn compensate(&mut self, width: u32, signed: bool, calls: &BigUint) {
        let (phase, lin) = compensation(width, signed);
        let p = calls * phase;
        let l = calls * lin;
        self.phase += &p;
        self.linear += &l;
        self.correction += p;
        self.correction_lin += l;
    }

    pub fn leaf(&mut self, width: u32, triple: bool, controlled: bool, calls: &BigUint) {
        if triple {
            let (cp, cnot) = triple_grid(width);
            self.phase += calls * cp;
            self.cnot += calls * cnot;
        } else {
            self.tap(width, width, calls);
            if controlled {
                self.linear += calls;
            }
        }
        self.leaves += calls;
    }
}

pub fn receipt(primary: Census, slices: Census, per_axis: BigUint, roots: Value,
               triple: bool, tree: bool, adder: AdderChoice) -> Result<Value, String> {
    let tof = &primary.tof + &slices.tof;
    let ands = &primary.ands + &slices.ands;
    // Adders run one at a time; a Gidney adder's carries are the only clean qubits.
    let adder_peak = primary.peak.max(slices.peak);
    let cnot = &primary.cnot + &slices.cnot;
    let cp = &primary.phase;
    let ccp = &slices.phase;
    let toffoli = &tof + ccp * 2u32;
    let clifford = &cnot + (cp + ccp) * 2u32;
    let rotations = cp * 3u32 + ccp * 5u32;
    let base = (&toffoli + &ands) * 4u32;
    let r = rotations.to_f64().ok_or("rotation count outside FIT range")?;
    let eps = 0.005 / r.max(1.0);
    let rate = (3.075 * (1.0 / eps).log2() + 0.86).max(1.0);
    let t = base.to_f64().ok_or("base outside FIT range")? + r * rate;
    let mut result = json!({
        "Q": (if triple { 6144 } else { 4096 }) + u64::from(adder_peak),
        "adder": adder.id(),
        "adder_peak": adder_peak,
        "T": t, "T_kind": if t.is_finite() { "FIT" } else { "FIT_OVERFLOW" },
        "base": integer(&base), "rotation_eps": eps, "ts_per_rotation": rate,
        "counts": {"and":integer(&ands), "toffoli":integer(&toffoli), "cswap":0, "t":0,
                   "rotation":integer(&rotations), "clifford":integer(&clifford),
                   "measurement":0, "cnot":integer(&clifford)},
        "leaf_calls": integer(&primary.leaves),
        "primitive_census": {
            "TOF":integer(&tof), "AND":integer(&ands), "CNOT":integer(&cnot), "CP":integer(cp), "CCP":integer(ccp),
            "LIN":integer(&(&primary.linear + &slices.linear)),
            "NL":integer(&(&primary.leaves + &slices.leaves))
        },
        "compensation": {"CP":integer(&primary.correction), "CCP":integer(&slices.correction),
                         "LIN":integer(&(&primary.correction_lin + &slices.correction_lin))},
        "internal_borrow": {
            "borrowed_bits":integer(&(&primary.borrowed + &slices.borrowed)),
            "masked_source_bits":integer(&(&primary.masked + &slices.masked)),
            "adders_with_cleanup":integer(&(&primary.adders + &slices.adders))
        },
        "scope": {
            "commit":"2ed81b01373a31d4f99a0c651d68d4dfb4b669f2",
            "model":if triple { "shave-site-ptp/v1" } else { "shave-site/v1" },
            "route":if triple { "PTP bands" } else if tree { "PP tree" } else { "PP bands" },
            "n":2048, "delta":0.01, "currency":"lean", "borrow":"internal",
            "controlledTaps":"ccp", "tapMerging":false, "leaf_calls":"primary only",
            "children":if triple { "U (PTP, sign flags); S (slices)" } else { "S" },
            "basis":"single signed logical product; point law; board Q; no circuit or whole-price proof",
            "executed":false
        }
    });
    if triple {
        result["slices"] = json!({
            "policy":"AfPp2048",
            "canonicalDigest":"3c279a910de9d88efc81354c0f58cbb47c32d8eec18fb7e95b27c3de19766090",
            "overflow_calls_per_axis":integer(&per_axis),
            "signed_pp_roots_by_width":roots,
            "primitive_census": {"TOF":integer(&slices.tof), "AND":integer(&slices.ands), "CNOT":integer(&slices.cnot),
                "CP":0, "CCP":integer(ccp), "LIN":integer(&slices.linear), "NL":integer(&slices.leaves)}
        });
    }
    Ok(result)
}
