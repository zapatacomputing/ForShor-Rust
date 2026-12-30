//! Local arithmetic on the same exact-width routes as the immutable H1 census.
//! Only executed operations contribute; a nonshrinking proposal is a leaf.
use super::{fold, table::Table, Result, Route};
use forshor_schema::PricedAdder;
use serde_json::Value;
use std::collections::{BTreeSet, HashMap};

#[derive(Clone, Default)]
pub(super) struct Arithmetic {
    pub count: u64,
    pub removed: u64,
    pub replacement: u64,
    pub serial: u64,
    pub peak: u64,
    pub active_bands: BTreeSet<usize>,
}

impl Arithmetic {
    pub fn include(&mut self, part: Self, copies: u64) -> Result<()> {
        let add = |old: u64, unit: u64| {
            unit.checked_mul(copies)
                .and_then(|v| old.checked_add(v))
                .ok_or("arithmetic census overflow")
        };
        self.count = add(self.count, part.count)?;
        self.removed = add(self.removed, part.removed)?;
        self.replacement = add(self.replacement, part.replacement)?;
        self.serial = self.serial.max(part.serial);
        self.peak = self.peak.max(part.peak);
        self.active_bands.extend(part.active_bands);
        Ok(())
    }
}

pub(super) struct Choices {
    pub signed: bool,
    pub scratch: bool,
    pub sliced: bool,
    /// Price additions with this adder (Cuccaro is the default).
    pub adder: PricedAdder,
    shifts: Vec<Vec<u64>>,
    bands: HashMap<(u64, u64), Arithmetic>,
    widths: HashMap<(usize, u64, u64), (u64, Vec<u64>)>,
}

impl Choices {
    // Called after B1.5 validation. A shifted Add and Subtract
    // have the same T tariff; retain repeated shifts, not just distinct ones.
    pub fn new(request: &Value, signed: bool) -> Result<Self> {
        let sliced = request["sliced_add"] == true;
        let mut shifts = Vec::new();
        if sliced {
            for band in request["bands"].as_array().ok_or("expected PP bands")? {
                let mut entries = Vec::new();
                for op in band["ops"].as_array().ok_or("expected PP operations")? {
                    if op[0] == 3 && op[4] != 0 {
                        entries.push(op[4].as_u64().ok_or("expected adder shift")?);
                    }
                }
                shifts.push(entries);
            }
        }
        Ok(Self {
            signed,
            scratch: request["scratch_negation"] == true,
            sliced,
            adder: PricedAdder::priced(request.get("adder")).ok_or("adder")?,
            shifts,
            bands: HashMap::new(),
            widths: HashMap::new(),
        })
    }

    pub fn product(
        &mut self,
        tables: &[Table],
        route: &Route,
        x: u64,
        z: u64,
        depth: usize,
    ) -> Result<Arithmetic> {
        if !self.scratch && !self.sliced {
            return Ok(Arithmetic::default());
        }
        if depth > 64 {
            return Err("arithmetic recursion depth limit".into());
        }
        let leaf = Arithmetic {
            peak: if self.signed { fold::signed_need(x, z) } else { fold::product_need(x, z) },
            ..Arithmetic::default()
        };
        let (index, children) = match route {
            Route::Leaf => return Ok(leaf),
            Route::Bands => {
                if let Some(result) = self.bands.get(&(x, z)) {
                    return Ok(result.clone());
                }
                let Some(i) = tables.iter().position(|t| t.threshold <= x.max(z)) else {
                    return Ok(leaf);
                };
                (i, None)
            }
            Route::Node(i, children) => (*i, Some(children)),
        };
        let table = &tables[index];
        let (w, narrow) = self
            .widths
            .entry((index, x, z))
            .or_insert_with(|| table.widths(x, z))
            .clone();
        if w >= x.max(z) {
            return Ok(leaf);
        }

        // Both operands execute the row. Local products fit u64 by the
        // 2^20 width and 65536-op limits. Recursive totals are checked.
        let mut out = Arithmetic::default();
        if self.scratch && table.negates > 0 {
            out.count = 2 * table.negates;
            out.removed = 4 * out.count * fold::negate(w);
            out.replacement = 4 * out.count * (2 * w - 3);
            out.serial = w + 1;
        } else if self.sliced {
            // #397 sliced_add_overlay: even a one-bit remainder costs zero T.
            let shifts = &self.shifts[index];
            out.count = 2 * shifts.len() as u64;
            // Same adder circuit as the unsliced census, at the effective width.
            let units = |e: u64| fold::add_circuit(e, self.adder).0;
            out.removed = 4 * out.count * units(w);
            out.replacement = 8 * shifts
                .iter()
                .map(|s| units(w.saturating_sub(*s)))
                .sum::<u64>();
            out.serial = shifts
                .iter()
                .map(|s| fold::add_circuit(w.saturating_sub(*s), self.adder).1)
                .max()
                .unwrap_or(0);
        }
        if out.count > 0 {
            out.active_bands.insert(index);
        }
        let add_anc = if table.adds > 0 { fold::add_circuit(w, self.adder).1 } else { 0 };
        let neg_q = if table.negates > 0 { fold::negate_qubits(w) } else { 0 };
        out.peak = out.serial.max(add_anc).max(neg_q);
        if let Some(children) = children {
            // Checkpoint narrowing affects the children, never the row itself.
            for (child, side) in children.iter().zip(narrow) {
                out.include(self.product(tables, child, side, side, depth + 1)?, 1)?;
            }
        } else {
            out.include(
                self.product(tables, route, w, w, depth + 1)?,
                2 * table.k - 1,
            )?;
        }
        // Limb growth persists into children. Row scratch does not.
        out.peak += 2 * table.k * w - x - z;
        if children.is_none() {
            self.bands.insert((x, z), out.clone());
        }
        Ok(out)
    }
}
