//! Common readout adapter and allocation fold. No comparator recomputes or
//! reconstructs another comparator's ledger to acquire its tail requirements.
use super::{fourier, Result, Tail, Unit};
use serde_json::{json, Value};

pub struct Readout {
    active: u64,
    reserve: u64,
    row: Option<Value>,
}

impl Readout {
    pub fn bind(roles: &Value, m: u64, tail: Tail) -> Result<Self> {
        Self::bind_with(roles, m, tail, &mut None)
    }

    pub(super) fn bind_with(
        roles: &Value,
        m: u64,
        tail: Tail,
        drivers: &mut Option<fourier::Drivers<'_>>,
    ) -> Result<Self> {
        if m == 0 || roles.get("exponent").is_some() != (tail == Tail::Split) {
            return Err("readout signature".into());
        }
        let active = if tail == Tail::Feedback { 1 } else { m };
        let (reserve, row) = match tail {
            Tail::External => (0, None),
            Tail::Feedback => {
                let feedback = Unit {
                    rotations: 1u32.into(),
                    reference: json!({"kernel":"one_rotation","recycled_control":true}),
                    ..Unit::default()
                };
                (0, Some(feedback.part("feedback", u128::from(m - 1))))
            }
            Tail::Split => {
                let (row, reserve) = fourier::compile(drivers, "exponent", &roles["exponent"], m, 1)?;
                (reserve, Some(row))
            }
        };
        Ok(Self {
            active,
            reserve,
            row,
        })
    }

    pub fn capacity(&self) -> u64 {
        self.reserve
    }

    pub fn finish(
        self,
        mut parts: Vec<Value>,
        active: &[(&str, u64)],
        reserves: &[(&str, &str, u64, u64)],
        scratch: u64,
    ) -> Result<Value> {
        // Preserve the I1 order of the logical rows. The physical call order
        // is specified by the program, not by this cost presentation.
        if let Some(row) = self.row {
            let at = parts
                .iter()
                .position(|r| r["role"] == "scratch")
                .ok_or("missing comparator")?;
            parts.insert(at, row);
        }
        let mut live = 0;
        let mut serial = 1;
        for row in &parts {
            live = live.max(row["phase_extra"].as_u64().ok_or("missing peak")?);
            if let Some(amount) = row["reference"].get("serial_workspace") {
                serial = serial.max(amount.as_u64().ok_or("invalid serial requirement")?);
            }
        }
        let mut windows = json!({});
        let mut cursor = 0u64;
        let mut allocate = |name: &str, size: u64| -> Result<u64> {
            let end = cursor.checked_add(size).ok_or("layout overflow")?;
            windows[name] = json!([cursor, end]);
            cursor = end;
            Ok(end)
        };
        for &(key, size) in active {
            allocate(key, size)?;
        }
        let registers = allocate("exponent", self.active)?;
        let mut needs = json!({});
        for &(key, window, need, floor) in reserves {
            needs[key] = json!(need);
            allocate(window, need.max(floor))?;
        }
        needs["exponent"] = json!(self.reserve);
        allocate("exponent_reserve", self.reserve)?;
        let q_live = registers.checked_add(live).ok_or("live overflow")?;
        let q = cursor
            .checked_add(serial)
            .ok_or("serial overflow")?
            .max(q_live);
        windows["serial_temporaries"] = json!([cursor, q]);
        Ok(
            json!({"registers":registers,"scratch":scratch,"reserve_need":needs,
            "live_extra":live,"disjoint_extra":q-registers,"Q_live":q_live,"Q_disjoint":q,
            "disjoint_half_open":windows,"parts":parts,
            "register_convention":"data includes carry; additional reserves; excludes synthesis ancilla"}),
        )
    }
}

/// Multi-register readout adapter supporting coherent `⊗_j IQFT_{m_j}`,
/// 1-wire sequential semiclassical, and `k`-wire interleaved semiclassical (`M - d` feedback, 0 cross-register).
pub struct ReadoutMulti {
    widths: Vec<u64>,
    control_wires: u64,
    reserves: Vec<u64>,
    rows: Vec<Value>,
    measured: bool,
}

impl ReadoutMulti {
    pub fn bind(roles: &Value, spec: &forshor_schema::ExponentSpec, tail: Tail) -> Result<Self> {
        Self::bind_with(roles, spec, tail, &mut None)
    }

    pub(super) fn bind_with(
        roles: &Value,
        spec: &forshor_schema::ExponentSpec,
        tail: Tail,
        drivers: &mut Option<fourier::Drivers<'_>>,
    ) -> Result<Self> {
        if spec.widths.is_empty() || spec.total_rounds() == 0 {
            return Err("readout signature".into());
        }
        if (tail == Tail::Feedback) != spec.is_measured() {
            return Err("readout mode mismatch".into());
        }
        let d = spec.widths.len();
        let (reserves, rows) = match tail {
            Tail::External => (vec![0u64; d], Vec::new()),
            Tail::Feedback => {
                let fb = spec.feedback_rotations();
                let feedback = Unit {
                    rotations: 1u32.into(),
                    reference: json!({
                        "kernel": "one_rotation",
                        "recycled_control": true,
                        "control_wires": spec.control_wires(),
                        "num_registers": d,
                        "cross_register_feedback": 0
                    }),
                    ..Unit::default()
                };
                (vec![0u64], vec![feedback.part("feedback", u128::from(fb))])
            }
            Tail::Split => {
                let mut res = Vec::with_capacity(d);
                let mut out_rows = Vec::with_capacity(d);
                for (j, &m_j) in spec.widths.iter().enumerate() {
                    let specific = format!("exponent_{j}");
                    let (role_key, role_req) = if let Some(req) = roles.get(&specific) {
                        (specific.as_str(), req)
                    } else if let Some(req) = roles.get("exponent") {
                        if d == 1 {
                            ("exponent", req)
                        } else {
                            (specific.as_str(), req)
                        }
                    } else {
                        return Err("missing exponent role".into());
                    };
                    let (row, reserve) =
                        fourier::compile_as(drivers, "exponent", role_key, role_req, m_j, 1)?;
                    res.push(reserve);
                    out_rows.push(row);
                }
                (res, out_rows)
            }
        };
        Ok(Self {
            widths: spec.widths.clone(),
            control_wires: spec.control_wires(),
            reserves,
            rows,
            measured: spec.is_measured(),
        })
    }

    pub fn capacities(&self) -> &[u64] {
        &self.reserves
    }

    pub fn finish(
        self,
        mut parts: Vec<Value>,
        active: &[(&str, u64)],
        reserves: &[(&str, &str, u64, u64)],
        scratch: u64,
        spec: &forshor_schema::ExponentSpec,
    ) -> Result<Value> {
        if !self.rows.is_empty() {
            let at = parts
                .iter()
                .position(|r| r["role"] == "scratch")
                .ok_or("missing comparator")?;
            for (offset, row) in self.rows.into_iter().enumerate() {
                parts.insert(at + offset, row);
            }
        }
        let mut live = 0u64;
        let mut serial = 1u64;
        for row in &parts {
            live = live.max(row["phase_extra"].as_u64().ok_or("missing peak")?);
            if let Some(amount) = row["reference"].get("serial_workspace") {
                serial = serial.max(amount.as_u64().ok_or("invalid serial requirement")?);
            }
        }
        let mut windows = json!({});
        let mut cursor = 0u64;
        let mut allocate = |name: &str, size: u64| -> Result<u64> {
            let end = cursor.checked_add(size).ok_or("layout overflow")?;
            windows[name] = json!([cursor, end]);
            cursor = end;
            Ok(end)
        };
        for &(key, size) in active {
            allocate(key, size)?;
        }
        let registers = if self.measured || self.widths.len() == 1 {
            allocate("exponent", self.control_wires)?
        } else {
            let mut end = 0u64;
            for (j, &m_j) in self.widths.iter().enumerate() {
                end = allocate(&format!("exponent_{j}"), m_j)?;
            }
            end
        };
        let mut needs = json!({});
        for &(key, window, need, floor) in reserves {
            needs[key] = json!(need);
            allocate(window, need.max(floor))?;
        }
        if self.measured || self.widths.len() == 1 {
            let r0 = self.reserves.first().copied().unwrap_or(0);
            needs["exponent"] = json!(r0);
            allocate("exponent_reserve", r0)?;
        } else {
            for (j, &r_j) in self.reserves.iter().enumerate() {
                let k = format!("exponent_{j}");
                needs[&k] = json!(r_j);
                allocate(&format!("{k}_reserve"), r_j)?;
            }
        }
        let q_live = registers.checked_add(live).ok_or("live overflow")?;
        let q = cursor
            .checked_add(serial)
            .ok_or("serial overflow")?
            .max(q_live);
        windows["serial_temporaries"] = json!([cursor, q]);
        Ok(json!({
            "registers": registers,
            "scratch": scratch,
            "reserve_need": needs,
            "live_extra": live,
            "disjoint_extra": q - registers,
            "Q_live": q_live,
            "Q_disjoint": q,
            "disjoint_half_open": windows,
            "parts": parts,
            "exponent_spec": spec.to_manifest(),
            "register_convention": "data includes carry; additional reserves; excludes synthesis ancilla"
        }))
    }
}
