//! Layer-2 Quantum Subroutine Provider API Contract.
//! Pure integer / dyadic arithmetic — zero unsafe code, zero floating-point types.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use forshor_schema::{Refusal, RefusalClass};

/// Panic-trap helper active ONLY when compiled with `--features trap-forbidden-paths`.
#[cfg(feature = "trap-forbidden-paths")]
pub fn trap_forbidden_subroutine_path(reason: &str) -> ! {
    panic!("FORBIDDEN_PATH_REACHED(forshor-components): {}", reason);
}

#[cfg(not(feature = "trap-forbidden-paths"))]
#[inline]
pub fn trap_forbidden_subroutine_path(_reason: &str) {}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SubroutineDirection {
    Forward,
    Adjoint,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ControlMode {
    Uncontrolled,
    CoherentControl { ctrl_wire: u32 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SubroutineKind {
    QftPhaseBlock,
    ControlledModMulStep,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct SubroutineRequest {
    pub kind: SubroutineKind,
    pub direction: SubroutineDirection,
    pub control: ControlMode,
    pub target_wires: Vec<u32>,
    pub work_wires: Vec<u32>,
    pub ancilla_wires: Vec<u32>,
    pub angle_num: i64,
    pub angle_den_exp: u32,
    pub modulus: u64,
    pub multiplier: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ElementaryGate {
    H(u32),
    X(u32),
    Z(u32),
    S(u32),
    Sdg(u32),
    T(u32),
    Tdg(u32),
    PhaseDyadic { wire: u32, num: i64, den_exp: u32 },
    Cx { ctrl: u32, target: u32 },
    Cz { ctrl: u32, target: u32 },
    CPhaseDyadic { ctrl: u32, target: u32, num: i64, den_exp: u32 },
    Ccx { ctrl0: u32, ctrl1: u32, target: u32 },
    Swap { a: u32, b: u32 },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SubroutinePlan {
    pub provider_id: &'static str,
    pub implementation_rev: &'static str,
    pub direction: SubroutineDirection,
    pub control: ControlMode,
    pub gates: Vec<ElementaryGate>,
    pub live_q: u64,
    pub disjoint_q: u64,
    pub ancilla_used: u64,
    pub t_exact: u64,
    pub toffoli_count: u64,
    pub rotation_count: u64,
    pub clifford_count: u64,
    pub error_units_2_128: u128,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SubroutineBinding {
    pub provider_key: String,
    pub provider_id: String,
    pub implementation_rev: String,
    pub kind: SubroutineKind,
    pub direction: SubroutineDirection,
    pub control: ControlMode,
    pub request_sha256: String,
    pub resolved_program_sha256: String,
    pub binding_sha256: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "refusal_kind", rename_all = "snake_case")]
pub enum SubroutineRefusal {
    Unknown { key: String },
    Disabled { key: String },
    UnsupportedKind { key: String, kind: SubroutineKind },
    WireCollision { wire: u32 },
    OutOfScopeWire { wire: u32 },
    InvalidRequest { reason: String },
    CountMismatch { field: &'static str, declared: u64, observed: u64 },
    DirtyAncilla { wire: u32 },
    GlobalPhaseViolation { detail: String },
    UnitaryMismatch { detail: String },
    DirectionMismatch { expected: SubroutineDirection, observed: SubroutineDirection },
    ControlMismatch { expected: ControlMode, observed: ControlMode },
}

impl SubroutineRefusal {
    pub fn code(&self) -> &'static str {
        match self {
            Self::Unknown { .. } => "E:provider-unknown",
            Self::Disabled { .. } => "E:provider-disabled",
            Self::UnsupportedKind { .. } => "E:provider-unsupported-kind",
            Self::WireCollision { .. } => "E:wire-collision",
            Self::OutOfScopeWire { .. } => "E:out-of-scope-wire",
            Self::InvalidRequest { .. } => "E:invalid-subroutine-request",
            Self::CountMismatch { .. } => "E:count-mismatch",
            Self::DirtyAncilla { .. } => "E:dirty-ancilla",
            Self::GlobalPhaseViolation { .. } => "E:global-phase-violation",
            Self::UnitaryMismatch { .. } => "E:unitary-mismatch",
            Self::DirectionMismatch { .. } => "E:direction-mismatch",
            Self::ControlMismatch { .. } => "E:control-mismatch",
        }
    }

    pub fn to_refusal(&self) -> Refusal {
        Refusal::new(self.code(), RefusalClass::Rejection, self.to_string())
    }
}

impl fmt::Display for SubroutineRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unknown { key } => write!(f, "unknown quantum subroutine provider '{}'", key),
            Self::Disabled { key } => write!(f, "disabled quantum subroutine provider '{}'", key),
            Self::UnsupportedKind { key, kind } => {
                write!(f, "provider '{}' does not support {:?}", key, kind)
            }
            Self::WireCollision { wire } => write!(f, "duplicate/colliding wire {}", wire),
            Self::OutOfScopeWire { wire } => write!(f, "gate references out-of-scope wire {}", wire),
            Self::InvalidRequest { reason } => write!(f, "invalid subroutine request: {}", reason),
            Self::CountMismatch { field, declared, observed } => write!(
                f,
                "resource count mismatch for '{}': declared={}, observed={}",
                field, declared, observed
            ),
            Self::DirtyAncilla { wire } => {
                write!(f, "ancilla wire {} not restored to |0>", wire)
            }
            Self::GlobalPhaseViolation { detail } => {
                write!(f, "global phase violation: {}", detail)
            }
            Self::UnitaryMismatch { detail } => write!(f, "unitary mismatch: {}", detail),
            Self::DirectionMismatch { expected, observed } => {
                write!(f, "direction mismatch: expected {:?}, got {:?}", expected, observed)
            }
            Self::ControlMismatch { expected, observed } => {
                write!(f, "control mode mismatch: expected {:?}, got {:?}", expected, observed)
            }
        }
    }
}

impl std::error::Error for SubroutineRefusal {}

pub trait QuantumSubroutineProvider: Send + Sync {
    fn key(&self) -> &'static str;
    fn provider_id(&self) -> &'static str;
    fn implementation_rev(&self) -> &'static str;
    fn supports(&self, kind: SubroutineKind) -> bool;
    fn synthesize(&self, req: &SubroutineRequest) -> Result<SubroutinePlan, SubroutineRefusal>;
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    let d = Sha256::digest(bytes);
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{:02x}", b));
    }
    s
}

pub fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl ElementaryGate {
    pub fn visit_wires(&self, mut f: impl FnMut(u32)) {
        match *self {
            Self::H(w)
            | Self::X(w)
            | Self::Z(w)
            | Self::S(w)
            | Self::Sdg(w)
            | Self::T(w)
            | Self::Tdg(w)
            | Self::PhaseDyadic { wire: w, .. } => f(w),
            Self::Cx { ctrl, target }
            | Self::Cz { ctrl, target }
            | Self::CPhaseDyadic { ctrl, target, .. } => {
                f(ctrl);
                f(target);
            }
            Self::Ccx { ctrl0, ctrl1, target } => {
                f(ctrl0);
                f(ctrl1);
                f(target);
            }
            Self::Swap { a, b } => {
                f(a);
                f(b);
            }
        }
    }

    pub fn duplicate_wire(&self) -> Option<u32> {
        match *self {
            Self::Cx { ctrl, target }
            | Self::Cz { ctrl, target }
            | Self::CPhaseDyadic { ctrl, target, .. }
                if ctrl == target =>
            {
                Some(ctrl)
            }
            Self::Swap { a, b } if a == b => Some(a),
            Self::Ccx { ctrl0, ctrl1, target } => {
                if ctrl0 == ctrl1 || ctrl0 == target {
                    Some(ctrl0)
                } else if ctrl1 == target {
                    Some(ctrl1)
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

impl SubroutineRequest {
    pub fn all_wires_checked(&self) -> Result<BTreeSet<u32>, SubroutineRefusal> {
        let mut seen = BTreeSet::new();
        for &w in &self.target_wires {
            if !seen.insert(w) {
                return Err(SubroutineRefusal::WireCollision { wire: w });
            }
        }
        for &w in &self.work_wires {
            if !seen.insert(w) {
                return Err(SubroutineRefusal::WireCollision { wire: w });
            }
        }
        for &w in &self.ancilla_wires {
            if !seen.insert(w) {
                return Err(SubroutineRefusal::WireCollision { wire: w });
            }
        }
        if let ControlMode::CoherentControl { ctrl_wire } = self.control {
            if !seen.insert(ctrl_wire) {
                return Err(SubroutineRefusal::WireCollision { wire: ctrl_wire });
            }
        }
        Ok(seen)
    }

    pub fn validate(&self) -> Result<BTreeSet<u32>, SubroutineRefusal> {
        let wires = self.all_wires_checked()?;
        if self.angle_den_exp > 60 {
            return Err(SubroutineRefusal::InvalidRequest {
                reason: format!("angle_den_exp {} exceeds 60", self.angle_den_exp),
            });
        }
        if self.angle_num == i64::MIN {
            return Err(SubroutineRefusal::InvalidRequest {
                reason: "angle_num i64::MIN cannot be negated cleanly".to_string(),
            });
        }
        match self.kind {
            SubroutineKind::QftPhaseBlock => {
                if self.target_wires.len() != 1 || !self.work_wires.is_empty() {
                    return Err(SubroutineRefusal::InvalidRequest {
                        reason: "QftPhaseBlock requires target_wires.len()==1 and empty work_wires"
                            .to_string(),
                    });
                }
            }
            SubroutineKind::ControlledModMulStep => {
                if self.target_wires.is_empty()
                    || self.target_wires.len() > 64
                    || self.work_wires.is_empty()
                    || self.work_wires.len() > 64
                {
                    return Err(SubroutineRefusal::InvalidRequest {
                        reason: "ControlledModMulStep requires 1..=64 target_wires and work_wires"
                            .to_string(),
                    });
                }
                if self.modulus != 0 {
                    if self.modulus < 3
                        || self.modulus % 2 == 0
                        || self.multiplier < 1
                        || self.multiplier >= self.modulus
                        || gcd_u64(self.multiplier, self.modulus) != 1
                    {
                        return Err(SubroutineRefusal::InvalidRequest {
                            reason: format!(
                                "invalid modulus/multiplier ({}, {})",
                                self.modulus, self.multiplier
                            ),
                        });
                    }
                }
            }
        }
        Ok(wires)
    }

    pub fn request_sha256(&self) -> String {
        let bytes = serde_json::to_vec(self).expect("SubroutineRequest serialization");
        sha256_hex(&bytes)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct RecountedResources {
    pub live_q: u64,
    pub disjoint_q: u64,
    pub ancilla_used: u64,
    pub t_exact: u64,
    pub toffoli_count: u64,
    pub rotation_count: u64,
    pub clifford_count: u64,
}

impl SubroutinePlan {
    pub fn program_sha256(&self) -> String {
        let bytes = serde_json::to_vec(self).expect("SubroutinePlan serialization");
        sha256_hex(&bytes)
    }

    pub fn recount(&self, req: &SubroutineRequest) -> Result<RecountedResources, SubroutineRefusal> {
        let allowed = req.validate()?;
        let anc_set: BTreeSet<u32> = req.ancilla_wires.iter().copied().collect();
        let mut anc_touched: BTreeSet<u32> = BTreeSet::new();
        let mut t_gates: u64 = 0;
        let mut toffoli_count: u64 = 0;
        let mut rotation_count: u64 = 0;
        let mut clifford_count: u64 = 0;

        for gate in &self.gates {
            if let Some(dup) = gate.duplicate_wire() {
                return Err(SubroutineRefusal::WireCollision { wire: dup });
            }
            let mut out_of_scope: Option<u32> = None;
            gate.visit_wires(|w| {
                if !allowed.contains(&w) && out_of_scope.is_none() {
                    out_of_scope = Some(w);
                }
                if anc_set.contains(&w) {
                    anc_touched.insert(w);
                }
            });
            if let Some(w) = out_of_scope {
                return Err(SubroutineRefusal::OutOfScopeWire { wire: w });
            }
            match gate {
                ElementaryGate::H(_)
                | ElementaryGate::X(_)
                | ElementaryGate::Z(_)
                | ElementaryGate::S(_)
                | ElementaryGate::Sdg(_)
                | ElementaryGate::Cx { .. }
                | ElementaryGate::Cz { .. }
                | ElementaryGate::Swap { .. } => clifford_count += 1,
                ElementaryGate::T(_) | ElementaryGate::Tdg(_) => t_gates += 1,
                ElementaryGate::Ccx { .. } => toffoli_count += 1,
                ElementaryGate::PhaseDyadic { den_exp, .. }
                | ElementaryGate::CPhaseDyadic { den_exp, .. } => {
                    if *den_exp > 62 {
                        return Err(SubroutineRefusal::InvalidRequest {
                            reason: format!("emitted gate den_exp {} exceeds 62", den_exp),
                        });
                    }
                    rotation_count += 1;
                }
            }
        }
        let ctrl_q = match req.control {
            ControlMode::Uncontrolled => 0u64,
            ControlMode::CoherentControl { .. } => 1u64,
        };
        let base_q = (req.target_wires.len() as u64) + (req.work_wires.len() as u64) + ctrl_q;
        let ancilla_used = anc_touched.len() as u64;
        let live_q = base_q + ancilla_used;
        let disjoint_q = base_q + (req.ancilla_wires.len() as u64);
        let t_exact = t_gates
            .checked_add(toffoli_count.checked_mul(7).ok_or_else(|| {
                SubroutineRefusal::InvalidRequest {
                    reason: "t_exact overflow".to_string(),
                }
            })?)
            .ok_or_else(|| SubroutineRefusal::InvalidRequest {
                reason: "t_exact overflow".to_string(),
            })?;
        Ok(RecountedResources {
            live_q,
            disjoint_q,
            ancilla_used,
            t_exact,
            toffoli_count,
            rotation_count,
            clifford_count,
        })
    }

    pub fn verify_counts(
        &self,
        req: &SubroutineRequest,
    ) -> Result<RecountedResources, SubroutineRefusal> {
        if self.direction != req.direction {
            return Err(SubroutineRefusal::DirectionMismatch {
                expected: req.direction,
                observed: self.direction,
            });
        }
        if self.control != req.control {
            return Err(SubroutineRefusal::ControlMismatch {
                expected: req.control,
                observed: self.control,
            });
        }
        let obs = self.recount(req)?;
        let checks = [
            ("toffoli_count", self.toffoli_count, obs.toffoli_count),
            ("t_exact", self.t_exact, obs.t_exact),
            ("rotation_count", self.rotation_count, obs.rotation_count),
            ("clifford_count", self.clifford_count, obs.clifford_count),
            ("ancilla_used", self.ancilla_used, obs.ancilla_used),
            ("live_q", self.live_q, obs.live_q),
            ("disjoint_q", self.disjoint_q, obs.disjoint_q),
        ];
        for (field, declared, observed) in checks {
            if declared != observed {
                return Err(SubroutineRefusal::CountMismatch {
                    field,
                    declared,
                    observed,
                });
            }
        }
        if self.error_units_2_128 != 0 {
            return Err(SubroutineRefusal::CountMismatch {
                field: "error_units_2_128",
                declared: self.error_units_2_128.min(u64::MAX as u128) as u64,
                observed: 0,
            });
        }
        Ok(obs)
    }
}

impl SubroutineBinding {
    pub fn from_resolution(
        provider: &dyn QuantumSubroutineProvider,
        req: &SubroutineRequest,
        plan: &SubroutinePlan,
    ) -> Self {
        let request_sha256 = req.request_sha256();
        let resolved_program_sha256 = plan.program_sha256();
        let preimage = serde_json::json!({
            "provider_key": provider.key(),
            "provider_id": provider.provider_id(),
            "implementation_rev": provider.implementation_rev(),
            "kind": req.kind,
            "direction": plan.direction,
            "control": plan.control,
            "request_sha256": &request_sha256,
            "resolved_program_sha256": &resolved_program_sha256,
        });
        let binding_sha256 = sha256_hex(
            &serde_json::to_vec(&preimage).expect("SubroutineBinding preimage serialization"),
        );
        Self {
            provider_key: provider.key().to_string(),
            provider_id: provider.provider_id().to_string(),
            implementation_rev: provider.implementation_rev().to_string(),
            kind: req.kind,
            direction: plan.direction,
            control: plan.control,
            request_sha256,
            resolved_program_sha256,
            binding_sha256,
        }
    }
}

#[derive(Default)]
pub struct QuantumSubroutineRegistry {
    entries: BTreeMap<String, Option<Box<dyn QuantumSubroutineProvider>>>,
}

impl QuantumSubroutineRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn register(&mut self, provider: Box<dyn QuantumSubroutineProvider>) {
        self.entries.insert(provider.key().to_string(), Some(provider));
    }

    pub fn register_disabled(&mut self, key: impl Into<String>) {
        self.entries.insert(key.into(), None);
    }

    pub fn disable(&mut self, key: &str) -> bool {
        if let Some(slot) = self.entries.get_mut(key) {
            *slot = None;
            true
        } else {
            false
        }
    }

    pub fn is_disabled(&self, key: &str) -> bool {
        matches!(self.entries.get(key), Some(None))
    }

    pub fn keys(&self) -> Vec<String> {
        self.entries.keys().cloned().collect()
    }

    pub fn active_keys(&self) -> Vec<String> {
        self.entries
            .iter()
            .filter_map(|(k, v)| v.as_ref().map(|_| k.clone()))
            .collect()
    }

    pub fn resolve(&self, key: &str) -> Result<&dyn QuantumSubroutineProvider, SubroutineRefusal> {
        match self.entries.get(key) {
            None => Err(SubroutineRefusal::Unknown { key: key.to_string() }),
            Some(None) => Err(SubroutineRefusal::Disabled { key: key.to_string() }),
            Some(Some(p)) => Ok(p.as_ref()),
        }
    }

    pub fn resolve_for(
        &self,
        key: &str,
        kind: SubroutineKind,
    ) -> Result<&dyn QuantumSubroutineProvider, SubroutineRefusal> {
        let provider = self.resolve(key)?;
        if !provider.supports(kind) {
            return Err(SubroutineRefusal::UnsupportedKind {
                key: key.to_string(),
                kind,
            });
        }
        Ok(provider)
    }

    pub fn synthesize(
        &self,
        key: &str,
        req: &SubroutineRequest,
    ) -> Result<(SubroutinePlan, SubroutineBinding), SubroutineRefusal> {
        let provider = self.resolve_for(key, req.kind)?;
        let plan = provider.synthesize(req)?;
        let _ = plan.verify_counts(req)?;
        let binding = SubroutineBinding::from_resolution(provider, req, &plan);
        Ok((plan, binding))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct DummyProvider;
    impl QuantumSubroutineProvider for DummyProvider {
        fn key(&self) -> &'static str {
            "dummy"
        }
        fn provider_id(&self) -> &'static str {
            "forshor/dummy@0.1.0"
        }
        fn implementation_rev(&self) -> &'static str {
            "dummy_v1"
        }
        fn supports(&self, kind: SubroutineKind) -> bool {
            kind == SubroutineKind::QftPhaseBlock
        }
        fn synthesize(&self, req: &SubroutineRequest) -> Result<SubroutinePlan, SubroutineRefusal> {
            let _ = req.validate()?;
            Ok(SubroutinePlan {
                provider_id: self.provider_id(),
                implementation_rev: self.implementation_rev(),
                direction: req.direction,
                control: req.control,
                gates: vec![ElementaryGate::T(req.target_wires[0])],
                live_q: 1,
                disjoint_q: 1,
                ancilla_used: 0,
                t_exact: 1,
                toffoli_count: 0,
                rotation_count: 0,
                clifford_count: 0,
                error_units_2_128: 0,
            })
        }
    }

    fn qft_req() -> SubroutineRequest {
        SubroutineRequest {
            kind: SubroutineKind::QftPhaseBlock,
            direction: SubroutineDirection::Forward,
            control: ControlMode::Uncontrolled,
            target_wires: vec![0],
            work_wires: vec![],
            ancilla_wires: vec![],
            angle_num: 1,
            angle_den_exp: 3,
            modulus: 0,
            multiplier: 0,
        }
    }

    #[test]
    fn registry_unknown_disabled_and_ok() {
        let mut reg = QuantumSubroutineRegistry::new();
        reg.register(Box::new(DummyProvider));
        reg.register_disabled("ext_phase_arith");

        assert_eq!(
            reg.resolve("missing").err(),
            Some(SubroutineRefusal::Unknown {
                key: "missing".to_string()
            })
        );
        assert_eq!(
            reg.resolve("ext_phase_arith").err(),
            Some(SubroutineRefusal::Disabled {
                key: "ext_phase_arith".to_string()
            })
        );
        let (plan, binding) = reg.synthesize("dummy", &qft_req()).expect("dummy ok");
        assert_eq!(plan.t_exact, 1);
        assert_eq!(binding.provider_key, "dummy");
        assert_eq!(binding.request_sha256.len(), 64);
        assert_eq!(binding.resolved_program_sha256.len(), 64);
        assert!(reg.disable("dummy"));
        assert_eq!(
            reg.resolve("dummy").err(),
            Some(SubroutineRefusal::Disabled {
                key: "dummy".to_string()
            })
        );
    }

    #[test]
    fn wire_collision_and_count_mismatch_refused() {
        let mut req = qft_req();
        req.control = ControlMode::CoherentControl { ctrl_wire: 0 };
        assert_eq!(
            req.validate(),
            Err(SubroutineRefusal::WireCollision { wire: 0 })
        );

        let req2 = qft_req();
        let mut plan = DummyProvider.synthesize(&req2).unwrap();
        plan.t_exact = 99;
        assert_eq!(
            plan.verify_counts(&req2),
            Err(SubroutineRefusal::CountMismatch {
                field: "t_exact",
                declared: 99,
                observed: 1
            })
        );
    }

    #[cfg(feature = "trap-forbidden-paths")]
    #[test]
    #[should_panic(expected = "FORBIDDEN_PATH_REACHED(forshor-components)")]
    fn trap_fires_under_feature() {
        trap_forbidden_subroutine_path("disabled_probe");
    }
}
