//! Layer-5 composition root for Layer-2 `QuantumSubroutineProvider` registry
//! (consumed by `refine`, `qft`, `comp_plan`, and `compose` overlays).
#![forbid(unsafe_code)]

use forshor_components::{
    QuantumSubroutineProvider, QuantumSubroutineRegistry, SubroutineRefusal,
};
use forshor_provider_phase_baseline::BaselinePhaseArithProvider;
use forshor_provider_phase_ext::ExtPhaseArithProvider;
use serde_json::{json, Value};

pub fn refusal_json(stage: &str, code: &str, reason: impl Into<String>) -> Value {
    let msg = reason.into();
    json!({
        "ok": false,
        "stage": stage,
        "state": "refused",
        "reason": code,
        "refusal": {
            "code": code,
            "class": "REJECTION",
            "reason": msg,
        }
    })
}

pub fn subroutine_refusal_json(stage: &str, err: &SubroutineRefusal) -> Value {
    refusal_json(stage, err.code(), err.to_string())
}

pub fn cache_refusal_json(r: &forshor_schema::Refusal) -> Value {
    json!({
        "ok": false,
        "stage": "cache",
        "state": "refused",
        "reason": r.code,
        "refusal": r,
    })
}

/// Build the canonical Layer-2 `QuantumSubroutineRegistry`.
/// Registers `ExtPhaseArithProvider` alongside host baseline with ZERO consumer edits.
pub fn build_registry(disabled: &[String]) -> QuantumSubroutineRegistry {
    let mut reg = QuantumSubroutineRegistry::new();
    reg.register(Box::new(BaselinePhaseArithProvider::new()));
    reg.register(Box::new(ExtPhaseArithProvider::new()));
    for key in disabled {
        if !reg.disable(key) {
            reg.register_disabled(key.clone());
        }
    }
    reg
}

/// Resolve a provider key; under `--features trap-forbidden-paths`, invoking a disabled provider
/// traps immediately via that provider's `FORBIDDEN_PATH_REACHED` panic hook.
pub fn resolve_provider<'a>(
    reg: &'a QuantumSubroutineRegistry,
    provider_key: &str,
) -> std::result::Result<&'a dyn QuantumSubroutineProvider, SubroutineRefusal> {
    match reg.resolve(provider_key) {
        Ok(p) => Ok(p),
        Err(SubroutineRefusal::Disabled { key }) => {
            #[cfg(feature = "trap-forbidden-paths")]
            {
                match key.as_str() {
                    "baseline_phase_arith" => {
                        forshor_provider_phase_baseline::trap_unselected_provider(
                            "disabled baseline_phase_arith invoked",
                        )
                    }
                    "ext_phase_arith" => {
                        forshor_provider_phase_ext::trap_unselected_provider(
                            "disabled ext_phase_arith invoked",
                        )
                    }
                    _ => forshor_components::trap_forbidden_subroutine_path(
                        "disabled quantum subroutine provider invoked",
                    ),
                }
            }
            #[cfg(not(feature = "trap-forbidden-paths"))]
            {
                Err(SubroutineRefusal::Disabled { key })
            }
        }
        Err(e) => Err(e),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn registry_resolves_baseline_and_ext_and_respects_disabled() {
        let reg = build_registry(&[]);
        assert_eq!(
            resolve_provider(&reg, "baseline_phase_arith").unwrap().key(),
            "baseline_phase_arith"
        );
        assert_eq!(
            resolve_provider(&reg, "ext_phase_arith").unwrap().key(),
            "ext_phase_arith"
        );

        #[cfg(not(feature = "trap-forbidden-paths"))]
        {
            let disabled = build_registry(&["ext_phase_arith".to_string()]);
            assert_eq!(
                resolve_provider(&disabled, "ext_phase_arith")
                    .err()
                    .unwrap()
                    .code(),
                "E:provider-disabled"
            );
        }
    }
}
