//! `AdderChoice` selects the adder slot provider. The plain enum lives in
//! `forshor_schema` so the pricing crates below this layer can name it;
//! resolving it to a registered provider happens here.
pub use forshor_schema::adder_choice::AdderChoice;
use forshor_schema::{Refusal, RefusalClass};

use crate::AdderSlot;

/// Provider id each choice looks up. The dirty-target adder registers once and
/// reads its declared variant from the choice.
pub fn slot_id(choice: AdderChoice) -> &'static str {
    choice.id()
}

pub trait AdderChoiceSlot {
    fn slot<'a>(
        &self,
        slots: &dyn Fn(&str) -> Option<&'a dyn AdderSlot>,
    ) -> Result<&'a dyn AdderSlot, Refusal>;
}

impl AdderChoiceSlot for AdderChoice {
    fn slot<'a>(
        &self,
        slots: &dyn Fn(&str) -> Option<&'a dyn AdderSlot>,
    ) -> Result<&'a dyn AdderSlot, Refusal> {
        slots(slot_id(*self)).ok_or_else(|| {
            Refusal::new(
                "adder_unavailable",
                RefusalClass::Unsupported,
                format!("rule: no provider is registered for adder {}. fix: choose cuccaro or gidney", self.id()),
            )
        })
    }
}
