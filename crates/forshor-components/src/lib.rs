//! Layer 2 Algebraic Component Contracts, Quantum Subroutine Contracts & Unified `BoardProvider` Registry.
//! Zero sibling-provider coupling.
#![forbid(unsafe_code)]

pub mod adapters;
pub mod adder_choice;
pub mod design_spec_traits;
pub use design_spec_traits::{AdderSlot, AdderSlotOutput, QromSlot, QromSlotOutput};

pub mod lookup_encoding_slot;
pub use lookup_encoding_slot::*;

pub mod modmul_slot;
pub use modmul_slot::*;

pub mod multiplier_slot;
pub use multiplier_slot::{
    slot_refusal, validate_multiplier_output, MultiplierSlotOutput, MultiplierSlotRequest,
    MultiplierTopologyProvider, MultiplierTopologyRegistry,
};

pub mod node_cost;
pub use node_cost::{Ctx, NodeCostProvider, NodePrice, NodeShape, Registry};

pub mod quantum_subroutine;
pub use quantum_subroutine::*;

pub mod window_schedule_slot;
pub use window_schedule_slot::*;

pub mod universal_traits;
pub use universal_traits::{
    symbolic_report_to_cert, AdderFamily, AdderProvider, AdderRequest, ModExpGroupDomain,
    ModExpSlotProvider, ModExpSlotRequest, QftReadoutProvider, QftReadoutReport, QftReadoutRequest,
    MergedRedefinition, MergedSlice, MergedStep, MergedWindowPlan, QromLookupProvider,
    QromLookupRequest, QromLookupVariant, TableFamily, TableShape, TraceVerificationCert,
    TraceVerifierKind, TraceVerifierProvider, TypedSubroutineProvider, UnlookupPhaseFixupProvider,
    UnlookupRequest, UnlookupVariant, WindowSiteDims, WindowSiteRequest, WindowSiteRole,
    SubroutineIrEmit,
    ANF_N_DEPENDENT_CODE, ANF_N_DEPENDENT_MESSAGE, N_INDEPENDENT_FAMILY_FIX,
    SUBROUTINE_CERT_SCHEMA, TABLE_DIGEST_CODE, TABLE_DIGEST_FIX, TABLE_DIGEST_MESSAGE,
    WINDOWED_CATALOG_WIDTH_CODE, WINDOWED_CATALOG_WIDTH_FIX, WINDOWED_CATALOG_WIDTH_MESSAGE,
};
pub use universal_traits::table_digest_well_formed;

use forshor_schema::BoardMetadata;

/// Unified Layer-2 Board Provider Registration Seam.
/// Onboarding any new algorithm/gadget family implements this single trait inside an
/// isolated provider crate and adds ONE registry line — zero generic-consumer edits.
pub trait BoardProvider {
    fn board_name(&self) -> &'static str;
    fn metadata(&self) -> BoardMetadata;
    fn evaluate_json(&self, data: &serde_json::Value) -> serde_json::Value;
}

/// Deterministic registry of isolated `BoardProvider` implementations.
#[derive(Default)]
pub struct BoardRegistry {
    providers: Vec<Box<dyn BoardProvider>>,
}

impl BoardRegistry {
    pub fn new() -> Self {
        Self {
            providers: Vec::new(),
        }
    }

    pub fn register(&mut self, provider: Box<dyn BoardProvider>) {
        self.providers.push(provider);
    }

    pub fn find(&self, board: &str) -> Option<&dyn BoardProvider> {
        self.providers
            .iter()
            .find(|p| p.board_name() == board)
            .map(|p| p.as_ref())
    }

    pub fn dispatch(&self, board: &str, data: &serde_json::Value) -> Option<serde_json::Value> {
        self.find(board).map(|p| p.evaluate_json(data))
    }

    pub fn list_metadata(&self) -> Vec<BoardMetadata> {
        self.providers.iter().map(|p| p.metadata()).collect()
    }
}
