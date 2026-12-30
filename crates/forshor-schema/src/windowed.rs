//! Wire schema `forshor.windowed/v1`: a windowed modular-exponentiation design submitted
//! as `submitted.submitted_modexp` on the full board.
//!
//! The request names a run-length window schedule, a lookup choice, the three window
//! sites (U1, U2, U5), the shifted-add switch, the readout and the rotation synthesis.
//! Node-level admissibility of the schedule (widths, sum, window count) is decided by
//! the Verus kernel `forshor-kernel-windowed`; this module only parses and carries the
//! request, and declares the rule ids and messages those checks raise.
//!
//! Every enum is externally tagged (no internally tagged enums), so exact JSON numbers
//! inside a site policy pass through untouched.

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::envelope::{Refusal, RefusalClass};
use crate::ingress::pre_scan_json_object;
use crate::subroutine_ty::ExactRat;

pub const WINDOWED_SCHEMA: &str = "forshor.windowed/v1";

/// Rule: some window width lies outside the certified range.
pub const WINDOW_WIDTH_OUT_OF_RANGE: &str = "window_width_out_of_range";
/// Rule: more windows than the recovery certificate covers (`value` = `max_windows(n)`).
pub const WINDOW_COUNT_UNCERTIFIED: &str = "window_count_uncertified";
/// Rule: `Σ count·width` differs from the exponent width `2n`.
pub const WINDOW_SUM_MISMATCH: &str = "window_sum_mismatch";
/// Parse failure of a `forshor.windowed/v1` request.
pub const WINDOWED_SCHEMA_INVALID: &str = "windowed_schema_invalid";

/// Message for [`WINDOW_WIDTH_OUT_OF_RANGE`].
pub fn window_width_out_of_range_message() -> String {
    "window widths must be 9–27 bits".to_string()
}

/// Message for [`WINDOW_COUNT_UNCERTIFIED`]; `max_windows` is `max_windows(n)` from the
/// order-finding geometry.
pub fn window_count_uncertified_message(max_windows: u32) -> String {
    format!(
        "at most {max_windows} windows (158 at n = 2048): the recovery certificate covers \
         `minWindows n`–`maxWindows n`"
    )
}

/// Message for [`WINDOW_SUM_MISMATCH`].
pub fn window_sum_mismatch_message(sum: u64, exponent_bits: u64) -> String {
    format!("window widths sum to {sum} exponent bits, but the exponent has {exponent_bits}")
}

/// One run of `count` consecutive windows of `width` bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Run {
    pub count: u32,
    pub width: u8,
}

/// ANF lookup families. Wire names match the corresponding `QromLookupVariant` names
/// one-to-one; `exhaustive_truth_table` matches the ANF equivalence-certificate name.
///
/// The schema carries every family, including those whose table depends on the
/// modulus, so a provider can refuse them as a rule with a fix instead of a parse
/// error. Use [`AnfFamily::n_independent`] to tell them apart; this module never prices
/// or refuses a family.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum AnfFamily {
    UnaryShared,
    SelectSwap,
    RollingAnf,
    BilinearAnf,
    PackedZeroTail,
    /// Table depends on the modulus.
    SelectiveSkip,
    /// Participant truth table pinned by digest; depends on the modulus.
    ExhaustiveTruthTable { target_table_sha256: String },
}

impl AnfFamily {
    /// `true` for the families whose table does not depend on the modulus
    /// (`unary_shared`, `select_swap`, `rolling_anf`, `bilinear_anf`, `packed_zero_tail`).
    pub fn n_independent(&self) -> bool {
        match self {
            Self::UnaryShared
            | Self::SelectSwap
            | Self::RollingAnf
            | Self::BilinearAnf
            | Self::PackedZeroTail => true,
            Self::SelectiveSkip | Self::ExhaustiveTruthTable { .. } => false,
        }
    }
}

/// How each window's table is looked up.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum LookupChoice {
    /// Select-swap QROAM with `2^swap_bits` swap blocks.
    SelectSwap { swap_bits: u8 },
    /// Merged-window lookup; its parameters are defined by the merged-window option.
    Merged {},
    /// ANF lookup family (see [`AnfFamily::n_independent`]).
    Anf { family: AnfFamily },
}

/// Board a site policy is written for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SiteBoard {
    Pp,
    Ptp,
}

/// Where one window site's subroutine comes from.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum SiteRef {
    /// A built-in catalog site, named by id.
    Pinned { id: String },
    /// A participant pp/ptp policy, carried verbatim and priced as on its own board.
    Policy { board: SiteBoard, policy: Value },
}

/// The three window sites.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Sites {
    pub u1: SiteRef,
    pub u2: SiteRef,
    pub u5: SiteRef,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Readout {
    Semiclassical,
    Coherent,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Synthesis {
    RossSelinger,
    Fallback,
    MixedFallback,
}

/// A `forshor.windowed/v1` request.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WindowedRequest {
    /// Must equal [`WINDOWED_SCHEMA`].
    pub schema: String,
    pub n: u32,
    pub runs: Vec<Run>,
    pub lookup: LookupChoice,
    pub sites: Sites,
    pub shifted_add: bool,
    pub readout: Readout,
    pub synthesis: Synthesis,
    /// Per-site synthesis error for U1, U2, U5; `None` uses the site defaults.
    #[serde(default)]
    pub site_eps: Option<[ExactRat; 3]>,
    /// Per-rotation synthesis error the readout's rotations are held to under a sampled
    /// protocol (fallback, mixed fallback). A Ross-Selinger readout spends frozen words, whose
    /// error is pinned data, and reads no value here.
    #[serde(default)]
    pub readout_eps: Option<ExactRat>,
}

impl WindowedRequest {
    /// Parse a request from a JSON object value; the schema tag must match.
    pub fn from_value(v: &Value) -> Result<Self, Refusal> {
        let req: Self = serde_json::from_value(v.clone()).map_err(|e| invalid(e.to_string()))?;
        req.check_schema()?;
        Ok(req)
    }

    /// Parse a request from raw bytes after the fail-closed ingress pre-scan.
    pub fn from_slice(raw: &[u8]) -> Result<Self, Refusal> {
        let text = pre_scan_json_object(raw)?;
        let req: Self = serde_json::from_str(text).map_err(|e| invalid(e.to_string()))?;
        req.check_schema()?;
        Ok(req)
    }

    fn check_schema(&self) -> Result<(), Refusal> {
        if self.schema != WINDOWED_SCHEMA {
            return Err(invalid(format!(
                "schema must be \"{WINDOWED_SCHEMA}\", got \"{}\"",
                self.schema
            )));
        }
        Ok(())
    }

    /// The schedule as `(count, width)` pairs, the kernel's input form.
    pub fn run_pairs(&self) -> Vec<(u32, u8)> {
        self.runs.iter().map(|r| (r.count, r.width)).collect()
    }
}

fn invalid(reason: String) -> Refusal {
    Refusal::new(WINDOWED_SCHEMA_INVALID, RefusalClass::Rejection, reason)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn native() -> Value {
        json!({
            "schema": "forshor.windowed/v1",
            "n": 2048,
            "runs": [{"count": 14, "width": 27}, {"count": 143, "width": 26}],
            "lookup": {"select_swap": {"swap_bits": 7}},
            "sites": {
                "u1": {"pinned": {"id": "native"}},
                "u2": {"policy": {"board": "pp", "policy": {"bands": [{"t": 12345678901234567890u64}]}}},
                "u5": {"pinned": {"id": "native"}}
            },
            "shifted_add": false,
            "readout": "semiclassical",
            "synthesis": "ross_selinger"
        })
    }

    #[test]
    fn parses_native_request() {
        let r = WindowedRequest::from_value(&native()).expect("parses");
        assert_eq!(r.n, 2048);
        assert_eq!(r.run_pairs(), vec![(14, 27), (143, 26)]);
        assert_eq!(r.lookup, LookupChoice::SelectSwap { swap_bits: 7 });
        assert_eq!(r.readout, Readout::Semiclassical);
        assert_eq!(r.synthesis, Synthesis::RossSelinger);
        assert!(r.site_eps.is_none());
        match &r.sites.u2 {
            SiteRef::Policy { board, policy } => {
                assert_eq!(*board, SiteBoard::Pp);
                assert_eq!(policy["bands"][0]["t"].to_string(), "12345678901234567890");
            }
            other => panic!("unexpected site {other:?}"),
        }
    }

    #[test]
    fn round_trips() {
        let r = WindowedRequest::from_value(&native()).expect("parses");
        let back = serde_json::to_value(&r).expect("serializes");
        assert_eq!(WindowedRequest::from_value(&back).expect("reparses"), r);
    }

    #[test]
    fn from_slice_parses() {
        let raw = serde_json::to_vec(&native()).expect("bytes");
        assert!(WindowedRequest::from_slice(&raw).is_ok());
    }

    #[test]
    fn rejects_unknown_fields() {
        let mut v = native();
        v["extra"] = json!(1);
        assert!(WindowedRequest::from_value(&v).is_err());
        let mut v = native();
        v["runs"][0]["offset"] = json!(0);
        assert!(WindowedRequest::from_value(&v).is_err());
        let mut v = native();
        v["lookup"] = json!({"select_swap": {"swap_bits": 7, "x": 1}});
        assert!(WindowedRequest::from_value(&v).is_err());
        let mut v = native();
        v["sites"]["u1"] = json!({"pinned": {"id": "native", "x": 1}});
        assert!(WindowedRequest::from_value(&v).is_err());
        let mut v = native();
        v["sites"]["u4"] = json!({"pinned": {"id": "native"}});
        assert!(WindowedRequest::from_value(&v).is_err());
    }

    #[test]
    fn rejects_wrong_schema_and_bad_enums() {
        let mut v = native();
        v["schema"] = json!("forshor.windowed/v2");
        let e = WindowedRequest::from_value(&v).expect_err("wrong schema");
        assert_eq!(e.code, WINDOWED_SCHEMA_INVALID);
        let mut v = native();
        v["readout"] = json!("interleaved");
        assert!(WindowedRequest::from_value(&v).is_err());
        let mut v = native();
        v["sites"]["u2"]["policy"]["board"] = json!("full");
        assert!(WindowedRequest::from_value(&v).is_err());
        let mut v = native();
        v["runs"][0]["width"] = json!(256);
        assert!(WindowedRequest::from_value(&v).is_err());
    }

    #[test]
    fn parses_other_lookups_and_site_eps() {
        let mut v = native();
        v["lookup"] = json!({"anf": {"family": "rolling_anf"}});
        v["site_eps"] = json!([
            {"num": "1", "den": "1000"},
            {"num": "1", "den": "1000"},
            {"num": "1", "den": "1000"}
        ]);
        let r = WindowedRequest::from_value(&v).expect("parses");
        assert_eq!(r.lookup, LookupChoice::Anf { family: AnfFamily::RollingAnf });
        match &r.lookup {
            LookupChoice::Anf { family } => assert!(family.n_independent()),
            other => panic!("unexpected lookup {other:?}"),
        }
        assert_eq!(r.site_eps.as_ref().map(|e| e.len()), Some(3));
        let mut with_readout = native();
        with_readout["readout_eps"] = json!({"num": "1", "den": "10207500"});
        let parsed = WindowedRequest::from_value(&with_readout).expect("readout eps parses");
        assert_eq!(parsed.readout_eps.map(|e| e.den), Some("10207500".to_string()));
        let mut v = native();
        v["lookup"] = json!({"merged": {}});
        assert_eq!(WindowedRequest::from_value(&v).expect("parses").lookup, LookupChoice::Merged {});
        let mut v = native();
        v["site_eps"] = json!([{"num": "1", "den": "1000"}]);
        assert!(WindowedRequest::from_value(&v).is_err());
    }

    #[test]
    fn n_dependent_anf_families_parse() {
        // They must reach the provider (which refuses them as a rule with a fix),
        // so the schema represents them instead of failing the parse.
        let mut v = native();
        v["lookup"] = json!({"anf": {"family": "selective_skip"}});
        let r = WindowedRequest::from_value(&v).expect("parses");
        assert_eq!(r.lookup, LookupChoice::Anf { family: AnfFamily::SelectiveSkip });
        match &r.lookup {
            LookupChoice::Anf { family } => assert!(!family.n_independent()),
            other => panic!("unexpected lookup {other:?}"),
        }
        let sha = "ab".repeat(32);
        let mut v = native();
        v["lookup"] = json!({"anf": {"family": {"exhaustive_truth_table": {"target_table_sha256": sha}}}});
        let r = WindowedRequest::from_value(&v).expect("parses");
        match &r.lookup {
            LookupChoice::Anf { family } => {
                assert_eq!(
                    *family,
                    AnfFamily::ExhaustiveTruthTable { target_table_sha256: "ab".repeat(32) }
                );
                assert!(!family.n_independent());
            }
            other => panic!("unexpected lookup {other:?}"),
        }
        let back = serde_json::to_value(&r).expect("serializes");
        assert_eq!(WindowedRequest::from_value(&back).expect("reparses"), r);
        // Still strict: unknown families and unknown keys are parse errors.
        let mut v = native();
        v["lookup"] = json!({"anf": {"family": "lookup_by_magic"}});
        assert!(WindowedRequest::from_value(&v).is_err());
        let mut v = native();
        v["lookup"] = json!({"anf": {"family": {"exhaustive_truth_table": {"target_table_sha256": "00", "x": 1}}}});
        assert!(WindowedRequest::from_value(&v).is_err());
        let all_independent = [
            AnfFamily::UnaryShared,
            AnfFamily::SelectSwap,
            AnfFamily::RollingAnf,
            AnfFamily::BilinearAnf,
            AnfFamily::PackedZeroTail,
        ];
        assert!(all_independent.iter().all(AnfFamily::n_independent));
    }

    #[test]
    fn rule_messages() {
        assert_eq!(window_width_out_of_range_message(), "window widths must be 9–27 bits");
        assert_eq!(
            window_count_uncertified_message(158),
            "at most 158 windows (158 at n = 2048): the recovery certificate covers \
             `minWindows n`–`maxWindows n`"
        );
        assert!(window_sum_mismatch_message(4095, 4096).contains("4096"));
    }
}
