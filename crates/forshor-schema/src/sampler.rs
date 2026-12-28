//! Declared randomness of sampled rotation sites.
//!
//! Integer-only: no floating point anywhere in this module.

// ---------------------------------------------------------------------------
// Seed policy
// ---------------------------------------------------------------------------

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

/// Where a randomized site's draw comes from.
///
/// * `FreshPerSiteShot` (the default): every site draws its own uniform integer in every
///   shot. Independent draws average the site's channel, so a mixed site keeps its certified
///   mixed distance.
/// * `Fixed { commitment }`: the draws come from one committed seed (SHA-256 of the seed,
///   32 bytes). Every shot then applies the same unitary at each site, and two sites that read
///   the same draw are correlated, so the site is priced at its deterministic bound.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum SeedPolicy {
    #[default]
    FreshPerSiteShot,
    Fixed { commitment: [u8; 32] },
}

/// Refusal code of a malformed `seed_policy` selector.
pub const SEED_POLICY_SELECTOR: &str = "seed_policy_selector";

impl SeedPolicy {
    pub fn is_fresh(&self) -> bool {
        matches!(self, Self::FreshPerSiteShot)
    }

    /// Whether every shot applies the same rounding, so its loss is a deterministic bound.
    pub fn rounding_is_deterministic(&self) -> bool {
        matches!(self, Self::Fixed { .. })
    }

    /// Wire name: `"fresh_per_site_shot"` or `"fixed"`.
    pub fn name(&self) -> &'static str {
        match self {
            Self::FreshPerSiteShot => "fresh_per_site_shot",
            Self::Fixed { .. } => "fixed",
        }
    }

    /// Lowercase hex of the commitment of a fixed seed.
    pub fn commitment_hex(&self) -> Option<String> {
        match self {
            Self::FreshPerSiteShot => None,
            Self::Fixed { commitment } => {
                const HEX: &[u8; 16] = b"0123456789abcdef";
                let mut s = String::with_capacity(64);
                for b in commitment {
                    s.push(HEX[usize::from(b >> 4)] as char);
                    s.push(HEX[usize::from(b & 15)] as char);
                }
                Some(s)
            }
        }
    }

    /// Parse `{"kind": "fresh_per_site_shot"}` or
    /// `{"kind": "fixed", "commitment": "<64 lowercase hex>"}`; anything else is refused.
    pub fn from_json(v: &Value) -> Result<Self, &'static str> {
        let obj = v.as_object().ok_or(SEED_POLICY_SELECTOR)?;
        match obj.get("kind").and_then(Value::as_str) {
            Some("fresh_per_site_shot") if obj.len() == 1 => Ok(Self::FreshPerSiteShot),
            Some("fixed") if obj.len() == 2 => {
                let hex = obj
                    .get("commitment")
                    .and_then(Value::as_str)
                    .ok_or(SEED_POLICY_SELECTOR)?;
                Ok(Self::Fixed { commitment: parse_commitment(hex)? })
            }
            _ => Err(SEED_POLICY_SELECTOR),
        }
    }

    pub fn to_json(&self) -> Value {
        match self.commitment_hex() {
            None => json!({"kind": self.name()}),
            Some(c) => json!({"kind": self.name(), "commitment": c}),
        }
    }
}

fn parse_commitment(hex: &str) -> Result<[u8; 32], &'static str> {
    let bytes = hex.as_bytes();
    if bytes.len() != 64 {
        return Err(SEED_POLICY_SELECTOR);
    }
    let nibble = |c: u8| match c {
        b'0'..=b'9' => Ok(c - b'0'),
        b'a'..=b'f' => Ok(c - b'a' + 10),
        _ => Err(SEED_POLICY_SELECTOR),
    };
    let mut out = [0u8; 32];
    for (i, pair) in bytes.chunks_exact(2).enumerate() {
        out[i] = (nibble(pair[0])? << 4) | nibble(pair[1])?;
    }
    Ok(out)
}

impl Serialize for SeedPolicy {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.to_json().serialize(s)
    }
}

impl<'de> Deserialize<'de> for SeedPolicy {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let v = Value::deserialize(d)?;
        Self::from_json(&v).map_err(serde::de::Error::custom)
    }
}

#[cfg(test)]
mod seed_policy_tests {
    use super::*;

    #[test]
    fn default_is_fresh() {
        assert_eq!(SeedPolicy::default(), SeedPolicy::FreshPerSiteShot);
        assert!(SeedPolicy::default().is_fresh());
        assert!(!SeedPolicy::default().rounding_is_deterministic());
    }

    #[test]
    fn wire_round_trip_and_refusals() {
        let hex = "00ff".repeat(16);
        let fixed = SeedPolicy::from_json(&json!({"kind": "fixed", "commitment": hex})).unwrap();
        assert_eq!(fixed.commitment_hex().unwrap(), hex);
        assert!(fixed.rounding_is_deterministic());
        assert_eq!(SeedPolicy::from_json(&fixed.to_json()).unwrap(), fixed);
        let s = serde_json::to_string(&fixed).unwrap();
        assert_eq!(serde_json::from_str::<SeedPolicy>(&s).unwrap(), fixed);
        assert_eq!(
            SeedPolicy::from_json(&json!({"kind": "fresh_per_site_shot"})).unwrap(),
            SeedPolicy::FreshPerSiteShot
        );
        for bad in [
            json!("fixed"),
            json!({"kind": "fixed"}),
            json!({"kind": "fixed", "commitment": "00FF".repeat(16)}),
            json!({"kind": "fixed", "commitment": "00ff".repeat(15)}),
            json!({"kind": "fixed", "commitment": hex, "extra": 1}),
            json!({"kind": "fresh_per_site_shot", "commitment": hex}),
            json!({"kind": "lottery"}),
            json!({}),
        ] {
            assert_eq!(SeedPolicy::from_json(&bad), Err(SEED_POLICY_SELECTOR), "{bad}");
        }
    }
}
