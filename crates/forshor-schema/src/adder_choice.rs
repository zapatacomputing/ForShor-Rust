//! Which in-place adder circuit prices an addition. One value replaces the old
//! Gidney-or-not boolean that every pricing path used to thread.
use crate::envelope::{Refusal, RefusalClass};
use crate::toffoli::ToffoliVariant;
use serde::de::{self, Deserializer};
use serde::ser::{SerializeMap, Serializer};
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};

/// Cuccaro 2004 (2W-3 Toffoli, 1 clean ancilla), Gidney 2018 (W-1 temporary
/// ANDs, W-1 clean ancillas), or the dirty-target Takahashi adder, which
/// declares how each of its Toffoli gates is built.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum AdderChoice {
    #[default]
    Cuccaro,
    Gidney,
    TakahashiDirty { variant: ToffoliVariant },
}

pub const VARIANT_NAMES: &str = "clean_helper_4t / ancilla_free_7t";

fn rule(code: &str, reason: String) -> Refusal {
    Refusal::new(code, RefusalClass::Unsupported, format!("rule: {reason}"))
}

impl AdderChoice {
    pub fn from_bool(flag: bool) -> Self {
        if flag { Self::Gidney } else { Self::Cuccaro }
    }

    /// True for the Gidney circuit. Pricing crates only ever see `Cuccaro` or
    /// `Gidney` (the request parsers refuse the rest before any price is
    /// formed), so this is the whole branch they need.
    pub fn is_gidney(self) -> bool {
        self == Self::Gidney
    }

    pub fn is_default(&self) -> bool {
        *self == Self::Cuccaro
    }

    pub fn id(self) -> &'static str {
        match self {
            Self::Cuccaro => "cuccaro",
            Self::Gidney => "gidney",
            Self::TakahashiDirty { .. } => "takahashi_dirty",
        }
    }

    /// Resolve the name, plus the `variant` it needs, to a choice.
    pub fn parse(adder: Option<&str>, variant: Option<&str>) -> Result<Self, Refusal> {
        match adder {
            None | Some("cuccaro") => Ok(Self::Cuccaro),
            Some("gidney") => Ok(Self::Gidney),
            Some("takahashi_dirty") => {
                let name = variant.ok_or_else(|| {
                    rule(
                        "adder_variant_required",
                        format!("takahashi_dirty declares no variant; there is no default. fix: set variant to one of {VARIANT_NAMES}"),
                    )
                })?;
                let variant = serde_json::from_value::<ToffoliVariant>(Value::String(name.to_string())).map_err(|_| {
                    rule(
                        "adder_variant_required",
                        format!("unknown takahashi_dirty variant {name:?}. fix: set variant to one of {VARIANT_NAMES}"),
                    )
                })?;
                Ok(Self::TakahashiDirty { variant })
            }
            Some(other) => Err(rule(
                "adder_unavailable",
                format!("unknown adder {other:?}. fix: use cuccaro, gidney or takahashi_dirty"),
            )),
        }
    }

    /// Decode a request object: `adder` (and `variant`), or the archived
    /// `"gidney": true|false` flag when no `adder` is given.
    pub fn from_request(obj: &Map<String, Value>) -> Result<Self, Refusal> {
        match obj.get("adder") {
            None => match obj.get("gidney") {
                None => Ok(Self::Cuccaro),
                Some(Value::Bool(b)) => Ok(Self::from_bool(*b)),
                Some(_) => Err(rule("adder_unavailable", "gidney must be a boolean. fix: use adder".into())),
            },
            Some(Value::String(s)) => Self::parse(Some(s), obj.get("variant").and_then(Value::as_str)),
            Some(_) => Err(rule("adder_unavailable", "adder must be a string. fix: use cuccaro, gidney or takahashi_dirty".into())),
        }
    }

    /// The two adders every pricing crate can build today, read from a
    /// request's `adder` value (absent is Cuccaro). Anything else is refused by
    /// the caller exactly as an unknown adder name always was.
    pub fn priced(adder: Option<&Value>) -> Option<Self> {
        match adder {
            None => Some(Self::Cuccaro),
            Some(Value::String(s)) if s == "cuccaro" => Some(Self::Cuccaro),
            Some(Value::String(s)) if s == "gidney" => Some(Self::Gidney),
            _ => None,
        }
    }
}

/// `deserialize_with` for request structs whose pricing crates build only
/// Cuccaro and Gidney: any other choice is refused at decode time.
pub fn deserialize_priced<'de, D: Deserializer<'de>>(d: D) -> Result<AdderChoice, D::Error> {
    match AdderChoice::deserialize(d)? {
        c @ (AdderChoice::Cuccaro | AdderChoice::Gidney) => Ok(c),
        other => Err(de::Error::custom(format!("rule: no pricing circuit for adder {}", other.id()))),
    }
}

impl Serialize for AdderChoice {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::TakahashiDirty { variant } => {
                let mut m = s.serialize_map(Some(2))?;
                m.serialize_entry("adder", "takahashi_dirty")?;
                m.serialize_entry("variant", variant)?;
                m.end()
            }
            other => s.serialize_str(other.id()),
        }
    }
}

impl<'de> Deserialize<'de> for AdderChoice {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        match Value::deserialize(d)? {
            Value::String(s) => Self::parse(Some(&s), None).map_err(|r| de::Error::custom(r.reason)),
            Value::Object(m) => Self::from_request(&m).map_err(|r| de::Error::custom(r.reason)),
            _ => Err(de::Error::custom("adder")),
        }
    }
}
