use forshor_schema::PricedAdder;
use num_bigint::BigInt;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::value::RawValue;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "String")]
pub enum Mode {
    PhaseProduct,
    PhaseTripleProduct,
}

impl TryFrom<String> for Mode {
    type Error = &'static str;

    fn try_from(value: String) -> Result<Self, Self::Error> {
        match value.as_str() {
            "PhaseProduct" => Ok(Self::PhaseProduct),
            "PhaseTripleProduct" => Ok(Self::PhaseTripleProduct),
            _ => Err("unknown product mode"),
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase", try_from = "String")]
pub enum Overflow {
    #[default]
    Grow,
    Shave,
}

impl TryFrom<String> for Overflow {
    type Error = &'static str;

    fn try_from(value: String) -> Result<Self, Self::Error> {
        match value.as_str() {
            "grow" => Ok(Self::Grow),
            "shave" => Ok(Self::Shave),
            _ => Err("unknown overflow rule"),
        }
    }
}

/// Scalar overflow (`"grow"` / `"shave"`) or per-node/per-depth list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OverflowSpec {
    Uniform(Overflow),
    PerNode(Vec<Overflow>),
}

impl Default for OverflowSpec {
    fn default() -> Self {
        Self::Uniform(Overflow::Grow)
    }
}

impl Serialize for OverflowSpec {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Uniform(o) => o.serialize(serializer),
            Self::PerNode(list) => list.serialize(serializer),
        }
    }
}

impl<'de> Deserialize<'de> for OverflowSpec {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum Raw {
            Uniform(Overflow),
            PerNode(Vec<Overflow>),
        }
        match Raw::deserialize(deserializer)? {
            Raw::Uniform(o) => Ok(Self::Uniform(o)),
            Raw::PerNode(list) => {
                if list.is_empty() || list.len() > 65_536 {
                    return Err(serde::de::Error::custom("invalid per-node overflow list"));
                }
                Ok(Self::PerNode(list))
            }
        }
    }
}

/// Single flat preorder tree `[u32]` or forest-of-trees `[[u32], ...]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TreeInput {
    Single(Vec<u32>),
    Forest(Vec<Vec<u32>>),
}

impl Serialize for TreeInput {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Single(t) => t.serialize(serializer),
            Self::Forest(f) => f.serialize(serializer),
        }
    }
}

impl<'de> Deserialize<'de> for TreeInput {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum Raw {
            Single(Vec<u32>),
            Forest(Vec<Vec<u32>>),
        }
        match Raw::deserialize(deserializer)? {
            Raw::Single(t) => Ok(Self::Single(t)),
            Raw::Forest(f) => Ok(Self::Forest(f)),
        }
    }
}

/// Named map of trees (`{"step2": [...]}`) or list of trees (`[[...], ...]`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum NamedForest {
    List(Vec<Vec<u32>>),
    Map(BTreeMap<String, Vec<u32>>),
}

/// Custom slice policy for ancilla-free `PhaseTripleProduct`.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SlicePolicy {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mode: Option<Mode>,
    #[serde(deserialize_with = "bands")]
    pub bands: Vec<Band>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tree: Option<Vec<u32>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub exact_widths: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scratch_negation: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sliced_add: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub overflow: Option<Overflow>,
}

/// Controlled-tap mode selector for ancilla-free lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum CnotMode {
    Bool(bool),
    Name(CnotModeName),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum CnotModeName {
    Ccp,
    Cnot,
}

impl CnotMode {
    pub fn is_cnot(self) -> bool {
        match self {
            Self::Bool(b) => b,
            Self::Name(CnotModeName::Cnot) => true,
            Self::Name(CnotModeName::Ccp) => false,
        }
    }
}

/// Borrow mode selector for ancilla-free lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum BorrowMode {
    Bool(bool),
    Name(BorrowModeName),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum BorrowModeName {
    Internal,
    External,
}

impl BorrowMode {
    pub fn is_external(self) -> bool {
        match self {
            Self::Bool(b) => b,
            Self::Name(BorrowModeName::External) => true,
            Self::Name(BorrowModeName::Internal) => false,
        }
    }
}

/// Strict detailed kick-form object (rejects unknown fields and invalid mstar).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct KickFormDetailed {
    pub form: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mstar: Option<u32>,
}

/// Kick-form selector for ancilla-free lowering.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum KickFormInput {
    Bool(bool),
    Name(String),
    Detailed(KickFormDetailed),
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum KickForm {
    #[default]
    None,
    B2u,
    B2r(u32),
    B3,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AfNodeCfg {
    pub tap_merge: bool,
    pub cnot_taps: bool,
    pub external_borrow: bool,
    pub kick_form: KickForm,
    /// The adder every shave term uses (`borrow_primitive::term_adders`).
    pub adder: PricedAdder,
    /// The run's failure budget delta as a reduced fraction `num/den`; `None`
    /// is the default 1e-2. Kick forms size their catalyst and B3 site count
    /// against it (rounding delta/4, preparation delta/4, B3 sites delta/2).
    pub delta: Option<(u128, u128)>,
    /// Optional explicit B2r rounding claim `num/den`; when `None`, B2r uses
    /// `delta / 4`.
    pub claim: Option<(u128, u128)>,
}

impl AfNodeCfg {
    pub fn is_default(self) -> bool {
        !self.tap_merge
            && !self.cnot_taps
            && !self.external_borrow
            && self.kick_form == KickForm::None
            && self.adder.is_default()
    }
}

// Preserve arbitrary precision. JSON integers never pass through a floating
// representation or through a string-to-number coercion.
#[derive(Clone, Debug, Serialize)]
#[serde(transparent)]
pub struct Decimal(Box<RawValue>);

impl<'de> Deserialize<'de> for Decimal {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let number = Box::<RawValue>::deserialize(deserializer)?;
        let digits = number.get().strip_prefix('-').unwrap_or(number.get());
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(serde::de::Error::custom("integer required"));
        }
        Ok(Self(number))
    }
}

impl Decimal {
    pub fn bytes(&self) -> &[u8] {
        self.0.get().as_bytes()
    }

    pub fn point(&self) -> Option<BigInt> {
        let raw = self.0.get();
        if raw.len() > 310 {
            return None;
        }
        raw.parse::<BigInt>().ok().filter(|v| v.bits() <= 1024)
    }

    pub fn threshold(&self) -> Option<&str> {
        let raw = self.0.get();
        (!raw.starts_with('-')).then_some(raw)
    }

    pub fn as_i128(&self) -> Option<i128> {
        self.0.get().parse::<i128>().ok()
    }
}

/// Optional witnessed integer matrix-inverse C2 certificate (`M * inv_t^T = scale_d * I`, `scale_d != 0`)
/// verified by the Layer-1 Verus+Aeneas S5 kernel `forshor-kernel-toomcook-fast`.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct InvCert {
    pub inv_t_flat: Vec<Decimal>,
    pub scale_d: Decimal,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Band {
    pub threshold: Decimal,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub k: Option<u8>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kx: Option<u8>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ky: Option<u8>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kz: Option<u8>,
    pub points: Vec<(bool, Decimal)>,
    #[serde(default)]
    pub ops: Vec<Vec<u32>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub inv_cert: Option<InvCert>,
}

impl Band {
    /// Resolve `(kx, ky, kz)` for the given mode (`triple = false` for PP, `true` for PTP).
    pub fn resolve_radices(&self, triple: bool) -> Result<(u8, u8, u8), &'static str> {
        forshor_schema::resolve_band_radices(triple, self.k, self.kx, self.ky, self.kz)
    }

    /// Canonicalize equal-radix bands (`kx = kz = k` on PP, `kx = ky = kz = k` on PTP) to `k` alone.
    pub fn canonicalize(&mut self, triple: bool) -> Result<(u8, u8, u8), &'static str> {
        let (rx, ry, rz) = self.resolve_radices(triple)?;
        if forshor_schema::band_is_asymmetric(triple, rx, ry, rz) {
            self.k = None;
            self.kx = Some(rx);
            self.ky = if triple { Some(ry) } else { None };
            self.kz = Some(rz);
        } else {
            self.k = Some(rx);
            self.kx = None;
            self.ky = None;
            self.kz = None;
        }
        Ok((rx, ry, rz))
    }

    pub fn is_asymmetric(&self, triple: bool) -> bool {
        self.resolve_radices(triple)
            .is_ok_and(|(rx, ry, rz)| forshor_schema::band_is_asymmetric(triple, rx, ry, rz))
    }

    pub fn expected_points(&self, triple: bool) -> Result<usize, &'static str> {
        let (rx, ry, rz) = self.resolve_radices(triple)?;
        Ok(forshor_schema::band_expected_points(triple, rx, ry, rz))
    }

    pub fn max_k(&self, triple: bool) -> Result<u8, &'static str> {
        let (rx, ry, rz) = self.resolve_radices(triple)?;
        Ok(if triple { rx.max(ry).max(rz) } else { rx.max(rz) })
    }
}

fn exact_default() -> bool {
    true
}

fn is_false(b: &bool) -> bool {
    !*b
}

fn bands<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<Band>, D::Error> {
    // serde's derived struct visitor also accepts positional arrays. The
    // submission format requires field names and never accepts positional bands.
    let items = Vec::<&RawValue>::deserialize(d)?;
    if items.is_empty() || items.len() > 4096 {
        return Err(serde::de::Error::custom("expected 1..4096 bands"));
    }
    items
        .into_iter()
        .map(|item| {
            if !item.get().starts_with('{') {
                return Err(serde::de::Error::custom("band must be an object"));
            }
            let b: Band = serde_json::from_str(item.get()).map_err(serde::de::Error::custom)?;
            if b.k.is_none() && b.kx.is_none() && b.ky.is_none() && b.kz.is_none() {
                return Err(serde::de::Error::custom("missing band radix k or kx/kz"));
            }
            Ok(b)
        })
        .collect()
}

fn explicit_tree<'de, D: Deserializer<'de>>(d: D) -> Result<Option<TreeInput>, D::Error> {
    TreeInput::deserialize(d).map(Some)
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub mode: Mode,
    #[serde(deserialize_with = "bands")]
    pub bands: Vec<Band>,
    #[serde(
        default,
        deserialize_with = "explicit_tree",
        skip_serializing_if = "Option::is_none"
    )]
    pub tree: Option<TreeInput>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub forest: Option<Vec<Vec<u32>>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trees: Option<NamedForest>,
    #[serde(default = "exact_default")]
    pub exact_widths: bool,
    #[serde(default)]
    pub scratch_negation: bool,
    #[serde(default)]
    pub sliced_add: bool,
    /// The circuit every Toom addition is priced as (T and Q of that circuit).
    #[serde(default, skip_serializing_if = "PricedAdder::is_default")]
    pub adder: PricedAdder,
    #[serde(default)]
    pub overflow: OverflowSpec,
    #[serde(
        default,
        alias = "phase_product",
        alias = "child",
        skip_serializing_if = "Option::is_none"
    )]
    pub slice_policy: Option<SlicePolicy>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub controlled: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub control: Option<u32>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub masked: bool,
    #[serde(
        default,
        alias = "operand_widths",
        skip_serializing_if = "Option::is_none"
    )]
    pub widths: Option<Vec<u32>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tap_merge: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub u4_merge: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cnot_taps: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cnot_mode: Option<CnotMode>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub external_borrow: Option<BorrowMode>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kick_form: Option<KickFormInput>,
    /// Additive single-product modular-multiplication `Q x T` score (`T_pp = T1 + T2 + 2*T4 + T5`).
    #[serde(default, skip_serializing_if = "is_false")]
    pub pp_modmul_score: bool,
    /// Parsed only so that `true` is refused with a stable code: an `A^2 * Z`
    /// squarer is not a PhaseTripleProduct and is never priced.
    #[serde(default, skip_serializing_if = "is_false")]
    pub ptp_squarer_a2z: bool,
}

impl Request {
    pub fn triple(&self) -> bool {
        self.mode == Mode::PhaseTripleProduct
    }

    pub fn shave(&self) -> bool {
        matches!(self.overflow, OverflowSpec::Uniform(Overflow::Shave))
    }

    pub fn has_mixed_overflow(&self) -> bool {
        matches!(self.overflow, OverflowSpec::PerNode(_))
    }

    pub fn single_tree(&self) -> Option<&[u32]> {
        match &self.tree {
            Some(TreeInput::Single(t)) => Some(t.as_slice()),
            _ => None,
        }
    }

    pub fn has_any_tree(&self) -> bool {
        self.tree.is_some() || self.forest.is_some() || self.trees.is_some()
    }

    pub fn has_forest(&self) -> bool {
        matches!(self.tree, Some(TreeInput::Forest(_)))
            || self.forest.is_some()
            || self.trees.is_some()
    }

    pub fn has_af_node_options(&self) -> bool {
        self.tap_merge.is_some()
            || self.u4_merge.is_some()
            || self.cnot_taps.is_some()
            || self.cnot_mode.is_some()
            || self.external_borrow.is_some()
            || self.kick_form.is_some()
    }

    pub fn resolve_af_cfg(&self) -> Result<AfNodeCfg, &'static str> {
        let tap_merge = match (self.tap_merge, self.u4_merge) {
            (Some(a), Some(b)) if a != b => return Err("conflicting_tap_merge"),
            (Some(a), _) | (_, Some(a)) => a,
            (None, None) => false,
        };
        let cnot_taps = match (self.cnot_taps, self.cnot_mode) {
            (Some(a), Some(b)) if a != b.is_cnot() => return Err("conflicting_cnot_taps"),
            (Some(a), _) => a,
            (None, Some(b)) => b.is_cnot(),
            (None, None) => false,
        };
        let external_borrow = self.external_borrow.map_or(false, BorrowMode::is_external);
        let kick_form = match &self.kick_form {
            None => KickForm::None,
            Some(KickFormInput::Bool(false)) => KickForm::None,
            Some(KickFormInput::Bool(true)) => KickForm::B2u,
            Some(KickFormInput::Name(s)) => match s.as_str() {
                "none" | "off" => KickForm::None,
                "b2u" | "cnot_kick" | "uniform" => KickForm::B2u,
                "b2r" => KickForm::B2r(0),
                "b3" => KickForm::B3,
                _ => return Err("invalid_kick_form"),
            },
            Some(KickFormInput::Detailed(KickFormDetailed { form, mstar })) => match form.as_str() {
                "none" if mstar.is_none() => KickForm::None,
                "b2u" if mstar.is_none() => KickForm::B2u,
                "b2r" => KickForm::B2r(mstar.unwrap_or(0)),
                "b3" if mstar.is_none() => KickForm::B3,
                _ => return Err("invalid_kick_form"),
            },
        };
        Ok(AfNodeCfg {
            tap_merge,
            cnot_taps,
            external_borrow,
            kick_form,
            adder: self.adder,
            delta: None,
            claim: None,
        })
    }

    pub fn control_wires(&self) -> Result<u32, &'static str> {
        match (self.controlled, self.control, self.masked) {
            (true, Some(0), _) | (_, Some(0), true) => Err("control"),
            (_, Some(c), _) if c > 64 => Err("control"),
            (_, Some(c), _) => Ok(c),
            (true, None, _) | (_, None, true) => Ok(1),
            (false, None, false) => Ok(0),
        }
    }

    pub fn has_any_inv_cert(&self) -> bool {
        self.bands.iter().any(|b| b.inv_cert.is_some())
    }

    pub fn has_asymmetric_band(&self) -> bool {
        let triple = self.triple();
        self.bands.iter().any(|b| b.is_asymmetric(triple) || b.k.is_none())
    }

    /// True iff this request uses only the classic B1.5 Verus-guarded surface.
    pub fn is_standard_b15(&self) -> bool {
        self.exact_widths
            && !self.has_forest()
            && !(self.triple() && self.has_any_tree())
            && !self.has_mixed_overflow()
            && self.slice_policy.is_none()
            && !self.controlled
            && self.control.is_none()
            && !self.masked
            && self.widths.is_none()
            && !self.has_af_node_options()
            && !self.pp_modmul_score
            && !self.ptp_squarer_a2z
            && !self.has_any_inv_cert()
            && !self.has_asymmetric_band()
    }
}
