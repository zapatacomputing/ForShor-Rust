//! Exact, float-free register geometry for order finding in `(Z/NZ)^x`
//! across modulus widths `n` in `[MIN_N, MAX_N]`.
//!
//! At the primary width `n = 2048` this reproduces the live board geometry:
//! - `exponent_bits = 4096` (`2 * n`), `xW = 4095`, feedback rotations `4094`
//! - `work_extra = 299` (`workW = 2347`, `scratchW = 4398`)
//! - `base_registers_coherent = 12890`, `base_registers_measured = 8796`
//!
//! All arithmetic uses `checked_*` integer operations; no floating-point types.

use serde_json::{json, Value};

/// Smallest supported modulus bit-width.
pub const MIN_N: u32 = 128;
/// Largest supported modulus bit-width.
pub const MAX_N: u32 = 16384;
/// The live board width.
pub const PRIMARY_N: u32 = 2048;
/// Largest supported full exponent width (`2 * MAX_N`).
pub const MAX_EXPONENT_BITS: u64 = 32_768;
/// Root-width / shift ceiling. `scratchW(16384) = 33_070` and `step4 = 33_071`
/// both exceed 32_768, so the ceiling is 65_536.
pub const MAX_ROOT_WIDTH: u64 = 65_536;
/// Maximum digits in an integer token.
pub const MAX_INT_TOKEN_DIGITS: usize = 8192;
/// Maximum characters in a rational literal.
pub const MAX_RATIONAL_CHARS: usize = 32_768;
/// Maximum feed-forward index `j`.
pub const MAX_FF_J: u64 = 32_768;
/// Maximum polynomial-table shift bits.
pub const MAX_SHIFT_BITS: u64 = 32_768;

const CANONICAL_WORK_EXTRA: u64 = 299;
const MAX_WORK_EXTRA: u64 = 16_384;
const MAX_CATALYTIC_WIDTH: u64 = 512;

/// Why a geometry request was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GeometryError {
    NOutOfRange { n: u64 },
    WorkExtraOutOfRange,
    ExponentBitsOutOfRange,
    Overflow,
}

impl GeometryError {
    /// Stable machine-readable refusal code.
    pub fn code(&self) -> &'static str {
        match self {
            GeometryError::NOutOfRange { .. } => "width_out_of_range",
            GeometryError::WorkExtraOutOfRange => "work_extra_out_of_range",
            GeometryError::ExponentBitsOutOfRange => "exponent_bits_out_of_range",
            GeometryError::Overflow => "geometry_overflow",
        }
    }
}

impl std::fmt::Display for GeometryError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            GeometryError::NOutOfRange { n } => {
                write!(f, "{}: n = {n} outside [{MIN_N}, {MAX_N}]", self.code())
            }
            _ => f.write_str(self.code()),
        }
    }
}

impl std::error::Error for GeometryError {}

/// Exact integer register, phase-product and precision geometry for an
/// order-finding run with an `n`-bit modulus.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct OrderFindingGeometry {
    /// Modulus bit-width `n` (`yW`).
    pub n: u32,
    /// Work-register padding (`>= 1`).
    pub work_extra: u64,
    /// Full exponent width `m` (standard `2 * n`).
    pub exponent_bits: u64,
    /// Exponent register width `xW` (`2n - 1` when `m == 2n`, else `m`).
    pub x_w: u64,
    /// Semiclassical feedback rotation count `xW - 1`.
    pub feedback_rotations: u64,
    /// Data-plus-carry width `n + 1`.
    pub data_carry_w: u64,
    /// Work register width `n + work_extra`.
    pub work_w: u64,
    /// Scratch comparator width `n + workW + 3`.
    pub scratch_w: u64,
    /// Persistent registers for coherent readout (`xW + n + 1 + workW + scratchW + 1`).
    pub base_registers_coherent: u64,
    /// Persistent registers for one-wire semiclassical readout (`1 + n + 1 + workW + scratchW + 1`).
    pub base_registers_measured: u64,
    /// Step 1 balanced signed controlled PhaseProduct dimensions `(n + 1, workW + 1)`.
    pub step1_dims: (u64, u64),
    /// Step 2 balanced signed PhaseProduct dimensions `(workW + 1, n + 2)`.
    pub step2_dims: (u64, u64),
    /// Step 4 comparator dimensions `(workW + 1, scratchW + 1)`.
    pub step4_dims: (u64, u64),
    /// Step 5 balanced signed controlled PhaseProduct dimensions `(n + 2, workW + 1)`.
    pub step5_dims: (u64, u64),
    /// Upper bound on phase-turn denominator bits.
    pub max_turn_bits: u64,
    /// Upper bound on table shift bits (`max(2n, exponent_bits)`).
    pub max_shift_bits: u64,
}

impl OrderFindingGeometry {
    /// Standard geometry: `work_extra = 299`, `exponent_bits = 2 * n`.
    pub fn for_n(n: u32) -> Result<Self, GeometryError> {
        Self::for_n_with(n, CANONICAL_WORK_EXTRA, 2 * u64::from(n))
    }

    /// Geometry for explicit `work_extra` and `exponent_bits`. Fails closed on
    /// any out-of-range input or integer overflow.
    pub fn for_n_with(n: u32, work_extra: u64, exponent_bits: u64) -> Result<Self, GeometryError> {
        if !(MIN_N..=MAX_N).contains(&n) {
            return Err(GeometryError::NOutOfRange { n: u64::from(n) });
        }
        if !(1..=MAX_WORK_EXTRA).contains(&work_extra) {
            return Err(GeometryError::WorkExtraOutOfRange);
        }
        if !(2..=MAX_EXPONENT_BITS).contains(&exponent_bits) {
            return Err(GeometryError::ExponentBitsOutOfRange);
        }
        let ov = GeometryError::Overflow;
        let n64 = u64::from(n);

        let two_n = n64.checked_mul(2).ok_or(ov)?;
        let x_w = if exponent_bits == two_n {
            exponent_bits.checked_sub(1).ok_or(ov)?
        } else {
            exponent_bits
        };
        let feedback_rotations = x_w.checked_sub(1).ok_or(ov)?;

        let data_carry_w = n64.checked_add(1).ok_or(ov)?;
        let data_signed_w = n64.checked_add(2).ok_or(ov)?;
        let work_w = n64.checked_add(work_extra).ok_or(ov)?;
        if work_w > MAX_ROOT_WIDTH {
            return Err(GeometryError::WorkExtraOutOfRange);
        }
        let work_signed_w = work_w.checked_add(1).ok_or(ov)?;
        let scratch_w = n64
            .checked_add(work_w)
            .and_then(|v| v.checked_add(3))
            .ok_or(ov)?;
        let scratch_signed_w = scratch_w.checked_add(1).ok_or(ov)?;

        let body_registers = data_carry_w
            .checked_add(work_w)
            .and_then(|v| v.checked_add(scratch_w))
            .and_then(|v| v.checked_add(1))
            .ok_or(ov)?;
        let base_registers_coherent = x_w.checked_add(body_registers).ok_or(ov)?;
        let base_registers_measured = 1u64.checked_add(body_registers).ok_or(ov)?;

        let max_turn_bits = work_signed_w
            .checked_add(scratch_signed_w)
            .and_then(|v| v.checked_add(MAX_CATALYTIC_WIDTH))
            .and_then(|v| v.checked_add(1))
            .ok_or(ov)?;
        let max_shift_bits = exponent_bits.max(two_n);

        Ok(Self {
            n,
            work_extra,
            exponent_bits,
            x_w,
            feedback_rotations,
            data_carry_w,
            work_w,
            scratch_w,
            base_registers_coherent,
            base_registers_measured,
            step1_dims: (data_carry_w, work_signed_w),
            step2_dims: (work_signed_w, data_signed_w),
            step4_dims: (work_signed_w, scratch_signed_w),
            step5_dims: (data_signed_w, work_signed_w),
            max_turn_bits,
            max_shift_bits,
        })
    }

    /// The `"widths"` JSON object: `{"xW","yW","workW","scratchW"}`.
    pub fn widths_json(&self) -> Value {
        json!({
            "xW": self.x_w,
            "yW": self.n,
            "workW": self.work_w,
            "scratchW": self.scratch_w,
        })
    }
}

/// Width-derived ceilings. Every ceiling is a `const` expression in
/// [`MAX_N`], chosen so that a cap that already existed at `n = 2048` is only
/// raised. `MAX_TREE_DEPTH` and `R_CAP` are structural, not width-driven; they
/// live here so there is one place for every cap.
pub mod limits {
    pub use super::{
        MAX_FF_J, MAX_INT_TOKEN_DIGITS, MAX_RATIONAL_CHARS, MAX_ROOT_WIDTH,
        MAX_SHIFT_BITS as MAX_SHIFT,
    };
    use super::MAX_N;

    const N: u64 = MAX_N as u64;

    /// Largest angle denominator exponent in an approximate-Fourier rotation.
    pub const MAX_AF_ANGLE_BITS: u64 = 8 * N;
    /// Widest phase-leaf register.
    pub const MAX_LEAF_WIDTH: u64 = 4 * N;
    /// Widest scratch register.
    pub const MAX_SCRATCH_WIDTH: u64 = 4 * N;
    /// Widest modulus, in bits.
    pub const MAX_MODULUS_BITS: u64 = N;
    /// Deepest design tree (structural, not width-driven).
    pub const MAX_TREE_DEPTH: u64 = N / 4;
    /// Largest round count of a tree (structural, not width-driven).
    pub const R_CAP: u64 = N / 4;
    /// Decimal digits of `2^MAX_N`, i.e. `ceil(MAX_N * log10 2)`.
    #[allow(non_upper_case_globals)]
    pub const decimal_digits: u64 = (N * 30_103 + 99_999) / 100_000;

    const _: () = {
        assert!(MAX_ROOT_WIDTH == 4 * N);
        assert!(MAX_SHIFT == 2 * N);
        assert!(MAX_FF_J == 2 * N);
        assert!(MAX_INT_TOKEN_DIGITS as u64 == N / 2);
        assert!(MAX_RATIONAL_CHARS as u64 == 2 * N);
        assert!(decimal_digits == 4933);
    };
}
