//! Register widths of the order-finding template at modulus width `n`, read from the geometry.
use forshor_schema::geometry::OrderFindingGeometry;
use num_bigint::BigUint;

/// The template's register widths (`n = 2048` gives 4096, 2048, 2347, 4398, 2348, 2049).
#[derive(Clone, Copy, Debug)]
pub struct Dims {
    /// Exponent register `xW` (also the round count).
    pub x: u64,
    /// Modulus width `n` (`yW`).
    pub data: u64,
    /// Work register `workW`.
    pub work: u64,
    /// Scratch comparator `scratchW`.
    pub scratch: u64,
    /// Work register plus one, the side of a balanced product.
    pub side: u64,
    /// Data register plus carry, `n + 1`.
    pub carry: u64,
}

impl Dims {
    pub fn new(geo: &OrderFindingGeometry) -> Self {
        Self {
            x: geo.x_w,
            data: u64::from(geo.n),
            work: geo.work_w,
            scratch: geo.scratch_w,
            side: geo.work_w + 1,
            carry: geo.data_carry_w,
        }
    }
}

/// The largest numerator or denominator, in bits, a census walk keeps: 32768 up to the 2048-bit
/// board, otherwise twice the scratch register, which holds every turn of the run's leaves.
pub fn rational_bits_cap(geo: &OrderFindingGeometry) -> u64 {
    32_768.max(2 * geo.scratch_w)
}

pub use forshor_schema::geometry::{board_base, board_modulus_for_n};

/// The board instance's modulus at its own width; at any other width, the leading `n` bits of the
/// instance's bit string (repeated past its length), forced odd.
pub fn board_modulus(geo: &OrderFindingGeometry) -> BigUint {
    board_modulus_for_n(geo.n)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn legacy_dims_at_2048_are_the_board_widths() {
        let d = Dims::new(&OrderFindingGeometry::for_n(2048).unwrap());
        assert_eq!((d.x, d.data, d.work, d.scratch, d.side, d.carry), (4096, 2048, 2347, 4398, 2348, 2049));
    }

    #[test]
    fn legacy_modulus_is_the_instance_at_2048_and_n_bits_elsewhere() {
        let at = |n| board_modulus(&OrderFindingGeometry::for_n(n).unwrap());
        assert_eq!(at(2048).bits(), 2048);
        for n in [128u32, 2049, 4096, 16384] {
            let m = at(n);
            assert_eq!(m.bits(), u64::from(n), "n = {n}");
            assert!(m.bit(0), "n = {n}");
        }
    }
}
