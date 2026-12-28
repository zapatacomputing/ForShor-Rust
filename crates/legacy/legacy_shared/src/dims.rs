//! Register widths of the order-finding template at modulus width `n`, read from the geometry.
use forshor_schema::geometry::OrderFindingGeometry;
use num_bigint::BigUint;

/// The template's register widths (`n = 2048` gives 4095, 2048, 2347, 4398, 2348, 2049).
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

// 11E kicks/src/census.rs; evaluation/export_v2/data/board_instance.json,
// instance.N, forshor-submissions 2ed81b01.
const MODULUS: &str = concat!(
    "9d07bee21f9556cc2f65685c896c833c653dd8ac68daaab5853b54bf62e92cfb",
    "22f65a2a989b5427d7af795a40cba79e4539567cc010e3505e0b0c8ebbc967ea",
    "e5e507739c1b22467f8525138aa97cd11273714b1bcd311a4df3c63d6eb0e5f7",
    "f775d2541d70f52c55beda6d11057c8d75116b5ad29503b9270e159039430dff",
    "546cf9f6fa33e4698b4b7ef9313cdfec29caae7a8d165eb03bdda329ea985a9c",
    "47ca4b8eb03e7b7c3d68799ec6f98f7651f8d501c9327208e95229cd0863604a",
    "4ce866c4d447fb9b5f3beb5bea23c781e37b48c27b2db088106d178b65c5be69",
    "ead57085a37e0d4c6dc89279211de5b98ee2c9eee8a09a82c74e6093c9a2f51b"
);

/// Bit width of the pinned board instance above.
/// The largest numerator or denominator, in bits, a census walk keeps: 32768 up to the 2048-bit
/// board, otherwise twice the scratch register, which holds every turn of the run's leaves.
pub fn rational_bits_cap(geo: &OrderFindingGeometry) -> u64 {
    32_768.max(2 * geo.scratch_w)
}

const BOARD_BITS: u64 = 2048;

/// The board instance's modulus at its own width; at any other width, the leading `n` bits of the
/// instance's bit string (repeated past its length), forced odd.
pub fn board_modulus(geo: &OrderFindingGeometry) -> BigUint {
    let board = BigUint::parse_bytes(MODULUS.as_bytes(), 16).unwrap();
    let n = u64::from(geo.n);
    if n == BOARD_BITS {
        return board;
    }
    let mut value = BigUint::from(0u32);
    let mut have = 0u64;
    while have < n {
        let take = (n - have).min(BOARD_BITS);
        value = (value << take) | (&board >> (BOARD_BITS - take));
        have += take;
    }
    value | BigUint::from(1u32)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn legacy_dims_at_2048_are_the_board_widths() {
        let d = Dims::new(&OrderFindingGeometry::for_n(2048).unwrap());
        assert_eq!((d.x, d.data, d.work, d.scratch, d.side, d.carry), (4095, 2048, 2347, 4398, 2348, 2049));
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
