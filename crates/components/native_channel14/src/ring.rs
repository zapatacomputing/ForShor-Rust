//! Z[w], w = exp(i pi/4). Matrix entries share an external sqrt(2)^h denominator.
use super::{BigInt, One, Zero, BITS};
use std::array::from_fn;

#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct Omega([BigInt; 4]);

impl Omega {
    pub fn integer(x: BigInt) -> Self {
        Self([x, 0.into(), 0.into(), 0.into()])
    }

    pub fn zero(&self) -> bool {
        self.0.iter().all(Zero::is_zero)
    }

    pub fn plus(&self, rhs: &Self) -> Self {
        Self(from_fn(|i| &self.0[i] + &rhs.0[i]))
    }

    pub fn minus(&self, rhs: &Self) -> Self {
        Self(from_fn(|i| &self.0[i] - &rhs.0[i]))
    }

    pub fn scale(&self, scalar: &BigInt) -> Self {
        Self(from_fn(|i| &self.0[i] * scalar))
    }

    pub fn times(&self, rhs: &Self) -> Self {
        let mut out = Self::default();
        for (i, x) in self.0.iter().enumerate() {
            for (j, y) in rhs.0.iter().enumerate() {
                let (slot, neg) = order_finding_s5::words_cyclo_mul_cell(i as u8, j as u8);
                let prod = x * y;
                if neg {
                    out.0[usize::from(slot)] -= prod; // w^4 = -1
                } else {
                    out.0[usize::from(slot)] += prod;
                }
            }
        }
        out
    }

    pub fn conjugate(&self) -> Self {
        Self(from_fn(|i| {
            let (src, neg) = order_finding_s5::words_cyclo_conj_sign(i as u8);
            let coeff = self.0[usize::from(src)].clone();
            if neg { -coeff } else { coeff }
        }))
    }

    pub fn rotate(&mut self) {
        self.0.rotate_right(1);
        for (i, x) in self.0.iter_mut().enumerate() {
            if order_finding_s5::words_cyclo_phase_sign(1u8, i as u8) {
                *x = -std::mem::take(x);
            }
        }
    }

    pub fn real(&self, denominator: &BigInt) -> BigInt {
        let [a, b, _, d] = &self.0;
        floor(a, b - d, denominator)
    }

    pub fn imag(&self, denominator: &BigInt) -> BigInt {
        let [_, b, c, d] = &self.0;
        floor(c, b + d, denominator)
    }
}

// Exact floor of 2^BITS (a + b/sqrt(2)) / denominator. A nonzero radical
// here is irrational. Flooring before division by a positive integer is safe.
fn floor(a: &BigInt, b: BigInt, denominator: &BigInt) -> BigInt {
    let root = ((&b * &b) << (2 * BITS - 1)).sqrt();
    let numerator = (a << BITS) + if b < BigInt::zero() { -root - 1 } else { root };
    if numerator < BigInt::zero() {
        (numerator - denominator + 1) / denominator
    } else {
        numerator / denominator
    }
}

pub(super) struct Word {
    pub matrix: [Omega; 4], // row major
    pub h: usize,
    pub t: u64,
}

impl Word {
    pub fn parse(word: &str) -> Result<Self, String> {
        let one = Omega::integer(BigInt::one());
        let mut m = [one.clone(), Omega::default(), Omega::default(), one];
        let mut h = 0;
        let mut t = 0;
        // Left multiplication applies the next chronological gate.
        for gate in word.bytes() {
            let (kind, h_inc, t_inc) = order_finding_s5::channel14_gate_step(gate)
                .ok_or_else(|| "alphabet is HTSXW (chronological)".to_string())?;
            match kind {
                order_finding_s5::CH14_OP_H => {
                    for j in 0..2 {
                        let sum = m[j].plus(&m[j + 2]);
                        m[j + 2] = m[j].minus(&m[j + 2]);
                        m[j] = sum;
                    }
                }
                order_finding_s5::CH14_OP_X => m.rotate_left(2),
                order_finding_s5::CH14_OP_T => {
                    for z in &mut m[2..] {
                        z.rotate();
                    }
                }
                order_finding_s5::CH14_OP_S => {
                    for z in &mut m[2..] {
                        z.rotate();
                        z.rotate();
                    }
                }
                _ => m.iter_mut().for_each(Omega::rotate),
            }
            h += usize::from(h_inc);
            t += u64::from(t_inc);
        }
        Ok(Self { matrix: m, h, t })
    }
}
