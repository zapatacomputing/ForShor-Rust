use super::{BigInt, Omega, One, Zero, BITS, OUTPUT};
use std::array::from_fn;

#[derive(Default)]
struct Complex {
    re: BigInt,
    im: BigInt,
}

impl Complex {
    fn inner(&self, rhs: &Self) -> BigInt {
        &self.re * &rhs.re + &self.im * &rhs.im
    }
}

pub(super) struct Target {
    phase: Complex,
    exact: Option<Omega>,
}

// 96 terms at x = 1/d. Alternating remainder <= 5^-193 < 2^-384.
fn atan_recip(d: u32) -> BigInt {
    let mut power = BigInt::from(d);
    let mut sum = BigInt::zero();
    for k in 0..96u32 {
        sum += (BigInt::one() << BITS) / (&power * (2 * k + 1));
        power *= -i64::from(d * d);
    }
    sum
}

impl Target {
    pub fn new(num: i128, den: i128) -> Self {
        let n = (num + den).rem_euclid(2 * den) - den;
        if (4 * n) % den == 0 {
            let mut w = Omega::integer(BigInt::one());
            for _ in 0..(4 * n / den).rem_euclid(8) {
                w.rotate();
            }
            let phase = Complex {
                re: w.real(&BigInt::one()),
                im: w.imag(&BigInt::one()),
            };
            return Self { phase, exact: Some(w) };
        }

        // Machin: |angle error| < (20*97+1) ulps after exact reduction.
        let pi = atan_recip(5) * 16u32 - atan_recip(239) * 4u32;
        let x = (pi * n) / den;
        let unit = BigInt::one() << BITS;
        let mut term = unit.clone();
        let mut phase = Complex { re: unit.clone(), im: BigInt::zero() };
        // exp(i*x), |x| < 4. Each local truncation affects the sum by
        // < exp(4) ulps. Taylor remainder <= 4^161/161! < 2^-384.
        // Thus each coordinate is within 2^15 ulps, including angle error.
        for j in 1..=160u32 {
            term = (term * &x) / (&unit * j);
            match j % 4 {
                0 => phase.re += &term,
                1 => phase.im += &term,
                2 => phase.re -= &term,
                _ => phase.im -= &term,
            }
        }
        Self { phase, exact: None }
    }

    // For branch K with K†K=pI, L=|tr(P†K)|². The square of its
    // probability-weighted projective distance is 2p² - sqrt(p³ L).
    pub fn operator(&self, k: &[Omega; 4], p: &Omega, den: &BigInt) -> BigInt {
        if let Some(w) = &self.exact {
            if k[1].zero() && k[2].zero() && k[0].times(w) == k[3] {
                return BigInt::zero();
            }
        }
        let prob_lo = p.real(den);
        let prob_hi = &prob_lo + 1u32;
        let diag = k[0]
            .times(&k[0].conjugate())
            .plus(&k[3].times(&k[3].conjugate()));
        let z = k[0].times(&k[3].conjugate());
        let cross = z.real(den) * &self.phase.re - z.imag(den) * &self.phase.im;
        // L = diag + 2 Re(z exp(i theta)). |z|<=1. Two products,
        // each with coordinate errors <1 and <=2^15 ulps respectively.
        let trace_sq = diag.real(den) + ((cross * 2u32) >> BITS);
        let (_, ulp_margin) = order_finding_s5::channel14_choi_outward_params(
            BITS as u32,
            OUTPUT as u32,
            18,
        )
        .expect("verified choi outward params");
        let trace_sq_lo = (trace_sq - ulp_margin).max(BigInt::zero());
        let square = &prob_hi * &prob_hi * 2u32 - (prob_lo.pow(3) * trace_sq_lo).sqrt();
        square.sqrt() + 1u32
    }

    // See README for the trace-norm reduction. Work with unnormalized Choi
    // matrices, row-major vectorization, and an integer Hermitian approximation.
    pub fn event(&self, choi: &[[Omega; 4]; 4], den: &BigInt, limit: BigInt) -> BigInt {
        if limit.is_zero() {
            return limit;
        }
        let mut a: [[Complex; 4]; 4] = Default::default();
        for i in 0..4 {
            for j in i..4 {
                let mut re = choi[i][j].real(den);
                let mut im = choi[i][j].imag(den);
                if i == 0 && j == 0 {
                    re -= BigInt::one() << BITS;
                }
                if i == 0 && j == 3 {
                    re -= &self.phase.re;
                    im += &self.phase.im;
                }
                a[j][i] = Complex { re: re.clone(), im: -&im };
                a[i][j] = Complex { re, im };
            }
        }
        // Enforce exact zero trace (includes subtracting the ideal (3,3)).
        a[3][3].re = -(&a[0][0].re + &a[1][1].re + &a[2][2].re);

        // Newton identities for det(xI+A), tr A=0. All divisions exact.
        let square: [[Complex; 4]; 4] = from_fn(|i| {
            from_fn(|j| {
                let mut entry = Complex::default();
                for k in 0..4 {
                    let (u, v) = (&a[i][k], &a[k][j]);
                    entry.re += &u.re * &v.re - &u.im * &v.im;
                    entry.im += &u.re * &v.im + &u.im * &v.re;
                }
                entry
            })
        });
        let mut tr2 = BigInt::zero();
        let mut tr3 = BigInt::zero();
        let mut tr4 = BigInt::zero();
        for (u, v) in a.iter().flatten().zip(square.iter().flatten()) {
            tr2 += u.inner(u);
            tr3 += u.inner(v);
            tr4 += v.inner(v);
        }
        let e4 = (&tr2 * &tr2 - tr4 * 2u32) / 8u32;
        let e3 = tr3 / 3u32;
        let e2 = -tr2 / 2u32;
        let mut lo = BigInt::zero();
        let mut hi = limit; // independently safe by triangle inequality
        let (ev_shift, ulp_margin) = order_finding_s5::channel14_choi_outward_params(
            BITS as u32,
            OUTPUT as u32,
            18,
        )
        .expect("verified choi outward params");
        while &lo + 1u32 < hi {
            let mid = (&lo + &hi) >> 1usize;
            // Operator rounding error <= 2^18 ulps by max row sum. The
            // three largest eigenvalues remain positive after this shift:
            // true J is PSD minus rank one, and mid >= 1 output unit.
            let x = (&mid << (ev_shift as usize)) - ulp_margin;
            let det = ((&x * &x + &e2) * &x + &e3) * &x + &e4;
            if det >= BigInt::zero() {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        hi
    }
}
