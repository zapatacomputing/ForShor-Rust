//! Chronological, uncontrolled one-qubit Clifford+T words. Adapted from
//! klmpp_synth/exact/{words,ring,certify}.py (op_projective). No floating point.
#![forbid(unsafe_code)]

use num_bigint::BigInt;
use num_traits::{One, ToPrimitive, Zero};
use serde_json::{json, Value};
use std::array::from_fn;

// Coefficients of 1, w, w², w³ with w = exp(i*pi/4), w⁴ = -1.
#[derive(Default)]
struct Cyclo([BigInt; 4]);

impl Cyclo {
    fn phase(mut self, power: u8) -> Self {
        let shift = usize::from(power % 4);
        self.0.rotate_right(shift);
        for (i, x) in self.0.iter_mut().enumerate() {
            if order_finding_s5::words_cyclo_phase_sign(power, i as u8) {
                *x = -std::mem::take(x);
            }
        }
        self
    }

    fn conj(&self) -> Self {
        Self(from_fn(|i| {
            let (src, neg) = order_finding_s5::words_cyclo_conj_sign(i as u8);
            let coeff = self.0[usize::from(src)].clone();
            if neg { -coeff } else { coeff }
        }))
    }

    fn add(&self, rhs: &Self) -> Self {
        Self(from_fn(|i| &self.0[i] + &rhs.0[i]))
    }

    fn sub(&self, rhs: &Self) -> Self {
        Self(from_fn(|i| &self.0[i] - &rhs.0[i]))
    }

    fn mul(&self, rhs: &Self) -> Self {
        let mut result = Self::default();
        for (i, x) in self.0.iter().enumerate() {
            for (j, y) in rhs.0.iter().enumerate() {
                let (slot, neg) = order_finding_s5::words_cyclo_mul_cell(i as u8, j as u8);
                let prod = x * y;
                if neg {
                    result.0[usize::from(slot)] -= prod;
                } else {
                    result.0[usize::from(slot)] += prod;
                }
            }
        }
        result
    }
}

// First column (u,v)/sqrt(2)^h. Unitarity fixes the second column:
// w^det * (-conj(v),conj(u))/sqrt(2)^h.
struct Circuit {
    u: Cyclo,
    v: Cyclo,
    det: u8,
    h: usize,
    t: u64,
}

fn evaluate(word: &[u8]) -> Result<Circuit, String> {
    // A balanced product avoids repeatedly adding word-sized integers for
    // every letter of long, H-heavy inputs. Later gates multiply on the left.
    if word.len() > 256 {
        let (first, last) = word.split_at(word.len() / 2);
        let a = evaluate(first)?;
        let b = evaluate(last)?;
        let phased_v = a.v.phase(b.det);
        return Ok(Circuit {
            u: b.u.mul(&a.u).sub(&b.v.conj().mul(&phased_v)),
            v: b.v.mul(&a.u).add(&b.u.conj().mul(&phased_v)),
            det: (a.det + b.det) % 8,
            h: a.h + b.h,
            t: a.t + b.t,
        });
    }

    let mut u = Cyclo::default();
    u.0[0] = BigInt::one();
    let mut v = Cyclo::default();
    let (mut h, mut t, mut det) = (0, 0, 0);
    for &gate in word {
        let (kind, power, h_inc, t_inc) = order_finding_s5::words_gate_step(gate)
            .ok_or_else(|| "word alphabet is H,S,s,T,t,X,Z".to_string())?;
        match kind {
            order_finding_s5::WORDS_OP_H => {
                (u, v) = (u.add(&v), u.sub(&v));
            }
            order_finding_s5::WORDS_OP_X => {
                std::mem::swap(&mut u, &mut v);
            }
            _ => {
                v = v.phase(power);
            }
        }
        h += usize::from(h_inc);
        t += u64::from(t_inc);
        det = (det + power) % 8;
    }
    Ok(Circuit { u, v, det, h, t })
}

fn check_ceil_sqrt(n: &BigInt, out: &BigInt) -> bool {
    if *n < BigInt::zero() || *out < BigInt::zero() {
        return false;
    }
    let n_is_zero = n.is_zero();
    let out_is_zero = out.is_zero();
    let out_sq_ge_n = out * out >= *n;
    let prev_sq_lt_n = if out_is_zero {
        false
    } else {
        let prev = out - 1u32;
        &prev * &prev < *n
    };
    if !order_finding_s5::words_bigint_ceil_sqrt_ok(
        n_is_zero,
        out_is_zero,
        out_sq_ge_n,
        prev_sq_lt_n,
    ) {
        return false;
    }
    if n.bits() <= 64 {
        let Some(n64) = n.to_u64() else {
            return false;
        };
        let Some(r64) = out.to_u64() else {
            return false;
        };
        order_finding_s5::words_outward_sqrt_ok(n64, r64, true)
    } else {
        true
    }
}

fn ceil_sqrt(n: &BigInt) -> BigInt {
    assert!(*n >= BigInt::zero());
    let root = n.sqrt();
    let exact = &root * &root == *n;
    let out = if exact { root } else { &root + 1u32 };
    assert!(check_ceil_sqrt(n, &out));
    out
}

fn check_floor_sqrt(n: &BigInt, root: &BigInt) -> bool {
    if *n < BigInt::zero() || *root < BigInt::zero() {
        return false;
    }
    // floor(sqrt(n)) = r  <==>  r^2 <= n < (r + 1)^2  <==>  ceil(sqrt(n + 1)) = r + 1.
    let n_plus_1 = n + 1u32;
    let next = root + 1u32;
    if !order_finding_s5::words_bigint_ceil_sqrt_ok(
        false,
        false,
        &next * &next >= n_plus_1,
        root * root < n_plus_1,
    ) {
        return false;
    }
    if n.bits() <= 64 {
        let Some(n64) = n.to_u64() else {
            return false;
        };
        let Some(r64) = root.to_u64() else {
            return false;
        };
        order_finding_s5::words_outward_sqrt_ok(n64, r64, false)
    } else {
        true
    }
}

fn floor_sqrt(n: &BigInt) -> BigInt {
    assert!(*n >= BigInt::zero());
    let root = n.sqrt();
    assert!(check_floor_sqrt(n, &root));
    root
}

// a is odd, d >= 3. Start at cos(2*pi*a/4) = 0. At each halving,
// the two high residue bits select quadrants II and III for the minus sign.
// All bounds are signed integers in units 2^-bits, including for negative a.
fn cosine(a: &BigInt, d: u32, bits: usize) -> (BigInt, BigInt) {
    let scale = BigInt::one() << bits;
    let (mut lo, mut hi) = (BigInt::zero(), BigInt::zero());
    for k in 3..=u64::from(d) {
        lo = floor_sqrt(&((&scale + lo) << (bits - 1)));
        hi = ceil_sqrt(&((&scale + hi) << (bits - 1)));
        if a.bit(k - 1) != a.bit(k - 2) {
            (lo, hi) = (-hi, -lo);
        }
    }
    (lo, hi)
}

fn accumulate(lo: &mut BigInt, hi: &mut BigInt, x: &BigInt, (l, r): (BigInt, BigInt)) {
    if x < &BigInt::zero() {
        *lo += x * r;
        *hi += x * l;
    } else {
        *lo += x * l;
        *hi += x * r;
    }
}

// |tr(P† U)|² = 2 Re(p + q exp(i theta)) / 2^h, with p = u conj(u),
// q = u² w^(-det). Enclose the *floor* after scaling by 2^512. For eighth
// turns combine p and q symbolically first, preserving exact cancellations.
fn trace_bounds(
    p: &Cyclo,
    q: &Cyclo,
    h: usize,
    bits: usize,
    shifted_cosine: impl Fn(usize) -> (BigInt, BigInt),
) -> (BigInt, BigInt) {
    let [x, y, _, z] = &p.0;
    let mut lo = x << (bits + 1);
    let mut hi = lo.clone();
    if y != z {
        let root = floor_sqrt(&(BigInt::one() << (2 * bits + 1)));
        accumulate(&mut lo, &mut hi, &(y - z), (root.clone(), root + 1));
    }
    for (k, coeff) in q.0.iter().enumerate() {
        if !coeff.is_zero() {
            accumulate(&mut lo, &mut hi, &(coeff << 1), shifted_cosine(k));
        }
    }
    let shift = h + (bits - 512);
    (
        (lo >> shift).max(BigInt::zero()),
        (hi >> shift).min(BigInt::one() << 514),
    )
}

// The eigenvalues of P†U lie at +/- alpha after centering the shorter arc.
// Thus min_phi ||U - exp(i phi) P||_op² = 2 - |tr(P†U)|. For integer k,
// k² >= 2^257 - 2^256 |tr| iff k² >= 2^257 - floor(2^256 |tr|).
// Even at trace zero this is ceil(sqrt(2) * 2^128), below the 2^129 cap.
fn units(trace_squared: &BigInt) -> BigInt {
    ceil_sqrt(&((BigInt::one() << 257) - floor_sqrt(trace_squared)))
}

fn certificate(
    circuit: &Circuit,
    gates: usize,
    bits: usize,
    lo: &BigInt,
    hi: &BigInt,
    upper: BigInt,
) -> Value {
    json!({
        "t_count": circuit.t,
        "error_units": upper.to_string(),
        "scope": "uncontrolled_single_qubit_projective_operator",
        "trace": {
            "order": "chronological",
            "gate_count": gates,
            "h_count": circuit.h,
            "det_omega_power": circuit.det,
            "precision_bits": bits,
            "floor_abs_trace_squared_x2_512": [lo.to_string(), hi.to_string()]
        }
    })
}

/// Verify against diag(1, exp(2*pi*i*a/2^d)). Empty word = identity.
/// error_units / 2^128 bounds operator error up to global phase and hence
/// any event probability change, by purification and trace distance. Bounds
/// add under sequential composition. Never lift this guarantee to a control.
pub fn verify(mut a: i64, mut d: u32, word: &str) -> Result<Value, String> {
    if !order_finding_s5::words_domain_ok(d, word.len() as u64) {
        return Err(if d > 256 {
            "phase denominator exponent exceeds 256".into()
        } else {
            "word length exceeds 65536".into()
        });
    }
    let circuit = evaluate(word.as_bytes())?;
    while d > 0 && a & 1 == 0 {
        a >>= 1;
        d -= 1;
    }
    let p = circuit.u.mul(&circuit.u.conj());
    let q = circuit.u.mul(&circuit.u).phase(8 - circuit.det);
    let (p, q) = if d <= 3 {
        let k = (a.rem_euclid(8) as u8) << (3 - d);
        (p.add(&q.phase(k)), Cyclo::default())
    } else {
        (p, q)
    };

    // Refine until both directed bounds round to the same integer. At d>3
    // and u != 0, the trace square is irrational: the automorphism sending
    // z=exp(i theta) to -z fixes Q(w) and flips Re(qz). This term cannot
    // vanish: it would imply (u/conj(u))² = -w^(2 det) z^-2, requiring
    // z in Q(w). At d<=3 a rational result is already exact above.
    let mut bits = 640;
    loop {
        let (lo, hi) = trace_bounds(&p, &q, circuit.h, bits, |k| {
            let n = BigInt::from(a) + (BigInt::from(k) << (d - 3));
            cosine(&n, d, bits)
        });
        let upper = units(&lo);
        match order_finding_s5::words_precision_step_ok(bits as u64, upper == units(&hi)) {
            order_finding_s5::PREC_CONVERGED => {
                return Ok(certificate(&circuit, word.len(), bits, &lo, &hi, upper));
            }
            order_finding_s5::PREC_REFINE => {
                bits *= 2;
            }
            _ => return Err("word precision limit".into()),
        }
    }
}

const PI_BITS: usize = 640;

fn pi_bounds() -> &'static (BigInt, BigInt) {
    // Machin's identity. Each atan(1/b) lies between partial sums ending
    // at indices 143 and 144. Divide positive magnitudes outward, then sign.
    static PI: std::sync::OnceLock<(BigInt, BigInt)> = std::sync::OnceLock::new();
    PI.get_or_init(|| {
        let atan = |b: u32| {
            let scale = BigInt::one() << PI_BITS;
            let mut power = BigInt::from(b);
            let (mut lo, mut hi) = (BigInt::zero(), BigInt::zero());
            for j in 0..=144u32 {
                let term = &scale / (&power * (2 * j + 1));
                if j % 2 == 0 {
                    if j < 144 {
                        lo += &term;
                    }
                    hi += term + 1;
                } else {
                    lo -= &term + 1;
                    hi -= term;
                }
                power *= b * b;
            }
            (lo, hi)
        };
        let (a, b) = atan(5);
        let (c, d) = atan(239);
        (16 * a - 4 * d, 16 * b - 4 * c)
    })
}

// cos(pi*n/d), 0 <= n < 2d. Reflect into [0, pi/2] before multiplying
// by pi. Every product and quotient below has nonnegative operands.
fn cosine_pi(n: u64, d: u64) -> (BigInt, BigInt) {
    let r = n.min(2 * d - n);
    let m = r.min(d - r);
    let (pi_lo, pi_hi) = pi_bounds();
    let x_lo = pi_lo * m / d;
    let x_hi: BigInt = pi_hi * m / d + 1;
    let square_lo = (&x_lo * &x_lo) >> PI_BITS;
    let square_hi: BigInt = ((&x_hi * &x_hi) >> PI_BITS) + 1;

    let mut lo = BigInt::one() << PI_BITS;
    let mut hi = lo.clone();
    let mut term_lo = lo.clone();
    let mut term_hi = hi.clone();
    // Bounds on x^(2j)/(2j)! in the same fixed-point scale. From j=1
    // onward magnitudes decrease. Stop at the even partial sum (upper)
    // and the next odd one (lower); no test for floating-point agreement.
    for j in 1..=81u32 {
        let divisor = (2 * j - 1) * (2 * j);
        term_lo = ((term_lo * &square_lo) >> PI_BITS) / divisor;
        term_hi = ((term_hi * &square_hi) >> PI_BITS) / divisor + 1;
        if j % 2 == 0 {
            lo += &term_lo;
            hi += &term_hi;
        } else {
            lo -= &term_hi;
            if j < 81 {
                hi -= &term_lo;
            }
        }
    }
    if r > d - r {
        (-hi, -lo)
    } else {
        (lo, hi)
    }
}

/// Verify the already selected physical P(pi*num/den) leaf, with the same
/// projective scope and 2^-128 error units as verify. Do not reduce an
/// upstream controlled rotation or a parent angle before selecting the leaf.
/// Requires |num| <= 2^100, 1 <= den <= 2^42 and at most 65536 chronological
/// H, S, s, T, t, X, Z gates. Empty word = identity.
pub fn verify_pi(num: i128, den: u64, word: &str) -> Result<Value, String> {
    let abs_num = num.unsigned_abs();
    if !order_finding_s5::words_pi_domain_ok(
        (abs_num >> 64) as u64,
        abs_num as u64,
        den,
        word.len() as u64,
    ) {
        if abs_num > 1u128 << 100 {
            return Err("phase numerator magnitude exceeds 2^100".into());
        }
        if !(1..=1u64 << 42).contains(&den) {
            return Err("phase denominator outside 1..=2^42".into());
        }
        return Err("word length exceeds 65536".into());
    }
    let circuit = evaluate(word.as_bytes())?;
    let p = circuit.u.mul(&circuit.u.conj());
    let q = circuit.u.mul(&circuit.u).phase(8 - circuit.det);
    // Residue < 2^43, so all subsequent angle operations fit in u64.
    let residue = num.rem_euclid(i128::from(2 * den)) as u64;
    let (p, q) = if (4 * residue) % den == 0 {
        let k = (4 * residue / den) as u8;
        (p.add(&q.phase(k)), Cyclo::default())
    } else {
        (p, q)
    };
    let (lo, hi) = trace_bounds(&p, &q, circuit.h, PI_BITS, |k| {
        let (rn, rd) = order_finding_s5::words_pi_angle_reduce(residue, den, k as u8)
            .expect("verified verify_pi angle reduction domain");
        cosine_pi(rn, rd)
    });
    // A rational trace square can sit exactly on a rounding boundary.
    // Always use the lower trace endpoint, even if the two round differently.
    Ok(certificate(&circuit, word.len(), PI_BITS, &lo, &hi, units(&lo)))
}

#[test]
fn chronological_order() {
    // Each gate is symmetric: reversing an entire word transposes the
    // matrix, which the diagonal target's trace comparison cannot detect.
    for padding in [0, 128] {
        let middle = "Tt".repeat(padding);
        let hx = evaluate(format!("H{middle}X").as_bytes()).unwrap();
        let xh = evaluate(format!("X{middle}H").as_bytes()).unwrap();
        assert_eq!(hx.v.0[0], BigInt::one());
        assert_eq!(xh.v.0[0], -BigInt::one());
    }
}

#[test]
fn bigint_ceil_sqrt_rejects_inward_floor_on_1280bit_cosine_operand() {
    let bits: usize = 640;
    let scale = BigInt::one() << bits;
    // Non-square ~1280-bit operand of exact cosine() shape: (scale + hi) << (bits - 1).
    let n = (&scale + BigInt::from(3u32)) << (bits - 1);
    assert!(n.bits() >= 1279);
    let floor = n.sqrt();
    assert!(&floor * &floor < n);
    let ceil = ceil_sqrt(&n);
    assert_eq!(ceil, &floor + 1u32);
    assert!(check_ceil_sqrt(&n, &ceil));
    // Replacing returned `out` with inward floor `root` MUST fail `words_bigint_ceil_sqrt_ok`!
    assert!(!check_ceil_sqrt(&n, &floor));
    // Too-loose ceiling `ceil + 1` MUST also fail `prev_sq_lt_n`!
    assert!(!check_ceil_sqrt(&n, &(&ceil + 1u32)));
    // Floor sqrt checks exact r^2 <= n < (r + 1)^2 via S5 kernel.
    assert_eq!(floor_sqrt(&n), floor);
    assert!(check_floor_sqrt(&n, &floor));
    assert!(!check_floor_sqrt(&n, &ceil));
    assert!(!check_floor_sqrt(&n, &(&floor - 1u32)));
    // Boundary zero and small <=64-bit checks.
    assert_eq!(ceil_sqrt(&BigInt::zero()), BigInt::zero());
    assert_eq!(floor_sqrt(&BigInt::zero()), BigInt::zero());
    assert!(!check_ceil_sqrt(&BigInt::zero(), &BigInt::one()));
    assert!(check_ceil_sqrt(&BigInt::from(5u32), &BigInt::from(3u32)));
    assert!(!check_ceil_sqrt(&BigInt::from(5u32), &BigInt::from(2u32)));
}
