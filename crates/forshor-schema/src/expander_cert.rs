//! Explicit bipartite expander certificate (`ExpanderCert`) for Mode B syndrome
//! breeding (`arXiv:2612.35432`, Lemma 4.6).
#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};

use crate::envelope::{Refusal, RefusalClass};

pub const MAX_EXPANDER_CERT_M: usize = 256;
pub const MAX_EXPANDER_CERT_CHECKS: usize = 512;
pub const MAX_EXPANDER_CERT_S_MAX: usize = 16;

/// Explicit parity-check matrix certificate for a `(d, gamma)` lossless bipartite expander
/// with `m` variable columns, check degree `d`, verified subset threshold `s_max`,
/// expansion parameter `gamma = gamma_num / gamma_den`, and check rows `h_rows`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExpanderCert {
    pub m: u64,
    pub d: u64,
    pub s_max: u64,
    pub gamma_num: u64,
    pub gamma_den: u64,
    pub h_rows: Vec<Vec<u32>>,
    pub sha256: String,
}

impl ExpanderCert {
    /// Construct a certified disjoint-check-block expander where each variable `v in 0..m`
    /// is adjacent to `d` dedicated check rows (`|N(S)| = d * |S| >= (1 - gamma) * d * |S|`).
    pub fn disjoint_blocks(
        m: u64,
        d: u64,
        s_max: u64,
        gamma_num: u64,
        gamma_den: u64,
        sha256: impl Into<String>,
    ) -> Self {
        let mut h_rows = Vec::with_capacity((m * d) as usize);
        for v in 0..m {
            for _ in 0..d {
                h_rows.push(vec![v as u32]);
            }
        }
        Self {
            m,
            d,
            s_max,
            gamma_num,
            gamma_den,
            h_rows,
            sha256: sha256.into(),
        }
    }

    /// Validate structural bounds and flatten `h_rows` into a `(n_checks * m)` incidence table
    /// ready for `expander_check::verify_expander`.
    pub fn to_flat_matrix(&self) -> Result<(Vec<u8>, usize, usize), Refusal> {
        if self.sha256.trim().is_empty() {
            return Err(Refusal::new(
                "E:mb-qft-no-certificate",
                RefusalClass::Rejection,
                "expander_cert.sha256 must be non-empty",
            ));
        }
        if self.m < 4 || self.m % 4 != 0 {
            return Err(Refusal::new(
                "E:mb-qft-param-range",
                RefusalClass::Rejection,
                format!("expander_cert.m ({}) must satisfy m >= 4 and 4 | m", self.m),
            ));
        }
        if (self.m as usize) > MAX_EXPANDER_CERT_M {
            return Err(Refusal::new(
                "E:mb-qft-param-range",
                RefusalClass::Limit,
                format!(
                    "expander_cert.m ({}) exceeds MAX_EXPANDER_CERT_M ({MAX_EXPANDER_CERT_M})",
                    self.m
                ),
            ));
        }
        let n_checks = self.h_rows.len();
        if n_checks == 0 {
            return Err(Refusal::new(
                "E:mb-qft-no-certificate",
                RefusalClass::Rejection,
                "expander_cert.h_rows must be non-empty",
            ));
        }
        if n_checks > MAX_EXPANDER_CERT_CHECKS {
            return Err(Refusal::new(
                "E:mb-qft-param-range",
                RefusalClass::Limit,
                format!(
                    "expander_cert.h_rows length ({n_checks}) exceeds MAX_EXPANDER_CERT_CHECKS ({MAX_EXPANDER_CERT_CHECKS})"
                ),
            ));
        }
        if self.s_max == 0 || self.s_max > self.m {
            return Err(Refusal::new(
                "E:mb-qft-param-range",
                RefusalClass::Rejection,
                format!("expander_cert.s_max ({}) must be in 1..={}", self.s_max, self.m),
            ));
        }
        if (self.s_max as usize) > MAX_EXPANDER_CERT_S_MAX {
            return Err(Refusal::new(
                "E:mb-qft-param-range",
                RefusalClass::Limit,
                format!(
                    "expander_cert.s_max ({}) exceeds subset enumeration limit ({MAX_EXPANDER_CERT_S_MAX})",
                    self.s_max
                ),
            ));
        }
        if self.d == 0 || self.d > (n_checks as u64) {
            return Err(Refusal::new(
                "E:mb-qft-param-range",
                RefusalClass::Rejection,
                format!("expander_cert.d ({}) must be in 1..={n_checks}", self.d),
            ));
        }
        if self.gamma_den == 0 || self.gamma_num >= self.gamma_den {
            return Err(Refusal::new(
                "E:mb-qft-param-range",
                RefusalClass::Rejection,
                "expander_cert requires 0 <= gamma_num < gamma_den and gamma_den >= 1",
            ));
        }
        let m_usize = self.m as usize;
        let mut flat = vec![0u8; n_checks * m_usize];
        for (c, row) in self.h_rows.iter().enumerate() {
            for &v_u32 in row {
                let v = v_u32 as usize;
                if v >= m_usize {
                    return Err(Refusal::new(
                        "E:mb-qft-no-certificate",
                        RefusalClass::Rejection,
                        format!(
                            "expander_cert.h_rows[{c}] contains variable index {v} >= m ({m_usize})"
                        ),
                    ));
                }
                flat[c * m_usize + v] = 1u8;
            }
        }
        Ok((flat, m_usize, n_checks))
    }
}
