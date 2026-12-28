//! The comparator's scaled `a = -M` member on the shared gradient, per route,
//! at a declared adder.
//!
//! Every route is a sum of two kinds of step:
//!  * additions into the shared phase-gradient catalyst (the merged exact QFT,
//!    merged rows, constant kicks, LeafY slices) — kicks, priced by the same
//!    law under every adder, as every B2 kick and catalytic QFT is;
//!  * in-register constant additions of the in-place multiplier `MulOddConst`
//!    (route A, and route B-ext's multiplier steps) — ordinary adders, which
//!    follow the declared adder: Gidney `L-1` ANDs with `L-1` live carries, or
//!    Cuccaro `2L-3` Toffolis with one ancilla plus the `L`-qubit register the
//!    controlled constant is loaded into.
//!
//! Under Gidney the counts are the catalytic comparator's Qualtran And counts.

use forshor_schema::AdderChoice;

/// The request's declared adder: Gidney, or Cuccaro (the default).
pub fn declared_adder(request: &serde_json::Value) -> Result<AdderChoice, &'static str> {
    AdderChoice::priced(request.get("adder")).ok_or("adder")
}

/// CT recursion node sizes `m -> copies` (split `m/2`, `m - m/2`, stop below 2).
fn node_sizes(n: u64) -> Vec<(u64, u64)> {
    let mut todo = std::collections::BTreeMap::new();
    let mut out = std::collections::BTreeMap::new();
    todo.insert(n, 1u64);
    while let Some((&m, &k)) = todo.iter().next_back() {
        todo.remove(&m);
        if m < 2 {
            continue;
        }
        *out.entry(m).or_insert(0) += k;
        for h in [m / 2, m - m / 2] {
            *todo.entry(h).or_insert(0) += k;
        }
    }
    out.into_iter().collect()
}

/// One in-register constant addition of width `l`: (Toffoli-class count).
fn adder(l: u64, adder: AdderChoice) -> u64 {
    match (l, adder.is_gidney()) {
        (0 | 1, _) => 0,
        (l, true) => l - 1,
        (l, false) => 2 * l - 3,
    }
}

/// Fixed member cost of one call at width `n`: `(toffoli_class, workspace)`;
/// each Toffoli-class gate (AND or Toffoli) costs 4 T. `None` for an unknown
/// route. Under Cuccaro the workspace is the Gidney workspace plus 2: the
/// controlled constant's `L`-qubit register and the adder's ancilla replace
/// the `L-1` carries.
pub fn cost(route: &str, n: u64, adder_choice: AdderChoice) -> Option<(u64, u64)> {
    let gidney = adder_choice.is_gidney();
    let pad = if gidney { 0 } else { 2 };
    match route {
        "A" => {
            let mul: u64 = (1..n).map(|l| adder(l, adder_choice)).sum();
            let merged = n * (n - 1);
            Some((mul + merged, (2 * n - 3).max(2 * (n - 1)) + pad))
        }
        "B-ext" => {
            let mut total = 0;
            for (m, k) in node_sizes(n) {
                let (l, r) = (m / 2, m - m / 2);
                let mul: u64 = 2 * (0..r).map(|i| adder(m - 1 - i, adder_choice)).sum::<u64>();
                // Merged rows into the gradient: m - i masks plus m - i - 1.
                let rows: u64 = (0..l).map(|i| 2 * (m - i) - 1).sum();
                total += k * (mul + rows);
            }
            Some((total, n / 2 + 2 * n - 1 + pad))
        }
        "B-Y" => {
            // LeafY at every node: constant slices and rows into the gradient.
            let mut total = 0;
            for (m, k) in node_sizes(n) {
                let (wx, wz) = (m / 2 + 1, m - m / 2 + 1);
                let consts: u64 = (0..wz.min(m)).map(|j| m - j - 1).sum();
                let rows: u64 = (0..wx.min(m)).map(|i| 2 * (m - i) - 1).sum();
                total += k * (2 * consts + rows);
            }
            Some((total, 3 * n + 1))
        }
        "B-pp" => {
            // One doubly-controlled constant kick per partial product.
            let mut total = 0;
            for (m, k) in node_sizes(n) {
                let (l, r) = (m / 2, m - m / 2);
                total += k * (l * r * m - r * l * (l - 1) / 2 - l * r * (r - 1) / 2);
            }
            Some((total, 2 * n))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{cost, AdderChoice};

    #[test]
    fn gidney_reproduces_the_catalytic_comparator_counts() {
        assert_eq!(cost("A", 2347, AdderChoice::Gidney), Some((8_256_747, 4692)));
        assert_eq!(cost("B-ext", 2347, AdderChoice::Gidney), Some((16_478_094, 5866)));
        assert_eq!(cost("B-Y", 2347, AdderChoice::Gidney).map(|c| c.0), Some(16_551_240));
        assert_eq!(cost("B-pp", 2347, AdderChoice::Gidney), Some((2_157_458_627, 4694)));
    }

    #[test]
    fn cuccaro_reprices_only_the_in_register_adders() {
        let (a, wa) = cost("A", 2347, AdderChoice::Cuccaro).unwrap();
        // sum_{L=2}^{2346} (2L-3) + merged QFT 2347*2346.
        assert_eq!(a, (2..2347u64).map(|l| 2 * l - 3).sum::<u64>() + 2347 * 2346);
        assert_eq!(wa, 4694);
        assert!(cost("B-ext", 2347, AdderChoice::Cuccaro).unwrap().0 > 16_478_094);
        assert_eq!(cost("B-Y", 2347, AdderChoice::Cuccaro), cost("B-Y", 2347, AdderChoice::Gidney));
        assert_eq!(cost("B-pp", 2347, AdderChoice::Cuccaro), cost("B-pp", 2347, AdderChoice::Gidney));
    }
}
