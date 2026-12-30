//! Request-dependent layouts and leaf profiles for the ordinary order-finding
//! multiplier. The component ledger has only the peak, not the static layout
//! used by #397's coherent rotations leaf, nor individual phase peaks or CMA leaf censuses.
use super::*;
use forshor_schema::PricedAdder;
use num_bigint::{BigInt, Sign};
use std::collections::BTreeMap;

// All lower limbs have the same unsigned box. Keep sums of their positive and
// negative coefficients and the signed top coefficient instead of every limb.
struct Row {
    pos: N,
    neg: N,
    top: BigInt,
}
impl Row {
    fn new(row: &[BigInt]) -> Self {
        let mut pos = N::zero();
        let mut neg = N::zero();
        for x in &row[..row.len() - 1] {
            if x.sign() == Sign::Minus {
                neg += x.magnitude()
            } else {
                pos += x.magnitude()
            }
        }
        Self {
            pos,
            neg,
            top: row[row.len() - 1].clone(),
        }
    }
    fn width(&self, low: &N, half: &N) -> u64 {
        let top = self.top.magnitude();
        let mut lo = &self.neg * low + top * half;
        let mut hi = &self.pos * low + top * half;
        if self.top.sign() == Sign::Minus {
            lo -= top
        } else {
            hi -= top
        }
        // Signed range [-lo,hi] needs 1 + ceil(log2(max(lo,hi+1))).
        if lo > hi {
            1 + (lo - 1u32).bits()
        } else {
            1 + hi.bits()
        }
    }
}
struct Table {
    threshold: u64,
    k: u64,
    rows: Vec<Row>,
    checks: Vec<usize>,
    scratch: u64,
    adds: bool,
}
impl Table {
    fn read(b: &V) -> Result<Self> {
        let k = nat(&b["k"])? as usize;
        if !(2..=64).contains(&k) {
            return Err("unsupported full arity".into());
        }
        let mut state = (0..k)
            .map(|i| {
                (0..k)
                    .map(|j| BigInt::from(u8::from(i == j)))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let mut rows = state.iter().map(|r| Row::new(r)).collect::<Vec<_>>();
        let mut latest = (0..k).collect::<Vec<_>>();
        let mut scratch = 0;
        let mut adds = false;
        let mut checks = Vec::new();
        for op in b["ops"].as_array().ok_or("table ops")? {
            let tag = nat(&op[0])?;
            let i = nat(&op[1])? as usize;
            if i >= k {
                return Err("table register".into());
            }
            match tag {
                0 | 1 => {
                    let n = nat(&op[2])?;
                    if n > forshor_schema::geometry::limits::MAX_SHIFT {
                        return Err("table shift".into());
                    }
                    for x in &mut state[i] {
                        if tag == 0 {
                            *x <<= n
                        } else {
                            *x >>= n
                        }
                    }
                }
                2 => {
                    scratch = 1;
                    for x in &mut state[i] {
                        *x = -&*x
                    }
                }
                3 => {
                    scratch = 1;
                    adds = true;
                    let j = nat(&op[2])? as usize;
                    let n = nat(&op[4])?;
                    if n > forshor_schema::geometry::limits::MAX_SHIFT || j >= k {
                        return Err("table add".into());
                    }
                    for col in 0..k {
                        let term = &state[j][col] << n;
                        if op[3] == 1 {
                            state[i][col] -= term
                        } else {
                            state[i][col] += term
                        }
                    }
                }
                4 => {
                    checks.push(latest[i]);
                    continue;
                }
                _ => return Err("table op".into()),
            }
            if state[i].iter().any(|x| x.bits() > 2 * forshor_schema::geometry::limits::MAX_SHIFT) {
                return Err("full coefficient range".into());
            }
            latest[i] = rows.len();
            rows.push(Row::new(&state[i]));
        }
        if checks.len() != 2 * k - 1 {
            return Err("table checkpoint arity".into());
        }
        Ok(Self {
            threshold: b["threshold"].as_u64().unwrap_or(u64::MAX),
            k: k as u64,
            rows,
            checks,
            scratch,
            adds,
        })
    }
    fn widths(&self, x: u64, z: u64) -> (u64, Vec<u64>) {
        let limb = x.min(z) / self.k;
        let top = x.max(z) - limb * (self.k - 1);
        let low = (N::from(1u8) << limb) - 1u32;
        let half = N::from(1u8) << (top - 1);
        let sizes = self
            .rows
            .iter()
            .map(|row| row.width(&low, &half))
            .collect::<Vec<_>>();
        let common = sizes.iter().copied().fold(top + 1, u64::max);
        (common, self.checks.iter().map(|&i| sizes[i]).collect())
    }
}

#[derive(Default, Clone, Copy)]
pub(super) struct LeafEntry {
    pub count: u64,
    pub max_offset: u64,
}

#[derive(Default, Clone)]
pub(super) struct Profile {
    reserve: [u64; 2],
    pub peak: u64,
    pub charge: u64,
    pub rotations: u64,
    pub saving: u64,
    pub leaves: BTreeMap<(u64, u64), LeafEntry>,
}
fn product_need(x: u64, z: u64) -> u64 {
    tariffs::leaf_need(x as u32, z as u32, false)
}

fn signed_need(x: u64, z: u64) -> u64 {
    tariffs::leaf_need(x as u32, z as u32, true)
}

impl Profile {
    fn leaf(x: u64, z: u64) -> Self {
        let n = x + z;
        let mut leaves = BTreeMap::new();
        leaves.insert(
            (x, z),
            LeafEntry {
                count: 1,
                max_offset: 0,
            },
        );
        Self {
            rotations: n,
            saving: 16 * n - 8 * x.max(z) - 16,
            // The leaf circuit's own ancillas (`tariffs::leaf_need`); `charge`
            // is the signed shell's excess over them.
            peak: product_need(x, z),
            charge: signed_need(x, z).saturating_sub(product_need(x, z)),
            leaves,
            ..Self::default()
        }
    }
    fn shift_leaf_offsets(&mut self, delta: u64) {
        if delta == 0 {
            return;
        }
        for entry in self.leaves.values_mut() {
            entry.max_offset += delta;
        }
    }
    fn include_scaled(&mut self, other: &Self, mult: u64) -> Result<()> {
        if mult == 0 {
            return Ok(());
        }
        self.rotations = other
            .rotations
            .checked_mul(mult)
            .and_then(|v| self.rotations.checked_add(v))
            .ok_or("rotation count")?;
        self.saving = other
            .saving
            .checked_mul(mult)
            .and_then(|v| self.saving.checked_add(v))
            .ok_or("shell cost")?;
        self.charge = self.charge.max(other.charge);
        self.peak = self.peak.max(other.peak);
        for i in 0..2 {
            self.reserve[i] = self.reserve[i].max(other.reserve[i])
        }
        for (&shape, &leaf) in &other.leaves {
            let scaled = leaf.count.checked_mul(mult).ok_or("leaf census overflow")?;
            let dst = self.leaves.entry(shape).or_default();
            dst.count = dst.count.checked_add(scaled).ok_or("leaf census overflow")?;
            dst.max_offset = dst.max_offset.max(leaf.max_offset);
        }
        Ok(())
    }
    fn include(&mut self, other: &Self) -> Result<()> {
        self.include_scaled(other, 1)
    }
}

enum Node {
    Bands,
    Leaf,
    Split(usize, Vec<usize>),
}
/// 100% iterative tree parser (zero call-stack recursion), supporting `arity <= 127`
/// (`k <= 64`, `2*64 - 1 = 127`) and depth `<= 64`.
fn parse(tokens: &mut std::slice::Iter<'_, V>, nodes: &mut Vec<Node>) -> Result<usize> {
    struct Frame {
        band: usize,
        remaining: usize,
        children: Vec<usize>,
    }
    let mut stack: Vec<Frame> = Vec::new();
    let mut completed: Option<usize> = None;

    loop {
        if let Some(child_id) = completed.take() {
            if let Some(top) = stack.last_mut() {
                top.children.push(child_id);
                top.remaining -= 1;
                if top.remaining == 0 {
                    let frame = stack.pop().unwrap();
                    let id = nodes.len();
                    nodes.push(Node::Split(frame.band, frame.children));
                    completed = Some(id);
                }
                continue;
            } else {
                return Ok(child_id);
            }
        }
        if stack.len() > 64 {
            return Err("full tree depth".into());
        }
        let tag = nat(tokens.next().ok_or("tree end")?)?;
        match tag {
            0 => completed = Some(1),
            1 => completed = Some(0),
            2 => {
                let band = nat(tokens.next().ok_or("tree end")?)? as usize;
                let arity = nat(tokens.next().ok_or("tree end")?)?;
                if arity > 127 {
                    return Err("full tree arity".into());
                }
                if arity == 0 {
                    let id = nodes.len();
                    nodes.push(Node::Split(band, Vec::new()));
                    completed = Some(id);
                } else {
                    let arity_usize = arity as usize;
                    stack.push(Frame {
                        band,
                        remaining: arity_usize,
                        children: Vec::with_capacity(arity_usize),
                    });
                }
            }
            _ => return Err("tree tag".into()),
        }
    }
}
struct Walk {
    tables: Vec<Table>,
    nodes: Vec<Node>,
    root: usize,
    widths: BTreeMap<(usize, u64, u64), (u64, Vec<u64>)>,
    profiles: BTreeMap<(usize, u64, u64), Profile>,
    qfts: BTreeMap<u64, Profile>,
    adder: PricedAdder,
}
impl Walk {
    fn new(req: &V) -> Result<Self> {
        let bands = req["bands"].as_array().ok_or("bands")?;
        if bands
            .iter()
            .filter_map(|b| b["ops"].as_array())
            .map(Vec::len)
            .sum::<usize>()
            > 262_144
        {
            return Err("full layout work limit".into());
        }
        let tables = bands.iter().map(Table::read).collect::<Result<_>>()?;
        let mut nodes = vec![Node::Bands, Node::Leaf];
        let mut root = 0;
        if let Some(tree) = req.get("tree") {
            let mut tokens = tree.as_array().ok_or("tree")?.iter();
            if tokens.len() > 1_000_000 {
                return Err("full tree size".into());
            }
            root = parse(&mut tokens, &mut nodes)?;
            if tokens.next().is_some() {
                return Err("tree tail".into());
            }
        }
        Ok(Self {
            tables,
            nodes,
            root,
            widths: BTreeMap::new(),
            profiles: BTreeMap::new(),
            qfts: BTreeMap::new(),
            adder: PricedAdder::priced(req.get("adder")).ok_or("adder")?,
        })
    }
    fn product(&mut self, id: usize, x: u64, z: u64, depth: usize) -> Result<Profile> {
        if depth > 64 || self.profiles.len() > 200000 {
            return Err("full layout traversal limit".into());
        }
        if let Some(profile) = self.profiles.get(&(id, x, z)) {
            return Ok(profile.clone());
        }
        let width = x.max(z);
        let (index, explicit) = match &self.nodes[id] {
            Node::Leaf => return Ok(Profile::leaf(x, z)),
            Node::Bands => {
                let Some(i) = self.tables.iter().position(|t| t.threshold <= width) else {
                    return Ok(Profile::leaf(x, z));
                };
                (i, None)
            }
            Node::Split(i, children) => (*i, Some(children.clone())),
        };
        let t = self.tables.get(index).ok_or("tree band")?;
        let (k, mut scratch, adds) = (t.k, t.scratch, t.adds);
        let (child, narrow) = self
            .widths
            .entry((index, x, z))
            .or_insert_with(|| t.widths(x, z));
        let w = *child;
        if w >= width {
            return Ok(Profile::leaf(x, z));
        }
        if adds && self.adder.is_gidney() && w >= 2 {
            scratch = scratch.max(w - 1);
        }
        let mut p = Profile::default();
        if let Some(children) = explicit {
            if children.len() != narrow.len() {
                return Err("tree arity".into());
            }
            let pairs: Vec<_> = children
                .into_iter()
                .zip(narrow.iter().copied())
                .collect();
            for (node, bits) in pairs {
                let sub = self.product(node, bits, bits, depth + 1)?;
                p.include(&sub)?;
            }
        } else {
            let sub = self.product(0, w, w, depth + 1)?;
            p.include_scaled(&sub, 2 * k - 1)?;
        }
        let growth = 2 * k * w - x - z;
        p.shift_leaf_offsets(growth);
        p.peak = growth + p.peak.max(scratch);
        for (need, size) in p.reserve.iter_mut().zip([x, z]) {
            *need = need
                .checked_add(w)
                .and_then(|v| v.checked_mul(k))
                .and_then(|v| v.checked_sub(size))
                .filter(|n| *n <= 1 << 48)
                .ok_or("layout size")?;
        }
        self.profiles.insert((id, x, z), p.clone());
        Ok(p)
    }
    fn qft(&mut self, n: u64) -> Result<Profile> {
        if n < 2 {
            return Ok(Profile::default());
        }
        if let Some(p) = self.qfts.get(&n) {
            return Ok(p.clone());
        }
        let (l, r) = (n / 2, n - n / 2);
        let mut p = self.product(self.root, l + 1, r + 1, 0)?;
        p.peak += 2;
        p.shift_leaf_offsets(2);
        for value in &mut p.reserve {
            *value += 1
        }
        let lp = self.qft(l)?;
        let rp = self.qft(r)?;
        p.include(&lp)?;
        p.include(&rp)?;
        self.qfts.insert(n, p.clone());
        Ok(p)
    }
    /// Arithmetic Cooley-Tukey middle profile for a QFT family truncated at `t`.
    fn arithmetic_ct(&mut self, width: u64, t: u64) -> Result<Profile> {
        let mut pending = BTreeMap::from([(width, 1u64)]);
        let mut out = Profile::default();
        while let Some((n, copies)) = pending.pop_last() {
            if n < 2 {
                continue;
            }
            let (l, r) = (n / 2, n - n / 2);
            for half in [l, r] {
                *pending.entry(half).or_default() += copies;
            }
            let mut part = self.product(self.root, t.min(l) + 1, t.min(r) + 1, 0)?;
            part.peak += 2;
            part.shift_leaf_offsets(2);
            out.include_scaled(&part, copies)?;
        }
        Ok(out)
    }
}

pub(super) struct Layout {
    pub sites: BTreeMap<&'static str, Profile>,
    pub ct_sites: BTreeMap<&'static str, Profile>,
    pub static_q: u64,
}
pub(super) fn layout(req: &V, row: &V) -> Result<Layout> {
    let mut walk = Walk::new(req)?;
    let mut sites = BTreeMap::new();
    // The reference multiplier: the first three shapes pad to a (work + 1)-square. Step 4 splits its
    // (scratch + 1)-wide operand into a work-wide and an (n + 4)-wide part, each padded to that square.
    let w = &row["widths"];
    let (y_w, x_w) = (nat(&w["yW"])?, nat(&w["xW"])?);
    let (work_w, scratch_w) = (nat(&w["workW"])?, nat(&w["scratchW"])?);
    let side = work_w + 1;
    let base_registers = x_w + (y_w + 1) + work_w + scratch_w + 1;
    let square = walk.product(walk.root, side, side, 0)?;
    let mut need = BTreeMap::new();
    for (name, x, z) in [
        ("step1", y_w + 1, side),
        ("step2", side, y_w + 2),
        ("step4", side, scratch_w + 1),
        ("step5", y_w + 2, side),
    ] {
        let plain = walk.product(walk.root, x, z, 0)?;
        need.insert(name, plain.reserve);
        let mut p = square.clone();
        let pad = if name == "step4" {
            p.include(&square)?;
            side.checked_sub(z - work_w).ok_or("unsupported balanced expansion")?
        } else {
            x.abs_diff(z)
        };
        p.peak += pad + 2;
        p.shift_leaf_offsets(pad + 2);
        // The IR can decline padding when the provisioned reserve does not
        // fit. The active operand reserve must also fit the live ledger.
        let parts = row["parts"].as_array().ok_or("parts")?;
        let part = parts
            .iter()
            .find(|v| v["xw"] == x && v["zw"] == z)
            .ok_or("phase product")?;
        let expansion = &part["expansion"][0];
        if expansion["xw"] == x && expansion["zw"] == z && expansion["count"] == 1 {
            let mut plain_shifted = plain;
            plain_shifted.shift_leaf_offsets(2);
            plain_shifted.peak = p.peak.max(plain_shifted.peak + 2);
            p = plain_shifted;
        } else if expansion["xw"] != side
            || expansion["zw"] != side
            || expansion["count"] != if name == "step4" { 2 } else { 1 }
        {
            return Err("unsupported balanced expansion".into());
        }
        sites.insert(name, p);
    }
    let mut ct_sites = BTreeMap::new();
    for (name, width) in [
        ("work", work_w),
        ("data", y_w + 1),
        ("scratch", scratch_w),
        ("exponent", x_w),
    ] {
        sites.insert(name, walk.qft(width)?);
        if let Some(comp) = row["arithmetic_ct"].get(name) {
            if let Some(t) = comp["t"].as_u64() {
                ct_sites.insert(name, walk.arithmetic_ct(width, t)?);
            }
        }
    }
    let qres = |name: &str| sites[name].reserve.iter().sum::<u64>();
    let data = (2 + need["step1"][0])
        .max(1 + qres("data"))
        .max(2 + need["step2"][1])
        .max(2 + need["step5"][0]);
    let work = qres("work")
        .max(1 + need["step1"][1])
        .max(1 + need["step2"][0])
        .max(1 + need["step4"][0])
        .max(1 + need["step5"][1]);
    let scratch = qres("scratch").max(1 + need["step4"][1]);
    let static_q = (base_registers - 1) + data + work + scratch + qres("exponent");
    Ok(Layout {
        sites,
        ct_sites,
        static_q,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn iterative_parse_handles_arity_127_and_gt_20k_tokens_and_depth_64() {
        // 1. Arity 127 (k = 64 => 2*64 - 1 = 127) MUST parse cleanly!
        let mut toks127 = vec![json!(2), json!(0), json!(127)];
        toks127.extend(std::iter::repeat_n(json!(0), 127));
        let mut nodes = vec![Node::Bands, Node::Leaf];
        let mut it = toks127.iter();
        let root = parse(&mut it, &mut nodes).expect("arity 127 tree");
        assert!(it.next().is_none());
        match &nodes[root] {
            Node::Split(0, ch) => assert_eq!(ch.len(), 127),
            _ => panic!("expected Split(0, 127)"),
        }

        // Arity 128 MUST fail closed!
        let mut toks128 = vec![json!(2), json!(0), json!(128)];
        toks128.extend(std::iter::repeat_n(json!(0), 128));
        assert!(parse(&mut toks128.iter(), &mut vec![Node::Bands, Node::Leaf]).is_err());

        // 2. > 20,000 tokens (25,000+ tokens) iterative parse with zero stack recursion!
        // Root Split(0, 125) -> each child is Split(0, 100) -> 100 leaves => 3 + 125*(3 + 100) = 12,878,
        // so 2 levels of 125 x 125 => 3 + 125*(3 + 125) = 16,003; let's build 3 + 125*(3 + 127) + 125*(...) ->
        // even simpler: root Split(0, 2) -> left/right each Split(0, 100) -> each Split(0, 125) of leaves = 25,609 tokens!
        let mut big_toks: Vec<V> = Vec::with_capacity(26_000);
        big_toks.extend([json!(2), json!(0), json!(2)]);
        for _ in 0..2 {
            big_toks.extend([json!(2), json!(0), json!(100)]);
            for _ in 0..100 {
                big_toks.extend([json!(2), json!(0), json!(125)]);
                big_toks.extend(std::iter::repeat_n(json!(0), 125));
            }
        }
        assert!(big_toks.len() > 20_000, "len={}", big_toks.len());
        let mut big_nodes = vec![Node::Bands, Node::Leaf];
        let mut big_it = big_toks.iter();
        let big_root = parse(&mut big_it, &mut big_nodes).expect(">20k token tree");
        assert!(big_it.next().is_none());
        assert!(big_root > 200);

        // 3. Depth 64 allowed; depth 65 rejected!
        let mut d64: Vec<V> = Vec::new();
        for _ in 0..64 {
            d64.extend([json!(2), json!(0), json!(1)]);
        }
        d64.push(json!(0));
        assert!(parse(&mut d64.iter(), &mut vec![Node::Bands, Node::Leaf]).is_ok());

        let mut d65: Vec<V> = Vec::new();
        for _ in 0..65 {
            d65.extend([json!(2), json!(0), json!(1)]);
        }
        d65.push(json!(0));
        assert!(parse(&mut d65.iter(), &mut vec![Node::Bands, Node::Leaf]).is_err());
    }
}
