//! Live in-process dependency-DAG incremental verification cache and receipt sealer.
//!
//! Security & soundness invariants:
//!   - `#![forbid(unsafe_code)]` (crate root) and 100% float-free (`f32`/`f64` forbidden).
//!   - NEVER trusts participant-supplied digests (`binding_sha256`, `input_sha256`, `cache_key`, etc.).
//!   - Keys strictly by full canonical request bytes + effective dependency/binding bytes +
//!     build edition SHA-256, and verifies exact byte equality on every hit via Verus
//!     `guard::identical` AND response integrity via Verus `guard::seal` / `guard::matches`.
//!   - Tracks active dependency-DAG slots and named DAG nodes so component edits invalidate
//!     stale downstream approvals (including footprint-increasing edits) while `A -> B -> A`
//!     reverts achieve verified hits byte-for-byte identical to cold (`--clean`) execution.

use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub const MAX_RECEIPTS: usize = 4096;
pub const MAX_ACTIVE_SLOTS: usize = MAX_RECEIPTS;
pub const MAX_DAG_NODES: usize = MAX_RECEIPTS;
pub const MAX_CACHED_ENTRY_BYTES: usize = 2 * 1024 * 1024;
const DOMAIN_TAG: &[u8] = b"FS2-RECEIPT-CACHE-V1\x01";

/// Deterministic canonical JSON serialization with sorted keys at every object depth.
pub fn canonical_bytes(v: &Value) -> Vec<u8> {
    let mut out = Vec::new();
    write_canonical(v, &mut out);
    out
}

fn write_canonical(v: &Value, out: &mut Vec<u8>) {
    match v {
        Value::Object(map) => {
            out.push(b'{');
            let mut sorted: BTreeMap<&str, &Value> = BTreeMap::new();
            for (k, val) in map {
                sorted.insert(k.as_str(), val);
            }
            let mut first = true;
            for (k, val) in sorted {
                if !first {
                    out.push(b',');
                }
                first = false;
                let ks = serde_json::to_vec(k).expect("string key");
                out.extend_from_slice(&ks);
                out.push(b':');
                write_canonical(val, out);
            }
            out.push(b'}');
        }
        Value::Array(arr) => {
            out.push(b'[');
            for (idx, item) in arr.iter().enumerate() {
                if idx > 0 {
                    out.push(b',');
                }
                write_canonical(item, out);
            }
            out.push(b']');
        }
        _ => {
            let enc = serde_json::to_vec(v).expect("primitive JSON value");
            out.extend_from_slice(&enc);
        }
    }
}

/// Length-prefixed SHA-256 digest over `(edition, dep_bytes, canonical_req)`.
pub fn compute_key_digest(edition: &[u8], dep_bytes: &[u8], canonical_req: &[u8]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(DOMAIN_TAG);
    hasher.update((edition.len() as u64).to_be_bytes());
    hasher.update(edition);
    hasher.update((dep_bytes.len() as u64).to_be_bytes());
    hasher.update(dep_bytes);
    hasher.update((canonical_req.len() as u64).to_be_bytes());
    hasher.update(canonical_req);
    let dig = hasher.finalize();
    let mut out = [0u8; 32];
    out.copy_from_slice(&dig);
    out
}

pub fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

fn bounded_slot_part(v: Option<&Value>) -> String {
    let raw = v.map(|x| x.to_string()).unwrap_or_default();
    if raw.len() <= 128 {
        raw
    } else {
        let dig = Sha256::digest(raw.as_bytes());
        format!("sha256:{}", hex_encode(&dig))
    }
}

/// Extract a logical dependency-DAG slot identifier and effective dependency bytes
/// strictly from the parsed request (ignoring any participant-supplied digest claims).
pub fn derive_slot_and_deps(data: &Value) -> (String, Vec<u8>) {
    let board = data
        .get("board")
        .and_then(Value::as_str)
        .unwrap_or("unknown");
    let slot = match board {
        "pp" | "ptp" | "full" => {
            if let Some(h) = data.get("head") {
                format!("{board}:head:{}", bounded_slot_part(Some(h)))
            } else {
                let rm = data
                    .get("request")
                    .and_then(|r| r.get("mode"))
                    .and_then(Value::as_str)
                    .unwrap_or("direct");
                format!("{board}:{rm}")
            }
        }
        "compose" => {
            let ro = data
                .get("readout")
                .and_then(Value::as_str)
                .unwrap_or("coherent");
            format!("compose:{ro}")
        }
        "comp_plan" => {
            let act = data
                .get("action")
                .and_then(Value::as_str)
                .unwrap_or("compile");
            format!("comp_plan:{act}")
        }
        "refine" => {
            let kind = if data.get("reference").is_some() {
                "reference"
            } else {
                "spec"
            };
            format!("refine:{kind}")
        }
        "qft" | "iqft" => {
            let ro = data
                .get("readout")
                .and_then(Value::as_str)
                .unwrap_or("coherent");
            format!("{board}:{ro}")
        }
        "comparator" => {
            let kind = data
                .get("kind")
                .or_else(|| data.get("comparator"))
                .and_then(Value::as_str)
                .unwrap_or("scratch");
            format!("comparator:{kind}")
        }
        _ => format!("board:{board}"),
    };
    // Effective dependency bytes = full canonical representation of the entire request
    // object (never trusting shallow participant-supplied hashes).
    let dep_bytes = canonical_bytes(data);
    (slot, dep_bytes)
}

/// Pure integer pool capacity check: returns `Err((pool_index, demand))` if any pool exceeds `cap`.
pub fn check_pool_capacity(pool_demands: &[u64], cap: u64) -> Result<(), (usize, u64)> {
    for (idx, &demand) in pool_demands.iter().enumerate() {
        if demand > cap {
            return Err((idx, demand));
        }
    }
    Ok(())
}

/// Extract qubit footprint (if present) across all board responses.
pub fn extract_footprint_q(resp: &Value) -> Option<u64> {
    let mut best: Option<u64> = None;
    let mut consider = |q: u64| {
        best = Some(best.map_or(q, |cur| cur.max(q)));
    };
    if let Some(q) = resp
        .get("prep_and_ranked")
        .and_then(|v| v.get("peak_qubits"))
        .and_then(Value::as_u64)
    {
        consider(q);
    }
    if let Some(q) = resp
        .get("qubits")
        .and_then(|v| v.get("Q_sched"))
        .and_then(Value::as_u64)
    {
        consider(q);
    }
    if let Some(q) = resp
        .get("bill")
        .and_then(|v| v.get("Q"))
        .and_then(Value::as_u64)
    {
        consider(q);
    }
    if let Some(q) = resp
        .get("ledger")
        .and_then(|v| v.get("live_q").or_else(|| v.get("live_qubits")))
        .and_then(Value::as_u64)
    {
        consider(q);
    }
    if let Some(q) = resp
        .get("plan")
        .and_then(|v| v.get("live_q").or_else(|| v.get("live_qubits")))
        .and_then(Value::as_u64)
    {
        consider(q);
    }
    for key in ["peak_qubits", "Q_sched", "live_q", "disjoint_q"] {
        if let Some(q) = resp.get(key).and_then(Value::as_u64) {
            consider(q);
        }
    }
    if let Some(demands) = resp.get("pool_demands").and_then(Value::as_array) {
        for d in demands {
            if let Some(q) = d.as_u64() {
                consider(q);
            }
        }
    }
    for sub in ["result", "report", "qft_readout", "ctrl_modmul", "envelope_a", "envelope_b"] {
        if let Some(obj) = resp.get(sub) {
            for k in ["live_q", "disjoint_q"] {
                if let Some(q) = obj.get(k).and_then(Value::as_u64) {
                    consider(q);
                }
            }
        }
    }
    if let Some(evals) = resp.get("evaluations").and_then(Value::as_array) {
        for ev in evals {
            if let Some(insts) = ev.get("instances").and_then(Value::as_array) {
                for inst in insts {
                    for k in ["Q", "Q_live"] {
                        if let Some(q) = inst.get(k).and_then(Value::as_u64) {
                            consider(q);
                        }
                    }
                }
            }
        }
    }
    best
}

#[derive(Clone, Debug)]
struct CachedReceipt {
    edition: Vec<u8>,
    dep_bytes: Vec<u8>,
    canonical_req: Vec<u8>,
    key_hex: Vec<u8>,
    reply_bytes: Vec<u8>,
    seal: Vec<u8>,
    footprint_q: Option<u64>,
    approved: bool,
}

#[derive(Clone, Debug)]
struct ActiveSlot {
    key_digest: [u8; 32],
    dep_bytes: Vec<u8>,
    footprint_q: Option<u64>,
    approved: bool,
}

#[derive(Clone, Debug)]
pub struct DagNode {
    pub id: String,
    pub content_bytes: Vec<u8>,
    pub deps: BTreeSet<String>,
    pub approved: bool,
    pub footprint_q: Option<u64>,
    pub valid: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LookupOutcome {
    Hit,
    Miss,
    InvalidatedMiss,
    Bypass,
}

impl LookupOutcome {
    pub fn as_str(&self) -> &'static str {
        match self {
            LookupOutcome::Hit => "hit",
            LookupOutcome::Miss => "miss",
            LookupOutcome::InvalidatedMiss => "invalidated_miss",
            LookupOutcome::Bypass => "bypass",
        }
    }
}

/// Live in-process dependency-DAG incremental verification cache.
pub struct InMemoryDagCache {
    enabled: bool,
    cache_dir_enabled: bool,
    edition: String,
    receipts: BTreeMap<[u8; 32], CachedReceipt>,
    insertion_order: VecDeque<[u8; 32]>,
    active_slots: BTreeMap<String, ActiveSlot>,
    active_slot_order: VecDeque<String>,
    dag_nodes: BTreeMap<String, DagNode>,
    reverse_edges: BTreeMap<String, BTreeSet<String>>,
    hits: u64,
    persistent_hits: u64,
    skipped_computations: u64,
    misses: u64,
    invalidations: u64,
    footprint_invalidations: u64,
    capacity_rejections: u64,
    forged_rejections: u64,
    last_outcome: LookupOutcome,
}

/// Compatibility alias for `InMemoryDagCache`.
pub type DagCache = InMemoryDagCache;

impl InMemoryDagCache {
    pub fn new(edition: String, enabled: bool) -> Self {
        Self {
            enabled,
            cache_dir_enabled: false,
            edition,
            receipts: BTreeMap::new(),
            insertion_order: VecDeque::new(),
            active_slots: BTreeMap::new(),
            active_slot_order: VecDeque::new(),
            dag_nodes: BTreeMap::new(),
            reverse_edges: BTreeMap::new(),
            hits: 0,
            persistent_hits: 0,
            skipped_computations: 0,
            misses: 0,
            invalidations: 0,
            footprint_invalidations: 0,
            capacity_rejections: 0,
            forged_rejections: 0,
            last_outcome: if enabled {
                LookupOutcome::Miss
            } else {
                LookupOutcome::Bypass
            },
        }
    }

    pub fn set_cache_dir_enabled(&mut self, enabled: bool) {
        self.cache_dir_enabled = self.enabled && enabled;
    }

    pub fn is_enabled(&self) -> bool {
        self.enabled
    }

    pub fn hits(&self) -> u64 {
        self.hits
    }

    pub fn persistent_hits(&self) -> u64 {
        self.persistent_hits
    }

    pub fn skipped_computations(&self) -> u64 {
        self.skipped_computations
    }

    pub fn misses(&self) -> u64 {
        self.misses
    }

    pub fn invalidations(&self) -> u64 {
        self.invalidations
    }

    pub fn footprint_invalidations(&self) -> u64 {
        self.footprint_invalidations
    }

    pub fn capacity_rejections(&self) -> u64 {
        self.capacity_rejections
    }

    pub fn forged_rejections(&self) -> u64 {
        self.forged_rejections
    }

    pub fn record_forged_rejection(&mut self) {
        self.forged_rejections += 1;
    }

    pub fn is_approved_response(reply: &Value) -> bool {
        if let Some(ok) = reply.get("ok").and_then(Value::as_bool) {
            return ok;
        }
        matches!(
            reply.get("status").and_then(Value::as_str),
            Some("accepted" | "verified")
        )
    }

    fn is_capacity_refusal(reply: &Value) -> bool {
        matches!(
            reply.get("reason").and_then(Value::as_str),
            Some("capacity_exceeded" | "E:capacity-exceeded")
        ) || reply
            .get("refusal")
            .and_then(|r| r.get("code"))
            .and_then(Value::as_str)
            == Some("E:capacity-exceeded")
    }

    fn sync_slot_dag_nodes(
        &mut self,
        slot: &str,
        dep_bytes: &[u8],
        footprint_q: Option<u64>,
        approved: bool,
    ) {
        let body_id = format!("slot:{slot}:body");
        let cap_id = format!("slot:{slot}:capacity_approval");
        let _ = self.register_dag_node(&body_id, dep_bytes.to_vec(), &[], footprint_q, approved);
        let _ = self.register_dag_node(
            &cap_id,
            dep_bytes.to_vec(),
            &[body_id.as_str()],
            footprint_q,
            approved,
        );
        if !approved {
            if let Some(dn) = self.dag_nodes.get_mut(&body_id) {
                dn.valid = false;
                dn.approved = false;
            }
            if let Some(dn) = self.dag_nodes.get_mut(&cap_id) {
                dn.valid = false;
                dn.approved = false;
            }
        }
    }

    /// Look up a verified cached response by full `(edition, dep_bytes, canonical_req)`.
    /// Every hit checks exact byte equality via Verus `guard::identical` AND Verus `guard::matches`.
    pub fn lookup(&mut self, data: &Value) -> Option<Value> {
        if !self.enabled {
            self.last_outcome = LookupOutcome::Bypass;
            return None;
        }
        let canonical_req = canonical_bytes(data);
        let (slot, dep_bytes) = derive_slot_and_deps(data);
        let digest = compute_key_digest(self.edition.as_bytes(), &dep_bytes, &canonical_req);

        // Check active slot for dependency change / invalidation
        let slot_changed = match self.active_slots.get(&slot) {
            Some(prev) => prev.key_digest != digest || !guard::identical(&prev.dep_bytes, &dep_bytes),
            None => false,
        };

        if let Some(entry) = self.receipts.get(&digest).cloned() {
            // Zero hash-collision trust: verify ALL three key byte vectors with Verus `guard::identical`
            let exact_match = entry.approved
                && guard::identical(&entry.edition, self.edition.as_bytes())
                && guard::identical(&entry.dep_bytes, &dep_bytes)
                && guard::identical(&entry.canonical_req, &canonical_req);
            let seal_ok = guard::matches(&entry.key_hex, &entry.reply_bytes, &entry.seal);
            if exact_match && seal_ok {
                if let Ok(val) = serde_json::from_slice::<Value>(&entry.reply_bytes) {
                    if slot_changed {
                        // Active slot switched back (e.g., B -> A) — update active slot & live DAG nodes
                        self.sync_slot_dag_nodes(&slot, &dep_bytes, entry.footprint_q, entry.approved);
                        self.insert_active_slot(
                            slot,
                            ActiveSlot {
                                key_digest: digest,
                                dep_bytes,
                                footprint_q: entry.footprint_q,
                                approved: entry.approved,
                            },
                        );
                    }
                    self.hits += 1;
                    self.skipped_computations += 1;
                    self.last_outcome = LookupOutcome::Hit;
                    return Some(val);
                }
            }
            // Corrupt or mismatched entry: never trust
            self.forged_rejections += 1;
        }

        if slot_changed {
            self.invalidations += 1;
            self.last_outcome = LookupOutcome::InvalidatedMiss;
        } else {
            self.last_outcome = LookupOutcome::Miss;
        }
        self.misses += 1;
        None
    }

    /// Record a verified persistent-disk hit (`Fs5DagCache`), reconciling stats and populating memory.
    pub fn record_persistent_hit(&mut self, data: &Value, reply: &Value) {
        if !self.enabled || !Self::is_approved_response(reply) {
            return;
        }
        if self.last_outcome == LookupOutcome::InvalidatedMiss && self.invalidations > 0 {
            self.invalidations -= 1;
        }
        if self.misses > 0 {
            self.misses -= 1;
        }
        self.store(data, reply);
        self.hits += 1;
        self.persistent_hits += 1;
        self.skipped_computations += 1;
        self.last_outcome = LookupOutcome::Hit;
    }

    fn insert_active_slot(&mut self, slot: String, val: ActiveSlot) {
        if !self.active_slots.contains_key(&slot) {
            while self.active_slots.len() >= MAX_ACTIVE_SLOTS {
                if let Some(oldest) = self.active_slot_order.pop_front() {
                    self.active_slots.remove(&oldest);
                } else {
                    break;
                }
            }
            self.active_slot_order.push_back(slot.clone());
        }
        self.active_slots.insert(slot, val);
    }

    /// Store a freshly computed response in the cache, sealed with Verus `guard::seal`.
    /// Refused responses (`ok: false` / `status: "refused"`) update active-slot & DAG invalidation
    /// state (including footprint growth) but are NEVER cached in `receipts`!
    pub fn store(&mut self, data: &Value, reply: &Value) {
        if !self.enabled {
            return;
        }
        let canonical_req = canonical_bytes(data);
        let (slot, dep_bytes) = derive_slot_and_deps(data);
        let digest = compute_key_digest(self.edition.as_bytes(), &dep_bytes, &canonical_req);
        let key_hex = hex_encode(&digest).into_bytes();
        let Ok(reply_bytes) = serde_json::to_vec(reply) else {
            return;
        };
        let footprint_q = extract_footprint_q(reply);
        let approved = Self::is_approved_response(reply);
        if !approved && Self::is_capacity_refusal(reply) {
            self.capacity_rejections += 1;
        }

        if let Some(prev) = self.active_slots.get(&slot) {
            if !guard::identical(&prev.dep_bytes, &dep_bytes) {
                let fp_grew = match (prev.footprint_q, footprint_q) {
                    (Some(old_q), Some(new_q)) => new_q > old_q,
                    _ => false,
                };
                if fp_grew || (prev.approved && !approved) {
                    self.footprint_invalidations += 1;
                }
            }
        }
        self.sync_slot_dag_nodes(&slot, &dep_bytes, footprint_q, approved);
        self.insert_active_slot(
            slot,
            ActiveSlot {
                key_digest: digest,
                dep_bytes: dep_bytes.clone(),
                footprint_q,
                approved,
            },
        );

        // Fail-closed: NEVER cache refused responses!
        if !approved {
            return;
        }

        // Never store oversized or unsealed receipts in the cache (fail-closed)
        if canonical_req.len().saturating_add(reply_bytes.len()) > MAX_CACHED_ENTRY_BYTES {
            return;
        }
        let Some(seal) = guard::seal(&key_hex, &reply_bytes) else {
            return;
        };

        if !self.receipts.contains_key(&digest) {
            while self.receipts.len() >= MAX_RECEIPTS {
                if let Some(oldest) = self.insertion_order.pop_front() {
                    self.receipts.remove(&oldest);
                } else {
                    break;
                }
            }
            self.insertion_order.push_back(digest);
        }

        self.receipts.insert(
            digest,
            CachedReceipt {
                edition: self.edition.as_bytes().to_vec(),
                dep_bytes,
                canonical_req,
                key_hex,
                reply_bytes,
                seal,
                footprint_q,
                approved,
            },
        );
    }

    /// Verify a participant-claimed `(key_hex, reply_bytes, seal)` using Verus `guard::matches`,
    /// rejecting any forged or tampered claim.
    pub fn verify_claimed_receipt(&mut self, data: &Value, claimed_reply: &[u8], claim_seal: &[u8]) -> bool {
        let canonical_req = canonical_bytes(data);
        let (_slot, dep_bytes) = derive_slot_and_deps(data);
        let digest = compute_key_digest(self.edition.as_bytes(), &dep_bytes, &canonical_req);
        let key_hex = hex_encode(&digest).into_bytes();
        let ok = guard::matches(&key_hex, claimed_reply, claim_seal);
        if !ok {
            self.forged_rejections += 1;
        }
        ok
    }

    /// Explicitly register a node in the named dependency DAG (rejecting cycles).
    pub fn register_dag_node(
        &mut self,
        id: &str,
        content_bytes: Vec<u8>,
        deps: &[&str],
        footprint_q: Option<u64>,
        approved: bool,
    ) -> Result<(), &'static str> {
        if !self.dag_nodes.contains_key(id) && self.dag_nodes.len() >= MAX_DAG_NODES {
            return Err("dag_capacity_exceeded");
        }
        let dep_set: BTreeSet<String> = deps.iter().map(|s| (*s).to_owned()).collect();
        if dep_set.contains(id) {
            return Err("self_cycle");
        }
        // Check acyclicity: none of `deps` may transitively depend on `id`
        let mut stack: Vec<String> = dep_set.iter().cloned().collect();
        let mut seen = BTreeSet::new();
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur.clone()) {
                continue;
            }
            if cur == id {
                return Err("dag_cycle");
            }
            if let Some(node) = self.dag_nodes.get(&cur) {
                for d in &node.deps {
                    stack.push(d.clone());
                }
            }
        }
        // Update reverse edges
        if let Some(old) = self.dag_nodes.get(id) {
            for old_d in &old.deps {
                if let Some(rev) = self.reverse_edges.get_mut(old_d) {
                    rev.remove(id);
                }
            }
        }
        for d in &dep_set {
            self.reverse_edges
                .entry(d.clone())
                .or_default()
                .insert(id.to_owned());
        }
        self.dag_nodes.insert(
            id.to_owned(),
            DagNode {
                id: id.to_owned(),
                content_bytes,
                deps: dep_set,
                approved,
                footprint_q,
                valid: true,
            },
        );
        Ok(())
    }

    /// Update a DAG node's content/footprint and cascade-invalidate all downstream dependent nodes.
    /// Returns the list of invalidated dependent node IDs.
    pub fn update_dag_node(
        &mut self,
        id: &str,
        new_content_bytes: Vec<u8>,
        new_footprint_q: Option<u64>,
    ) -> Vec<String> {
        let Some(node) = self.dag_nodes.get_mut(id) else {
            return Vec::new();
        };
        if guard::identical(&node.content_bytes, &new_content_bytes) {
            return Vec::new();
        }
        let fp_grew = match (node.footprint_q, new_footprint_q) {
            (Some(old_q), Some(new_q)) => new_q > old_q,
            _ => false,
        };
        node.content_bytes = new_content_bytes;
        node.footprint_q = new_footprint_q;
        node.valid = false;

        let mut invalidated = Vec::new();
        let mut queue = VecDeque::new();
        let mut visited = BTreeSet::new();
        if let Some(rev) = self.reverse_edges.get(id) {
            for dep_id in rev {
                queue.push_back(dep_id.clone());
            }
        }
        while let Some(cur) = queue.pop_front() {
            if !visited.insert(cur.clone()) {
                continue;
            }
            if let Some(dn) = self.dag_nodes.get_mut(&cur) {
                dn.valid = false;
                dn.approved = false;
                invalidated.push(cur.clone());
                self.invalidations += 1;
                if fp_grew {
                    self.footprint_invalidations += 1;
                }
            }
            if let Some(rev) = self.reverse_edges.get(&cur) {
                for nxt in rev {
                    queue.push_back(nxt.clone());
                }
            }
        }
        invalidated
    }

    pub fn dag_node_valid(&self, id: &str) -> bool {
        self.dag_nodes.get(id).is_some_and(|n| n.valid && n.approved)
    }

    pub fn stats_json(&self) -> Value {
        json!({
            "ok": true,
            "board": "cache_stats",
            "cache_enabled": self.enabled,
            "cache_dir_enabled": self.cache_dir_enabled,
            "hits": self.hits,
            "persistent_hits": self.persistent_hits,
            "skipped_computations": self.skipped_computations,
            "misses": self.misses,
            "invalidations": self.invalidations,
            "footprint_invalidations": self.footprint_invalidations,
            "capacity_rejections": self.capacity_rejections,
            "forged_rejections": self.forged_rejections,
            "stored_receipts": self.receipts.len(),
            "active_slots": self.active_slots.len(),
            "dag_nodes": self.dag_nodes.len(),
            "last_outcome": self.last_outcome.as_str(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capacity_41_40_to_91_91_a_b_a_never_caches_refusal() {
        let mut cache = InMemoryDagCache::new("ed_cap".into(), true);
        let req_a = json!({"board": "compose", "readout": "coherent", "n": 20, "pool_capacity": 64});
        let rep_a = json!({"ok": true, "board": "compose", "result": {"disjoint_q": 41, "live_q": 40}});
        assert!(check_pool_capacity(&[41, 40], 64).is_ok());
        assert!(cache.lookup(&req_a).is_none());
        cache.store(&req_a, &rep_a);
        assert!(cache.dag_node_valid("slot:compose:coherent:capacity_approval"));

        let req_b = json!({"board": "compose", "readout": "coherent", "n": 45, "pool_capacity": 64});
        let rep_b = json!({"ok": false, "board": "compose", "reason": "E:capacity-exceeded", "disjoint_q": 91, "live_q": 91, "pool_capacity": 64});
        assert_eq!(check_pool_capacity(&[91, 91], 64), Err((0, 91)));
        assert!(cache.lookup(&req_b).is_none());
        cache.store(&req_b, &rep_b);
        assert_eq!(cache.invalidations(), 1);
        assert_eq!(cache.footprint_invalidations(), 1);
        assert_eq!(cache.capacity_rejections(), 1);
        assert!(!cache.dag_node_valid("slot:compose:coherent:capacity_approval"));
        // Refused B must NOT be cached
        assert!(cache.lookup(&req_b).is_none());

        // Revert to A -> verified hit matching cold byte-for-byte
        assert_eq!(cache.lookup(&req_a), Some(rep_a));
        assert_eq!(cache.hits(), 1);
        assert_eq!(cache.skipped_computations(), 1);
        assert!(cache.dag_node_valid("slot:compose:coherent:capacity_approval"));
    }
}
