//! Deterministic FS5 SHA-256 persistent dependency-DAG incremental cache bound to
//! build-time source epoch, strict `deny_unknown_fields`, pre-scanned JSON verification,
//! symlink/FIFO rejection, and atomic temp-file-and-rename cache writes.

use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use forshor_schema::{pre_scan_json_object, Refusal, RefusalClass};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

static TMP_NONCE: AtomicU64 = AtomicU64::new(0);

pub const KERNEL_CACHE_EPOCH: &str = match option_env!("D1_SOURCES") {
    Some(s) => s,
    None => "forshor-rust-v1-s5",
};

pub const FS5_CACHE_SCHEMA: &str = "forshor.fs5.cache/v2";
pub const MAX_FS5_CACHE_PAYLOAD_BYTES: usize = 900_000;

pub fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    hex_encode_bytes(&digest)
}

pub fn hex_encode_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

pub fn hex_decode_strict(hex: &str) -> Result<Vec<u8>, Refusal> {
    let bytes = hex.as_bytes();
    if bytes.len() % 2 != 0
        || !bytes
            .iter()
            .all(|&b| order_finding_s5::codec_is_lower_hex(b))
    {
        return Err(Refusal::new(
            "E:cache-tampered",
            RefusalClass::Rejection,
            "cache entry contains malformed non-hex payload bytes",
        ));
    }
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0;
    while i < bytes.len() {
        let hi = match bytes[i] {
            b'0'..=b'9' => bytes[i] - b'0',
            b'a'..=b'f' => bytes[i] - b'a' + 10,
            _ => unreachable!(),
        };
        let lo = match bytes[i + 1] {
            b'0'..=b'9' => bytes[i + 1] - b'0',
            b'a'..=b'f' => bytes[i + 1] - b'a' + 10,
            _ => unreachable!(),
        };
        out.push((hi << 4) | lo);
        i += 2;
    }
    Ok(out)
}

/// Refuse symlinks, directories, FIFOs, and non-regular files before reading.
pub fn read_regular_file_checked(path: &Path) -> Result<Vec<u8>, Refusal> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        Refusal::new(
            "E:io-read",
            RefusalClass::Stop,
            format!("cannot stat file: {}", e),
        )
    })?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return Err(Refusal::new(
            "E:parse-unknown-field",
            RefusalClass::Rejection,
            "refused non-regular file or symlink",
        ));
    }
    if !crate::receipt_frame_bounds_ok(meta.len(), 2_097_152) {
        return Err(Refusal::new(
            "E:parse-oversized",
            RefusalClass::Limit,
            "receipt or cache file exceeds 2 MiB limit",
        ));
    }
    fs::read(path).map_err(|e| {
        Refusal::new(
            "E:io-read",
            RefusalClass::Stop,
            format!("cannot read file: {}", e),
        )
    })
}

/// Fail-closed persistent cache entry carrying canonical request bytes + Verus `guard::seal`
/// frame alongside an index SHA-256 (hashes are indexes only; lookup verifies
/// exact canonical request bytes via Verus `guard::identical` + `guard::matches`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fs5CacheEntry {
    pub schema: String,
    pub epoch: String,
    pub board_family: String,
    pub slot: String,
    pub footprint_q: Option<u64>,
    pub key_hex: String,
    pub canonical_request_hex: String,
    pub response_hex: String,
    pub guard_seal_hex: String,
    pub seal_sha256: String,
}

impl Fs5CacheEntry {
    pub fn parse_strict(bytes: &[u8]) -> Result<Self, Refusal> {
        let trimmed = pre_scan_json_object(bytes).map_err(|e| {
            Refusal::new(
                "E:cache-tampered",
                RefusalClass::Rejection,
                format!("corrupt or non-RFC JSON in cache file: {}", e.reason),
            )
        })?;
        serde_json::from_str::<Self>(trimmed).map_err(|e| {
            Refusal::new(
                "E:cache-tampered",
                RefusalClass::Rejection,
                format!("malformed or injected field in cache file: {}", e),
            )
        })
    }

    fn format_footprint_q(footprint_q: Option<u64>) -> String {
        match footprint_q {
            None => "none".to_string(),
            Some(q) => format!("some:{}", q),
        }
    }

    fn format_seal_key(
        epoch: &str,
        board_family: &str,
        slot: &str,
        footprint_q: Option<u64>,
        key_hex: &str,
    ) -> String {
        format!(
            "{}|{}|{}|{}|{}",
            epoch,
            board_family,
            hex_encode_bytes(slot.as_bytes()),
            Self::format_footprint_q(footprint_q),
            key_hex
        )
    }

    fn compute_seal_sha(
        epoch: &str,
        board_family: &str,
        slot: &str,
        footprint_q: Option<u64>,
        key_hex: &str,
        req_bytes: &[u8],
        resp_bytes: &[u8],
        guard_seal: &[u8],
    ) -> String {
        let seal_input = format!(
            "FS5-CACHE-V2|{}|{}|{}|{}|{}|{}|{}|{}",
            epoch,
            board_family,
            hex_encode_bytes(slot.as_bytes()),
            Self::format_footprint_q(footprint_q),
            key_hex,
            sha256_hex(req_bytes),
            sha256_hex(resp_bytes),
            sha256_hex(guard_seal)
        );
        sha256_hex(seal_input.as_bytes())
    }

    pub fn seal(
        epoch: &str,
        board_family: &str,
        slot: &str,
        footprint_q: Option<u64>,
        key_hex: &str,
        canonical_req_bytes: &[u8],
        response_bytes: &[u8],
    ) -> Result<Self, Refusal> {
        let seal_key = Self::format_seal_key(epoch, board_family, slot, footprint_q, key_hex);
        let guard_seal = guard::seal(seal_key.as_bytes(), response_bytes).ok_or_else(|| {
            Refusal::new(
                "E:cache-io",
                RefusalClass::Limit,
                "cache entry exceeds Verus guard::seal frame bounds",
            )
        })?;
        let seal_sha256 = Self::compute_seal_sha(
            epoch,
            board_family,
            slot,
            footprint_q,
            key_hex,
            canonical_req_bytes,
            response_bytes,
            &guard_seal,
        );
        Ok(Self {
            schema: FS5_CACHE_SCHEMA.to_string(),
            epoch: epoch.to_string(),
            board_family: board_family.to_string(),
            slot: slot.to_string(),
            footprint_q,
            key_hex: key_hex.to_string(),
            canonical_request_hex: hex_encode_bytes(canonical_req_bytes),
            response_hex: hex_encode_bytes(response_bytes),
            guard_seal_hex: hex_encode_bytes(&guard_seal),
            seal_sha256,
        })
    }

    /// Two-stage fail-closed verification:
    ///   1. Internal integrity via Verus `guard::matches` + `guard::identical` -> `E:cache-tampered`
    ///   2. Exact request/slot/key/epoch binding via Verus `guard::identical` + `guard::matches` -> `E:cache-forged`
    pub fn verify(
        &self,
        expected_epoch: &str,
        expected_board_family: &str,
        expected_slot: &str,
        expected_key_hex: &str,
        expected_canonical_req: &[u8],
    ) -> Result<Vec<u8>, Refusal> {
        if !guard::identical(self.schema.as_bytes(), FS5_CACHE_SCHEMA.as_bytes())
            || !crate::receipt_sha256_hex_ok(&self.key_hex)
            || !crate::receipt_sha256_hex_ok(&self.seal_sha256)
        {
            return Err(Refusal::new(
                "E:cache-tampered",
                RefusalClass::Rejection,
                "cache entry schema or hex digest malformed",
            ));
        }
        let stored_req = hex_decode_strict(&self.canonical_request_hex)?;
        let stored_resp = hex_decode_strict(&self.response_hex)?;
        let stored_seal = hex_decode_strict(&self.guard_seal_hex)?;

        // Stage 1: Internal seal integrity (catches any 1-byte tamper of EVERY field in Fs5CacheEntry)
        let internal_key = Self::format_seal_key(
            &self.epoch,
            &self.board_family,
            &self.slot,
            self.footprint_q,
            &self.key_hex,
        );
        let expected_internal_sha = Self::compute_seal_sha(
            &self.epoch,
            &self.board_family,
            &self.slot,
            self.footprint_q,
            &self.key_hex,
            &stored_req,
            &stored_resp,
            &stored_seal,
        );
        if !guard::matches(internal_key.as_bytes(), &stored_resp, &stored_seal)
            || !guard::identical(self.seal_sha256.as_bytes(), expected_internal_sha.as_bytes())
        {
            return Err(Refusal::new(
                "E:cache-tampered",
                RefusalClass::Rejection,
                "cached file failed Verus guard::matches / SHA-256 tamper check",
            ));
        }

        // Stage 2: Exact canonical request + slot + key + epoch binding (catches seeding A under B's key!)
        let expected_seal_key = Self::format_seal_key(
            expected_epoch,
            expected_board_family,
            expected_slot,
            self.footprint_q,
            expected_key_hex,
        );
        if !guard::identical(self.epoch.as_bytes(), expected_epoch.as_bytes())
            || !guard::identical(self.board_family.as_bytes(), expected_board_family.as_bytes())
            || !guard::identical(self.slot.as_bytes(), expected_slot.as_bytes())
            || !guard::identical(self.key_hex.as_bytes(), expected_key_hex.as_bytes())
            || !guard::identical(&stored_req, expected_canonical_req)
            || !guard::matches(expected_seal_key.as_bytes(), &stored_resp, &stored_seal)
        {
            return Err(Refusal::new(
                "E:cache-forged",
                RefusalClass::Rejection,
                "cached approval does not match exact canonical request bytes, slot, or build epoch",
            ));
        }

        Ok(stored_resp)
    }
}

/// Live dependency-DAG incremental cache bound to build-time `KERNEL_CACHE_EPOCH`.
/// Only called AFTER strict validation succeeds, and only stores accepted/verified
/// entries via atomic temp-file-and-rename.
pub struct Fs5DagCache {
    dir: PathBuf,
}

impl Fs5DagCache {
    pub fn open(dir: impl AsRef<Path>) -> Result<Self, Refusal> {
        let p = dir.as_ref().to_path_buf();
        let mut cur = PathBuf::new();
        for comp in p.components() {
            cur.push(comp);
            if cur == Path::new("/tmp") || cur == Path::new("/var") || cur == Path::new("/etc") {
                continue;
            }
            if let Ok(m) = fs::symlink_metadata(&cur) {
                if m.file_type().is_symlink() {
                    return Err(Refusal::new(
                        "E:cache-symlink",
                        RefusalClass::Rejection,
                        format!("cache dir or ancestor is a symlink: {}", cur.display()),
                    ));
                }
            }
        }
        match fs::symlink_metadata(&p) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(Refusal::new(
                        "E:cache-symlink",
                        RefusalClass::Rejection,
                        "cache dir must be a real directory (not symlink)",
                    ));
                }
                if !meta.file_type().is_dir() {
                    return Err(Refusal::new(
                        "E:cache-io",
                        RefusalClass::Rejection,
                        "cache dir must be a real directory (not file or special device)",
                    ));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                fs::create_dir_all(&p).map_err(|e| {
                    Refusal::new(
                        "E:cache-io",
                        RefusalClass::Stop,
                        format!("failed to create cache dir: {}", e),
                    )
                })?;
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    let _ = fs::set_permissions(&p, fs::Permissions::from_mode(0o700));
                }
            }
            Err(e) => {
                return Err(Refusal::new(
                    "E:cache-io",
                    RefusalClass::Stop,
                    format!("stat cache dir: {}", e),
                ));
            }
        }
        Ok(Self { dir: p })
    }

    pub fn dir(&self) -> &Path {
        &self.dir
    }

    pub fn key_hex_for(&self, epoch: &str, board_family: &str, canonical_req_bytes: &[u8]) -> String {
        let key_input = format!(
            "{}|{}|{}",
            epoch,
            board_family,
            sha256_hex(canonical_req_bytes)
        );
        sha256_hex(key_input.as_bytes())
    }

    pub fn key_path_for(
        &self,
        epoch: &str,
        board_family: &str,
        canonical_req_bytes: &[u8],
    ) -> PathBuf {
        self.dir.join(format!(
            "{}.fs5.json",
            self.key_hex_for(epoch, board_family, canonical_req_bytes)
        ))
    }

    fn read_cache_file_checked(path: &Path) -> Result<Option<Vec<u8>>, Refusal> {
        let meta = match fs::symlink_metadata(path) {
            Ok(m) => m,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => {
                return Err(Refusal::new(
                    "E:cache-io",
                    RefusalClass::Stop,
                    format!("cannot stat cache entry: {}", e),
                ))
            }
        };
        if meta.file_type().is_symlink() {
            return Err(Refusal::new(
                "E:cache-symlink",
                RefusalClass::Rejection,
                "refused symlinked cache entry file",
            ));
        }
        if !meta.file_type().is_file() {
            return Err(Refusal::new(
                "E:cache-io",
                RefusalClass::Rejection,
                "refused non-regular cache entry file (FIFO/dir/device)",
            ));
        }
        if !crate::receipt_frame_bounds_ok(meta.len(), 2_097_152) {
            return Err(Refusal::new(
                "E:cache-tampered",
                RefusalClass::Rejection,
                "cache entry file exceeds 2 MiB limit",
            ));
        }
        fs::read(path).map(Some).map_err(|e| {
            Refusal::new(
                "E:cache-io",
                RefusalClass::Stop,
                format!("cannot read cache entry: {}", e),
            )
        })
    }

    fn write_entry_atomic(
        &self,
        final_path: &Path,
        key_hex: &str,
        entry: &Fs5CacheEntry,
    ) -> Result<(), Refusal> {
        let bytes = serde_json::to_vec(entry).expect("serialize cache entry");
        let nonce = TMP_NONCE.fetch_add(1, Ordering::Relaxed);
        let tmp_path = self.dir.join(format!(
            ".tmp.{}.{}.{}.fs5.json",
            std::process::id(),
            nonce,
            key_hex
        ));
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)
            .map_err(|e| {
                Refusal::new(
                    "E:cache-io",
                    RefusalClass::Stop,
                    format!("failed to create temp cache entry: {}", e),
                )
            })?;
        if let Err(e) = file.write_all(&bytes).and_then(|()| file.sync_all()) {
            drop(file);
            let _ = fs::remove_file(&tmp_path);
            return Err(Refusal::new(
                "E:cache-io",
                RefusalClass::Stop,
                format!("failed to write/sync temp cache entry: {}", e),
            ));
        }
        drop(file);
        fs::rename(&tmp_path, final_path).map_err(|e| {
            let _ = fs::remove_file(&tmp_path);
            Refusal::new(
                "E:cache-io",
                RefusalClass::Stop,
                format!("failed to atomically rename cache entry: {}", e),
            )
        })
    }

    /// Fail-closed v1 persistent lookup using Verus `guard::identical` + `guard::matches`.
    /// Returns `Ok(None)` ONLY on clean miss; tampered/forged/symlinked cache files return `Err(Refusal)`.
    pub fn lookup_v1_checked(
        &self,
        edition: &str,
        expected_slot: &str,
        canonical_req_bytes: &[u8],
    ) -> Result<Option<serde_json::Value>, Refusal> {
        let key_hex = self.key_hex_for(edition, "v1", canonical_req_bytes);
        let path = self.dir.join(format!("{}.fs5.json", key_hex));
        let Some(data) = Self::read_cache_file_checked(&path)? else {
            return Ok(None);
        };
        let entry = Fs5CacheEntry::parse_strict(&data)?;
        let resp_bytes = entry.verify(
            edition,
            "v1",
            expected_slot,
            &key_hex,
            canonical_req_bytes,
        )?;
        let val: serde_json::Value = serde_json::from_slice(&resp_bytes).map_err(|e| {
            Refusal::new(
                "E:cache-tampered",
                RefusalClass::Rejection,
                format!("cached JSON failed deserialization: {}", e),
            )
        })?;
        if !crate::memory_dag::InMemoryDagCache::is_approved_response(&val) {
            return Err(Refusal::new(
                "E:cache-forged",
                RefusalClass::Rejection,
                "refused response found in persistent cache",
            ));
        }
        Ok(Some(val))
    }

    pub fn store_v1(
        &self,
        edition: &str,
        slot: &str,
        footprint_q: Option<u64>,
        canonical_req_bytes: &[u8],
        response: &serde_json::Value,
    ) -> Result<(), Refusal> {
        if !crate::memory_dag::InMemoryDagCache::is_approved_response(response) {
            return Ok(());
        }
        let resp_bytes = serde_json::to_vec(response).expect("serialize response");
        if canonical_req_bytes.len().saturating_add(resp_bytes.len()) > MAX_FS5_CACHE_PAYLOAD_BYTES
        {
            return Ok(());
        }
        let key_hex = self.key_hex_for(edition, "v1", canonical_req_bytes);
        let final_path = self.dir.join(format!("{}.fs5.json", key_hex));
        let entry = Fs5CacheEntry::seal(
            edition,
            "v1",
            slot,
            footprint_q,
            &key_hex,
            canonical_req_bytes,
            &resp_bytes,
        )?;
        self.write_entry_atomic(&final_path, &key_hex, &entry)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn mk_tmp(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "forshor_fs5_test_{}_{}",
            std::process::id(),
            tag
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn flip_hex_first(s: &str) -> String {
        let mut b = s.as_bytes().to_vec();
        b[0] = if b[0] == b'0' { b'1' } else { b'0' };
        String::from_utf8(b).unwrap()
    }

    #[test]
    fn persistent_forged_key_and_every_field_tamper_fail_closed() {
        let td = mk_tmp("forged_tamper");
        let cache = Fs5DagCache::open(td.join("c")).unwrap();
        let req_a = b"{\"board\":\"compose\",\"readout\":\"coherent\",\"n\":20}";
        let req_b = b"{\"board\":\"compose\",\"readout\":\"coherent\",\"n\":45}";
        let slot_a = "compose:coherent";
        let rep_a = json!({"ok": true, "board": "compose", "result": {"disjoint_q": 41, "live_q": 40}});
        let rep_b_refused = json!({"ok": false, "board": "compose", "reason": "E:capacity-exceeded"});

        cache.store_v1("ed1", slot_a, Some(41), req_a, &rep_a).unwrap();
        cache.store_v1("ed1", slot_a, Some(91), req_b, &rep_b_refused).unwrap();
        assert!(cache.lookup_v1_checked("ed1", slot_a, req_b).unwrap().is_none());
        assert_eq!(
            cache.lookup_v1_checked("ed1", slot_a, req_a).unwrap(),
            Some(rep_a.clone())
        );

        let err_slot = cache
            .lookup_v1_checked("ed1", "compose:semiclassical", req_a)
            .unwrap_err();
        assert_eq!(err_slot.code, "E:cache-forged");

        let path_a = cache.key_path_for("ed1", "v1", req_a);
        let path_b = cache.key_path_for("ed1", "v1", req_b);
        fs::copy(&path_a, &path_b).unwrap();
        let err_forged = cache.lookup_v1_checked("ed1", slot_a, req_b).unwrap_err();
        assert_eq!(err_forged.code, "E:cache-forged");

        let orig_bytes = fs::read(&path_a).unwrap();
        let orig: Fs5CacheEntry = serde_json::from_slice(&orig_bytes).unwrap();
        let mut mutations: Vec<(&str, Fs5CacheEntry)> = Vec::new();
        let mut m = orig.clone(); m.schema = "forshor.fs5.cache/v3".into(); mutations.push(("schema", m));
        let mut m = orig.clone(); m.epoch = "ed2".into(); mutations.push(("epoch", m));
        let mut m = orig.clone(); m.board_family = "other".into(); mutations.push(("board_family", m));
        let mut m = orig.clone(); m.slot = "Xompose:coherent".into(); mutations.push(("slot", m));
        let mut m = orig.clone(); m.footprint_q = Some(42); mutations.push(("footprint_q_val", m));
        let mut m = orig.clone(); m.footprint_q = None; mutations.push(("footprint_q_none", m));
        let mut m = orig.clone(); m.key_hex = flip_hex_first(&m.key_hex); mutations.push(("key_hex", m));
        let mut m = orig.clone(); m.canonical_request_hex = flip_hex_first(&m.canonical_request_hex); mutations.push(("canonical_request_hex", m));
        let mut m = orig.clone(); m.response_hex = flip_hex_first(&m.response_hex); mutations.push(("response_hex", m));
        let mut m = orig.clone(); m.guard_seal_hex = flip_hex_first(&m.guard_seal_hex); mutations.push(("guard_seal_hex", m));
        let mut m = orig.clone(); m.seal_sha256 = flip_hex_first(&m.seal_sha256); mutations.push(("seal_sha256", m));
        for (field, mutated) in mutations {
            fs::write(&path_a, serde_json::to_vec(&mutated).unwrap()).unwrap();
            let err = cache
                .lookup_v1_checked("ed1", slot_a, req_a)
                .expect_err(&format!("field '{}' mutation was NOT rejected!", field));
            assert_eq!(err.code, "E:cache-tampered", "field={}", field);
        }

        let nul_slot = "compose:nul\0|pipe";
        cache.store_v1("ed1", nul_slot, None, req_a, &rep_a).unwrap();
        assert_eq!(
            cache.lookup_v1_checked("ed1", nul_slot, req_a).unwrap(),
            Some(rep_a)
        );

        let _ = fs::remove_dir_all(&td);
    }

    #[cfg(unix)]
    #[test]
    fn symlink_cache_dir_and_entry_fail_closed() {
        use std::os::unix::fs::symlink;
        let td = mk_tmp("symlink");
        let real = td.join("real");
        fs::create_dir_all(&real).unwrap();
        let link = td.join("link");
        symlink(&real, &link).unwrap();
        let err = Fs5DagCache::open(&link).err().unwrap();
        assert_eq!(err.code, "E:cache-symlink");

        let cache = Fs5DagCache::open(&real).unwrap();
        let req = b"{\"board\":\"compose\"}";
        let dummy = td.join("dummy.json");
        fs::write(&dummy, b"{}").unwrap();
        let entry_path = cache.key_path_for("ed1", "v1", req);
        symlink(&dummy, &entry_path).unwrap();
        let err2 = cache
            .lookup_v1_checked("ed1", "compose:coherent", req)
            .unwrap_err();
        assert_eq!(err2.code, "E:cache-symlink");

        let _ = fs::remove_dir_all(&td);
    }
}
