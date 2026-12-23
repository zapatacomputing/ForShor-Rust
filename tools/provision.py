"""Install only the pinned tool distributions into a new private scratch directory."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import zipfile

RUST = '1.100.1-aarch64-apple-darwin'
RUST_HASH = 'aa2fd1d579827bd8c63bfc3c8259cd6ea8ff81b94f014f0666161d479010c024'
VERUS_HASH = 'cd4dadc450ecead8bc9b52a7e14f8da43d9d38d4fc57f157a23fc06a08afa6e3'
RUSTUP_HASH = '63752a1919a3a4793173ec70f8f212621a7ce38ba6a246095984482f4de20f9f'


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def tree_hash(root):
    files = {}
    for path in sorted(root.rglob('*')):
        if path.is_symlink():
            raise ValueError(f'symlink in distribution: {path}')
        if path.is_file():
            files[str(path.relative_to(root))] = digest(path)
    return hashlib.sha256(json.dumps(files, sort_keys=True).encode()).hexdigest()


def provision(rust, archive, rustup, stage):
    if (tree_hash(rust), digest(archive), digest(rustup)) != (RUST_HASH, VERUS_HASH, RUSTUP_HASH):
        raise ValueError('toolchain input drift')
    stage.mkdir(mode=0o700)
    shutil.copytree(rust, stage / 'rustup/toolchains' / RUST)
    (stage / 'bin').mkdir()
    shutil.copy2(rustup, stage / 'bin/rustup')
    with zipfile.ZipFile(archive) as release:
        for entry in release.infolist():
            path = Path(release.extract(entry, stage))
            if path.name in {'verus', 'rust_verify', 'cargo-verus', 'z3'}:
                path.chmod(0o700)
    print(tree_hash(stage))


if __name__ == '__main__':
    os.umask(0o077)
    provision(*map(Path, sys.argv[1:]))
