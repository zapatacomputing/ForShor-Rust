"""Offline, isolated clean builds and differential controls on macOS arm64."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

from graph import (BIN, LIB, FIXTURE, INPUTS, SOURCE, WORKSPACE, built, collect_artifact_digests,
                   compile_trace, compiler_jobs, declare, declare_canonical_root, fixture_manifest,
                   release_events, require, resolved, verify_warm_externs)
from provision import RUST, digest, tree_hash

ROOT = Path(__file__).resolve().parents[1]
TOOLS_HASH = '33c20cfbbd4bcf69dabd3bb5c1861cac3bfa44d1d74a491f3a9bec7bac91284a'
FLAGS = ['--edition=2024', '-C', 'overflow-checks=on', '-C', 'opt-level=3']
ORACLE = bytes(max(cap - used, 0) for cap in range(256) for used in range(256))


def fixture_snapshot(root):
    """Hash the 10 build-graph fixture inputs (deriving Cargo.toml/Cargo.lock when root is the 65-crate workspace)."""
    if root.resolve() == ROOT.resolve():
        out = {}
        for name in sorted(INPUTS):
            if name == 'Cargo.toml':
                out[name] = hashlib.sha256(fixture_manifest(WORKSPACE).encode()).hexdigest()
            elif name == 'Cargo.lock':
                out[name] = digest(root / 'Cargo.lock.fixtures')
            else:
                out[name] = digest(root / name)
        return out
    return {name: digest(root / name) for name in sorted(INPUTS)}


def warm_build(build, label, expected):
    result = build.cargo(label)
    events = release_events(build.root, build.release, result.stdout, build.selected, warnings=True)
    rebuilt = sorted(name for name, event in events.items() if not event['fresh'])
    compiled = sorted(name for name, _ in compiler_jobs(result.stderr.decode(), build.selected))
    require(compiled == rebuilt == sorted(expected), label + ' rebuild footprint')
    build.extern_digests = verify_warm_externs(
        build.root, build.release, result.stderr.decode(), events, build.selected, build.extern_digests
    )
    return dict(rebuilt=rebuilt, reused=sorted(name for name, event in events.items() if event['fresh']))


class Build:
    def __init__(self, work, stage, denied, logs, *, source=ROOT, workspace=WORKSPACE, selected=FIXTURE):
        self.logs = logs
        logs.mkdir()
        self.work = work
        self.root = work / 'source'
        self.workspace = workspace
        self.selected = selected
        self.verus = stage / 'verus-arm64-macos'
        self.release = work / 'target/release'
        self.extern_digests = {}
        self.env = dict(PATH=f'{stage}/bin:{stage}/rustup/toolchains/{RUST}/bin:/usr/bin:/bin',
                        RUSTUP_HOME=str(stage / 'rustup'), RUSTUP_TOOLCHAIN=RUST,
                        CARGO_HOME=str(work / 'cargo'), CARGO_TARGET_DIR=str(work / 'target'),
                        RUSTFLAGS=f'--remap-path-prefix={self.root}=.',
                        CARGO_NET_OFFLINE='true', HOME=str(work), TMPDIR=str(work), LC_ALL='C')
        self.policy = ('(version 1)(allow default)(deny network*)'
                       f'(deny file-read* file-write* (subpath {json.dumps(str(denied))}))'
                       f'(deny file-read* file-write* (subpath {json.dumps(str(ROOT))}))')
        from_root = source.resolve() == ROOT.resolve()
        for name in workspace.inputs:
            dst = self.root / name
            dst.parent.mkdir(parents=True, exist_ok=True)
            if from_root and name == 'Cargo.toml':
                dst.write_text(fixture_manifest(WORKSPACE))
            elif from_root and name == 'Cargo.lock':
                shutil.copyfile(source / 'Cargo.lock.fixtures', dst)
            else:
                shutil.copyfile(source / name, dst)
        for parent in [self.root, *self.root.parents]:
            for config in ('config', 'config.toml'):
                require(not (parent / '.cargo' / config).exists(), 'ambient Cargo configuration')
        self.events = {}

    def run(self, label, args, *, runtime=False, failure=None, only_executable=None):
        policy = self.policy
        if runtime:
            policy += ('(deny process-fork)(deny file-write*)'
                       '(deny file-read* (subpath "/Users") (subpath "/private/var/folders")'
                       ' (subpath "/private/tmp") (subpath "/opt"))'
                       f'(allow file-read* (subpath {json.dumps(str(self.work))}))')
        if only_executable is not None:
            policy += f'(deny process-exec)(allow process-exec (literal {json.dumps(str(only_executable))}))'
        command = ['/usr/bin/sandbox-exec', '-p', policy, *map(str, args)]
        start = time.monotonic()
        proc = subprocess.run(command, cwd=self.root, env=self.env, capture_output=True, timeout=90)
        event = dict(command=command, seconds=time.monotonic() - start, rc=proc.returncode)
        for stream in ('stdout', 'stderr'):
            path = self.logs / f'{label}.{stream}'
            path.write_bytes(getattr(proc, stream))
            event[stream] = digest(path)
        self.events[label] = event
        (self.logs / 'events.json').write_text(json.dumps(self.events, indent=2) + '\n')
        if failure:
            require(proc.returncode != 0 and failure in proc.stderr + proc.stdout, label + ' did not fail as expected')
        else:
            require(proc.returncode == 0, label + ' failed; inspect stderr')
        return proc

    def selection(self):
        if self.selected == self.workspace:
            return ['--workspace']
        return [f'-p{name}' for name in self.selected.dirs]

    def cargo(self, label, *, failure=None):
        return self.run(label, ['cargo', 'build', *self.selection(), '--frozen', '--offline', '--release',
                                '-vv', '--message-format=json'], failure=failure)

    def cold_graph(self):
        # Metadata always resolves the whole workspace, even for a package selection.
        declared = declare(self.root, self.workspace)
        metadata = self.run('metadata', ['cargo', 'metadata', '--format-version=1', '--frozen', '--offline'])
        ids, edges = resolved(self.root, json.loads(metadata.stdout), declared, self.workspace)
        expected = {name: edges[name] for name in self.selected.dirs}
        observed = built(self.root, self.release, self.cargo('cold'), ids, expected, self.selected)
        self.extern_digests = observed['extern_digests']
        return dict(declarations=declared, resolved=edges, built=observed)

    def check_libraries(self, label, binary):
        libs = self.run(label + '-libs', ['otool', '-L', binary]).stdout.decode().splitlines()[1:]
        names = {line.strip().split(' (')[0] for line in libs}
        require(names and names <= {'/usr/lib/libSystem.B.dylib', '/usr/lib/libiconv.2.dylib',
                                  '/usr/lib/libobjc.A.dylib'}, 'unexpected native library')

    def check_binary(self, label, binary):
        self.check_libraries(label, binary)
        proc = self.run(label, [binary], runtime=True, only_executable=binary)
        require(proc.stdout == ORACLE and not proc.stderr, label + ' oracle mismatch')

    def isolation_controls(self, probe):
        self.run('read-denied', ['cat', probe], failure=b'Operation not permitted')
        self.run('runtime-read', ['cat', probe], runtime=True, failure=b'Operation not permitted')
        self.run('fork-denied', ['/bin/sh', '-c', '/usr/bin/true && /usr/bin/true'],
                 runtime=True, failure=b'Operation not permitted')

    def cold(self, probe):
        self.isolation_controls(probe)
        graph = self.cold_graph()
        binary = self.release / BIN
        self.check_binary('release', binary)
        stripped = self.work / 'stripped'
        self.run('strip', ['strip', '-o', stripped, binary])
        self.check_binary('stripped', stripped)
        return dict(**graph, stripped=digest(stripped))

    def hidden_link_control(self, expected):
        # Simulate a stale external dependency using only this scratch build's own bytes.
        extra = self.work / 'unlisted/libshadow.rlib'
        extra.parent.mkdir()
        shutil.copyfile(self.release / 'libfixture_window.rlib', extra)
        self.env['RUSTFLAGS'] += f' --extern shadow={extra}'
        proc = self.cargo('undeclared')
        release_events(self.root, self.release, proc.stdout, self.selected)
        trace = proc.stderr.decode()
        require(f'--extern shadow={extra}' in trace, 'missing adverse compiler invocation')
        try:
            compile_trace(trace, self.release, expected)
        except ValueError as error:
            require(str(error) == 'unexpected compiler inputs', 'incorrect adverse refusal')
            return
        raise ValueError('undeclared compiler input accepted')

    def verify(self):
        flags = [*FLAGS, self.env['RUSTFLAGS']]
        cmd = [self.verus / 'verus', '--no-cheating', '--compile', *flags, '--crate-type=lib',
               '--crate-name=fixture_window', '--out-dir', self.work, SOURCE[LIB]]
        proof = self.run('verify', cmd)
        require(re.search(rb'verification results:: 1 verified, 0 errors', proof.stdout), 'vacuous proof')
        lib = self.work / 'libfixture_window.rlib'
        consumer = self.work / 'verified-link'
        self.run('link', ['rustc', *flags, '--extern', f'fixture_window={lib}', '-L',
                          f'dependency={self.verus}', '-o', consumer, SOURCE[BIN]])
        self.check_binary('verified', consumer)
        src = self.root / SOURCE[LIB]
        original = src.read_text()
        for label, old, new in [('mutant-clamp', '        0\n', '        1\n'),
                                ('mutant-balance', '        capacity - used\n', '        capacity\n')]:
            require(original.count(old) == 1, 'mutant insertion')
            src.write_text(original.replace(old, new))
            shutil.copyfile(src, self.logs / (label + '.rs'))
            result = self.run(label, [a for a in cmd if a != '--compile'], failure=b'postcondition not satisfied')
            require(b'0 verified, 1 errors' in result.stdout, 'mutant not killed by proof')
        src.write_text(original)
        return dict(component=digest(lib), consumer=digest(consumer))

    def edits(self):
        src = self.root / SOURCE[LIB]
        original = src.read_text()
        binary = self.release / BIN
        src.write_text(original.replace('        0\n', '        1\n'))
        warm_build(self, 'edit-B', [LIB, BIN])
        expected = bytes((c - u if c > u else 1) for c in range(256) for u in range(256))
        require(self.run('B', [binary], runtime=True, only_executable=binary).stdout == expected, 'stale edit')
        src.write_text(original)
        warm_build(self, 'restore-A', [LIB, BIN])
        self.check_binary('restored', binary)
        trap = original.replace('        capacity - used\n',
                                '        assert!(capacity > used, "disabled subtraction");\n        capacity - used\n')
        src.write_text(trap)
        warm_build(self, 'trap-build', [LIB, BIN])
        self.check_binary('trap', binary)
        src.write_text(trap.replace('if used >= capacity', 'if used > capacity'))
        warm_build(self, 'trigger-build', [LIB, BIN])
        self.run('trigger', [binary], runtime=True, only_executable=binary, failure=b'disabled subtraction')


def rebuild(stage, denied, probe, logs):
    require(tree_hash(stage) == TOOLS_HASH, 'staged tool drift')
    require(denied in probe.parents and probe.is_file() and probe.read_bytes(), 'bad denial control')
    declare_canonical_root(ROOT)
    logs.mkdir()
    snapshot = fixture_snapshot(ROOT)
    results = []
    for index in range(2):
        with tempfile.TemporaryDirectory(dir=stage.parent) as td:
            build = Build(Path(td), stage, denied, logs / str(index))
            require(all(digest(build.root / path) == sha for path, sha in snapshot.items()), 'copy drift')
            results.append(build.cold(probe))
            (build.logs / 'cold.json').write_text(json.dumps(results[-1], indent=2) + '\n')
            if index == 0:
                verified = build.verify()
                build.edits()
            else:
                build.hidden_link_control(results[index]['built']['edges'])
    require(results[0] == results[1], 'cold artifact drift')
    require(tree_hash(stage) == TOOLS_HASH, 'tool drift during build')
    require(fixture_snapshot(ROOT) == snapshot, 'source drift')
    (logs / 'result.json').write_text(json.dumps(dict(inputs=snapshot, stage=TOOLS_HASH, cold=results,
                                                    verified=verified, oracle_bytes=len(ORACLE)), indent=2) + '\n')
    print('PASS isolated rebuild, verified link, mutations, edits, traps and exhaustive differential')


if __name__ == '__main__':
    os.umask(0o077)
    rebuild(*(Path(arg).resolve() for arg in sys.argv[1:]))
