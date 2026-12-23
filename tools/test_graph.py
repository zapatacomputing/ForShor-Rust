"""Reject mutations of the real declaration, resolution and compiler traces."""
from copy import deepcopy
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile
import unittest

from graph import (BIN, FIXTURE, LIB, EDGES, INPUTS, ROLES, WORKSPACE, check_graph, compile_trace,
                   declare, fixture_manifest, resolved, verify_warm_externs)

ROOT = Path(__file__).resolve().parents[1]


class GraphTests(unittest.TestCase):
    def test_layers(self):
        cases = [({}, {}, 'graph coverage'), (EDGES, {LIB: 'unknown', BIN: 'generic'}, 'unknown role'),
                 ({BIN: [LIB], LIB: [BIN]}, ROLES, 'cycle'),
                 ({BIN: ['other'], LIB: []}, ROLES, 'unknown edge'),
                 (EDGES, {BIN: 'provider', LIB: 'provider'}, 'sibling provider'),
                 (EDGES, {BIN: 'generic', LIB: 'provider'}, 'generic to provider'),
                 ({'a': ['b'], 'b': ['c'], 'c': []},
                  {'a': 'generic', 'b': 'component', 'c': 'provider'}, 'generic to provider')]
        for graph, roles, reason in cases:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                check_graph(graph, roles)

    def test_manifest_controls(self):
        cases = [('component/Cargo.toml', '[dependencies]\nfixture-probe = {path="../consumer"}', 'cycle'),
                 ('consumer/Cargo.toml', '[dev-dependencies]\na = "1"', 'hidden manifest'),
                 ('consumer/Cargo.toml', '[target.\'cfg(unix)\'.dependencies]\na="1"', 'hidden manifest'),
                 ('component/Cargo.toml', '[dependencies]\nfixture-probe={path="/old/phase"}', 'foreign dependency'),
                  ('component/Cargo.toml', '[dependencies]\nx={path="../../other"}', 'foreign dependency'),
                 ('consumer/Cargo.toml', 'layout-api={path="../layout/api"}', 'foreign dependency'),
                 ('layout/Cargo.toml', '[workspace]', 'unlisted build input'),
                 ('layout/Cargo.lock', 'version = 4', 'unlisted build input'),
                 ('Cargo.lock', '[[package]]\nname="stale"\nversion="0.1.0"', 'lock coverage'),
                 ('Cargo.toml', '[workspace.dependencies]\nx="1"', 'workspace coverage'),
                 ('component/build.rs', 'fn main() {}', 'unlisted build input'),
                 ('.cargo/config.toml', '[build]\nrustflags=["-lfoo"]', 'unlisted build input'),
                 ('component/src/lib.rs', 'include!("/old/lib.rs");', 'hidden source import'),
                 ('consumer/src/main.rs', '#[link(name="hidden")] unsafe extern "C" {}', 'hidden source import')]
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            def seed(name):
                dst = root / name
                dst.parent.mkdir(parents=True, exist_ok=True)
                if name == 'Cargo.toml':
                    dst.write_text(fixture_manifest(WORKSPACE))
                elif name == 'Cargo.lock':
                    shutil.copy(ROOT / 'Cargo.lock.fixtures', dst)
                else:
                    shutil.copy(ROOT / name, dst)
            for name in INPUTS:
                seed(name)
            self.assertEqual(declare(root), WORKSPACE.edges)
            for file, addition, reason in cases:
                path = root / file
                path.parent.mkdir(exist_ok=True)
                with path.open('a') as stream:
                    stream.write('\n' + addition)
                with self.subTest(file=file, change=addition), self.assertRaisesRegex(ValueError, reason):
                    declare(root)
                if file in INPUTS:
                    seed(file)
                else:
                    path.unlink()

    def test_real_resolution(self):
        metadata = json.loads((LOGS / 'metadata.stdout').read_text())
        root = Path(metadata['workspace_root'])
        self.assertEqual(resolved(root, metadata, WORKSPACE.edges)[1], WORKSPACE.edges)
        for key in ('workspace_members', 'workspace_default_members'):
            changed = deepcopy(metadata)
            changed[key].append(changed[key][0])
            with self.subTest(field=key), self.assertRaisesRegex(ValueError, 'resolution coverage'):
                resolved(root, changed, WORKSPACE.edges)
        for key, value in [('name', 'alias'), ('dep_kinds', [{'kind': 'dev', 'target': None}])]:
            changed = deepcopy(metadata)
            dep = next(d for node in changed['resolve']['nodes'] for d in node['deps'])
            dep[key] = value
            with self.assertRaisesRegex(ValueError, 'resolution alias or kind'):
                resolved(root, changed, WORKSPACE.edges)
        changed = deepcopy(metadata)
        changed['packages'][0]['targets'].append({})
        with self.assertRaisesRegex(ValueError, 'target coverage'):
            resolved(root, changed, WORKSPACE.edges)
        changed = deepcopy(metadata)
        changed['resolve']['nodes'] = []
        with self.assertRaisesRegex(ValueError, 'resolved edges'):
            resolved(root, changed, WORKSPACE.edges)
        metadata['packages'].pop()
        with self.assertRaisesRegex(ValueError, 'resolution coverage'):
            resolved(root, metadata, WORKSPACE.edges)

    def test_real_compiler_trace(self):
        raw = (LOGS / 'cold.stderr').read_text()
        release = Path(json.loads((LOGS / 'metadata.stdout').read_text())['target_directory']) / 'release'
        lib, edges = compile_trace(raw, release, EDGES)
        self.assertEqual(edges, EDGES)
        with self.assertRaisesRegex(ValueError, 'compiler wrapper'):
            compile_trace(raw.replace(' rustc ', ' unlisted-wrapper rustc '), release, EDGES)
        extern = f'--extern fixture_window={lib}'
        for replacement in ['', '--extern fixture_window=/old/phase/libfixture_window.rlib',
                            extern + ' --extern hidden=x.rlib', extern + ' -L /old/phase',
                            extern + ' -l shadow', extern + ' -C link-arg=/old/project.a']:
            with self.subTest(replacement=replacement), self.assertRaisesRegex(ValueError, 'unexpected compiler inputs'):
                compile_trace(raw.replace(extern, replacement), release, EDGES)
        for trace in ['', raw + raw, re.sub('.*--crate-name fixture_probe.*', '', raw)]:
            with self.assertRaisesRegex(ValueError, 'compiler coverage'):
                compile_trace(trace, release, EDGES)

    def test_warm_extern_digest(self):
        with tempfile.TemporaryDirectory() as td:
            src_root = Path(td) / 'source'
            rel = Path(td) / 'target' / 'release'
            lib_out = rel / 'build' / LIB / '0123456789abcdef' / 'out'
            bin_out = rel / 'build' / BIN / 'fedcba9876543210' / 'out'
            lib_out.mkdir(parents=True)
            bin_out.mkdir(parents=True)
            rlib_top = rel / 'libfixture_window.rlib'
            rlib_out = lib_out / 'libfixture_window-0123456789abcdef.rlib'
            rmeta = lib_out / 'libfixture_window-0123456789abcdef.rmeta'
            bfile = rel / BIN
            rlib_top.write_bytes(b'rlib-bytes')
            rlib_out.write_bytes(b'rlib-bytes')
            rmeta.write_bytes(b'rmeta-bytes')
            bfile.write_bytes(b'bin-bytes')
            dep_ok = f"{bfile}: {src_root / FIXTURE.source(LIB)} {src_root / FIXTURE.source(BIN)}\n"
            bfile.with_suffix('.d').write_text(dep_ok)
            from provision import digest
            events = {
                LIB: {'fresh': True, 'filenames': [str(rlib_top), str(rmeta)]},
                BIN: {'fresh': False, 'filenames': [str(bfile)]},
            }
            expected = {LIB: {'rlib': digest(rlib_top), 'rmeta': digest(rmeta)}, BIN: {'bin': digest(bfile)}}
            cmd = (
                f'rustc --crate-name fixture_probe --edition=2024 {FIXTURE.source(BIN)} '
                f'--error-format=json --json=diagnostic-rendered-ansi,artifacts,future-incompat,unused-externs-silent '
                f'--crate-type bin --emit=dep-info,link -C opt-level=3 -C embed-bitcode=no '
                f'-C overflow-checks=on --check-cfg cfg(docsrs,test) --check-cfg "cfg(feature, values())" '
                f'-C metadata=fedcba9876543210 --out-dir {bin_out} '
                f'--extern fixture_window={rlib_out} --remap-path-prefix={src_root}=. '
                f'--force-warn=unused_crate_dependencies'
            )
            stderr = f'   Running `{cmd}`\n'
            verify_warm_externs(src_root, rel, stderr, events, FIXTURE, expected)
            bad = {**expected, LIB: {'rlib': '0' * 64, 'rmeta': digest(rmeta)}}
            with self.assertRaisesRegex(ValueError, 'warm extern digest mismatch'):
                verify_warm_externs(src_root, rel, stderr, events, FIXTURE, bad)
            for label, mutated in [
                ('extra-extern', stderr.replace(f'{rlib_out}', f'{rlib_out} --extern evil={rlib_out}')),
                ('overflow-off', stderr.replace('overflow-checks=on', 'overflow-checks=off')),
                ('link-lib', stderr.replace('--force-warn=', '-l shadow --force-warn=')),
                ('search-path', stderr.replace('--force-warn=', '-L /evil --force-warn=')),
                ('link-arg', stderr.replace('--force-warn=', '-C link-arg=/evil.a --force-warn=')),
            ]:
                with self.subTest(injection=label), self.assertRaisesRegex(ValueError, 'unexpected warm compiler inputs'):
                    verify_warm_externs(src_root, rel, mutated, events, FIXTURE, expected)
            bfile.with_suffix('.d').write_text(f"{bfile}: {src_root / FIXTURE.source(BIN)} /etc/passwd\n")
            with self.assertRaisesRegex(ValueError, 'warm dep-info mismatch'):
                verify_warm_externs(src_root, rel, stderr, events, FIXTURE, expected)


if __name__ == '__main__':
    LOGS = Path(sys.argv.pop(1)) / '0'
    unittest.main(verbosity=2)
