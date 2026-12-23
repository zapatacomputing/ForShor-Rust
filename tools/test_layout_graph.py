"""Layout-specific checks against real cold build logs and scratch manifests."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

from graph import (ALPHA, API, CLI, INPUTS, LAYOUT, WORKSPACE, declare, fixture_manifest,
                   release_events, resolved, trace_profile)
from rebuild import ROOT


class LayoutGraphTests(unittest.TestCase):
    def test_inputs(self):
        cases = [
            ('row/Cargo.toml', 'layout-provider-alpha = { path = "../alpha" }', 'generic to provider'),
            ('pack/Cargo.toml', 'layout-provider-idfirst = { path = "../idfirst" }', 'generic to provider'),
            ('idfirst/Cargo.toml', 'layout-provider-alpha = { path = "../alpha" }', 'sibling provider'),
            ('alternate/Cargo.toml', 'layout-provider-reverse = { path = "../reverse" }', 'sibling provider'),
            ('reverse/Cargo.toml', 'layout-provider-alternate = { path = "../alternate" }', 'sibling provider'),
            ('row/Cargo.toml', 'layout-provider-reverse = { path = "../reverse" }', 'generic to provider'),
            ('pack/Cargo.toml', 'layout-provider-alternate = { path = "../alternate" }', 'generic to provider'),
            ('alpha/Cargo.toml', 'layout-row = { path = "../row" }', 'declared edges'),
            ('row/Cargo.toml', 'fixture-window = { path = "../../component" }', 'foreign dependency'),
            ('cli/Cargo.toml', '[features]\nextra=[]', 'hidden manifest'),
            ('cli/src/main.rs', 'std::env::args_os();', 'hidden source import'),
            ('api/src/lib.rs', 'mod extra;', 'hidden source import'),
            ('row/build.rs', 'fn main() {}', 'unlisted build input'),
            ('tools/helper.rs', '', 'unlisted build input'),
        ]
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for name in INPUTS:
                dst = root / name
                dst.parent.mkdir(parents=True, exist_ok=True)
                if name == 'Cargo.toml':
                    dst.write_text(fixture_manifest(WORKSPACE))
                elif name == 'Cargo.lock':
                    shutil.copyfile(ROOT / 'Cargo.lock.fixtures', dst)
                else:
                    shutil.copyfile(ROOT / name, dst)
            for file, addition, reason in cases:
                target = root / 'layout' / file
                target.parent.mkdir(exist_ok=True)
                with target.open('a') as stream:
                    stream.write('\n' + addition)
                with self.subTest(file=file, reason=reason), self.assertRaisesRegex(ValueError, reason):
                    declare(root)
                if 'layout/' + file in INPUTS:
                    shutil.copyfile(ROOT / 'layout' / file, target)
                else:
                    target.unlink()
            self.assertEqual(declare(root), WORKSPACE.edges)

    def test_resolution(self):
        root = Path(METADATA['workspace_root'])
        ids, edges = resolved(root, METADATA, WORKSPACE.edges)
        self.assertEqual(edges, WORKSPACE.edges)
        changed = deepcopy(METADATA)
        row = next(n for n in changed['resolve']['nodes'] if ids[n['id']] == 'layout-row')
        cli = next(n for n in changed['resolve']['nodes'] if ids[n['id']] == CLI)
        dep = next(d for d in cli['deps'] if ids[d['pkg']] == ALPHA)
        row['dependencies'].append(dep['pkg'])
        row['deps'].append(dep)
        with self.assertRaisesRegex(ValueError, 'resolved edges'):
            resolved(root, changed, WORKSPACE.edges)
        changed = deepcopy(METADATA)
        changed['packages'][0]['targets'][0]['src_path'] = 'foreign.rs'
        with self.assertRaisesRegex(ValueError, 'foreign target'):
            resolved(root, changed, WORKSPACE.edges)

    def test_release_events(self):
        root = Path(METADATA['workspace_root'])
        release = Path(METADATA['target_directory']) / 'release'
        for label in ('cold', 'noop', 'reverse-disable'):
            raw = (LOGS / (label + '.stdout')).read_bytes()
            events = release_events(root, release, raw, LAYOUT, warnings=label != 'cold')
            self.assertEqual(events.keys(), LAYOUT.dirs.keys())
            rows = [json.loads(line) for line in raw.splitlines()]
            cli = next(row for row in rows if row.get('target', {}).get('name') == CLI)
            changes = [{'target': {**cli['target'], field: value}} for field, value in (
                ('name', 'fixture-probe'), ('name', 'field_layout'), ('kind', ['lib']),
                ('crate_types', ['lib']), ('src_path', 'other.rs'), ('edition', '2021'))]
            changes.extend([{'package_id': 'other'}, {'manifest_path': 'other/Cargo.toml'},
                            {'features': ['extra']}, {'executable': 'other'}])
            for change in changes:
                mutated = [row if row is not cli else row | change for row in rows]
                with self.subTest(label=label, change=change), self.assertRaises(ValueError):
                    release_events(root, release, '\n'.join(map(json.dumps, mutated)), LAYOUT,
                                   warnings=label != 'cold')
            if label == 'reverse-disable':
                diagnostic = next(row for row in rows if row['reason'] == 'compiler-message')
                diagnostic['target']['name'] = CLI
                with self.assertRaisesRegex(ValueError, 'target identity'):
                    release_events(root, release, '\n'.join(map(json.dumps, rows)), LAYOUT, warnings=True)

    def test_observed(self):
        release = Path(METADATA['target_directory']) / 'release'
        trace = (LOGS / 'cold.stderr').read_text()
        libraries, edges = trace_profile(trace, release, LAYOUT.edges, LAYOUT)
        self.assertEqual(edges, LAYOUT.edges)
        for old, new in [
                (str(libraries[ALPHA]), str(libraries[API])),
                (str(libraries[API].with_suffix('.rmeta')), 'other.rmeta'),
                ('-L dependency=', '-L dependency=other/'),
                ('--extern layout_provider_alpha=', '--extern wrong='),
                ('--extern layout_api=', '--extern extra=x --extern layout_api='),
                ('overflow-checks=on', 'overflow-checks=off')]:
            self.assertIn(old, trace)
            with self.subTest(change=new), self.assertRaisesRegex(ValueError, 'unexpected compiler inputs'):
                trace_profile(trace.replace(old, new), release, LAYOUT.edges, LAYOUT)


if __name__ == '__main__':
    LOGS = Path(sys.argv.pop(1)) / '0'
    METADATA = json.loads((LOGS / 'metadata.stdout').read_text())
    unittest.main(verbosity=2)
