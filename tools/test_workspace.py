"""Compare workspace rebuilds and a signalled Cargo job with clean releases."""
import json
import os
from pathlib import Path
import sys
import tempfile

from graph import (API, BIN, CLI, INPUTS, LAYOUT, LIB, REVERSE, WORKSPACE, collect_artifact_digests,
                   compiler_jobs, declare_canonical_root, release_events, require)
from provision import digest, tree_hash
from rebuild import Build, ROOT, TOOLS_HASH, fixture_snapshot, warm_build
from test_layout import EXAMPLE, check_record, layout_tests, refuse, replace_once


def snapshot(root):
    return fixture_snapshot(root)


def observe(build, label, variant):
    """New processes for every observation, including after a retry."""
    binary = build.release / CLI
    build.check_binary(label + '-fixture', build.release / BIN)
    build.check_libraries(label, binary)
    for op in ('row', 'pack'):
        prefix = f'{label}-{op}-'
        check_record(build, binary, prefix + 'short', op, 'reverse', EXAMPLE[:2])
        refuse(build, binary, prefix + 'unknown', [f'v1 {op} absent a=1'], 'Unknown')
        for key in ('reverse', 'alternate', 'alpha', 'idfirst'):
            if variant == 'api' or (variant == 'leaf' and key == 'reverse'):
                reason = 'Limit' if variant == 'api' else 'Inapplicable'
                refuse(build, binary, prefix + key, [f'v1 {op} {key} zone=NW,id=004,aisle=B7'], reason)
            else:
                check_record(build, binary, prefix + key, op, key, EXAMPLE)
    replies = {name.removeprefix(label + '-'): [event[k] for k in ('rc', 'stdout', 'stderr')]
               for name, event in build.events.items()
               if name.startswith(label + '-') and not name.endswith('-libs')}
    require(len(replies) == 13, 'missing readback')
    return dict(binaries={n: digest(build.release / n) for n in WORKSPACE.binaries}, replies=replies)


def interrupt(build):
    # Cargo waits for this job. Kill only the disposable wrapper itself, after
    # rustc has exited successfully but before Cargo can accept the link.
    wrapper = build.work / 'interrupt'
    wrapper.write_text('''#!/bin/sh
if [ "$2" = --crate-name ] && [ "$3" = field_layout ]; then
    "$@" || exit $?
    echo 'interrupt after field_layout rustc' >&2
    kill -KILL $$
fi
exec "$@"
''')
    wrapper.chmod(0o700)
    build.env['RUSTC_WRAPPER'] = str(wrapper)
    try:
        failed = build.cargo('interrupted', failure=b'SIGKILL')
    finally:
        del build.env['RUSTC_WRAPPER']
    require(failed.stderr.count(b'interrupt after field_layout rustc') == 1, 'missed interruption')
    jobs = compiler_jobs(failed.stderr.decode(), WORKSPACE, wrapper=wrapper)
    require([name for name, _ in jobs] == [REVERSE, CLI], 'interrupted compiler jobs')
    events = release_events(build.root, build.release, failed.stdout, WORKSPACE, interrupted=True)
    rebuilt = [name for name, event in events.items() if not event['fresh']]
    require(rebuilt == [REVERSE], 'missing leaf progress')
    build.extern_digests.update(collect_artifact_digests(events, WORKSPACE))
    return sorted(events)


def replay(stage, denied, probe, logs):
    require(tree_hash(stage) == TOOLS_HASH, 'staged tool drift')
    require(denied in probe.parents and probe.is_file() and probe.read_bytes(), 'bad denial control')
    declare_canonical_root(ROOT)
    inputs = snapshot(ROOT)
    logs.mkdir()
    impact = {}
    with tempfile.TemporaryDirectory(dir=stage.parent) as td:
        live = Build(Path(td), stage, denied, logs / 'live', selected=WORKSPACE)
        require(snapshot(live.root) == inputs, 'copy drift')
        live.isolation_controls(probe)
        clean = {'base': live.cold_graph()}
        observations = {'base': observe(live, 'base', 'base')}

        def compare(label, affected, variant):
            impact[label] = warm_build(live, label, affected)
            require(observe(live, label, variant) == observations[variant], label + ' readback drift')

        def reference(variant):
            edited = snapshot(live.root)
            with tempfile.TemporaryDirectory(dir=stage.parent) as fresh:
                cold = Build(Path(fresh), stage, denied, logs / variant, source=live.root, selected=WORKSPACE)
                require(snapshot(cold.root) == edited, 'edited copy drift')
                clean[variant] = cold.cold_graph()
                clean[variant]['inputs'] = edited
                observations[variant] = observe(cold, 'clean', variant)
            base = observations['base']['binaries']
            changed = observations[variant]['binaries']
            require(changed[BIN] == base[BIN] and changed[CLI] != base[CLI], 'wrong binary changed')

        compare('noop', [], 'base')
        leaf = live.root / WORKSPACE.source(REVERSE)
        planner = 'Some((0..names.len()).rev().collect())'
        limited = '(names.len() < 3).then(|| (0..names.len()).rev().collect())'
        original = replace_once(leaf, planner, limited)
        reference('leaf')
        compare('leaf', [REVERSE, CLI], 'leaf')
        leaf.write_text(original)
        compare('restore-leaf', [REVERSE, CLI], 'base')

        replace_once(leaf, planner, limited)
        partial = interrupt(live)
        require(snapshot(live.root) == clean['leaf']['inputs'], 'interrupted source drift')
        compare('retry', [CLI], 'leaf')
        compare('settled', [], 'leaf')
        leaf.write_text(original)
        compare('undo', [REVERSE, CLI], 'base')

        api = live.root / WORKSPACE.source(API)
        original = replace_once(api, 'MAX_FIELDS: usize = 16;', 'MAX_FIELDS: usize = 2;')
        reference('api')
        compare('api', LAYOUT.dirs, 'api')
        api.write_text(original)
        compare('restore-api', LAYOUT.dirs, 'base')
        require(snapshot(live.root) == inputs, 'scratch drift')
    with tempfile.TemporaryDirectory(dir=stage.parent) as td:
        selected = Build(Path(td), stage, denied, logs / 'selection', selected=LAYOUT)
        with (selected.root / WORKSPACE.source(LIB)).open('a') as source:
            source.write('\n#[cfg(test)] compile_error!("fixture tests selected");\n')
        layout_tests(selected)
        selected.run('fixture-test', ['cargo', 'test', '-p', LIB, '--no-run', '--frozen', '--offline'],
                     failure=b'error: fixture tests selected')
    require(snapshot(ROOT) == inputs and tree_hash(stage) == TOOLS_HASH, 'source or tool drift')
    result = dict(inputs=inputs, stage=TOOLS_HASH, clean=clean, impact=impact,
                  completed_before_retry=partial, observations=observations)
    (logs / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
    print('PASS whole workspace graph, selective rebuilds, interrupted job, retry and cold comparisons')


if __name__ == '__main__':
    os.umask(0o077)
    replay(*(Path(arg).resolve() for arg in sys.argv[1:]))
