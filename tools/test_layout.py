"""Independent CLI readback, real registration edits and cold dependency checks."""
import csv
from collections import deque
from itertools import permutations
import json
import os
from pathlib import Path
import sys
import tempfile

from graph import (ALPHA, ALTERNATE, CLI, ID_FIRST, INPUTS, LAYOUT, REVERSE, declare_canonical_root,
                   layout_profile, require, workspace_profile)
from provision import digest, tree_hash
from rebuild import Build, ROOT, TOOLS_HASH, fixture_snapshot, warm_build

EXAMPLE = [('zone', 'NW'), ('id', '004'), ('aisle', 'B7')]
REVISIONS = {'alpha': 'byname1', 'idfirst': 'leadid1', 'reverse': 'reverse_v1', 'alternate': 'rotate_left_v1'}
BINDINGS = {ALPHA: 'layout_provider_alpha::ALPHA', ID_FIRST: 'layout_provider_idfirst::ID_FIRST',
            REVERSE: 'layout_provider_reverse::REVERSE', ALTERNATE: 'layout_provider_alternate::ALTERNATE'}


def readback(op, body):
    header, data = body
    if op == 'row':
        names, values = csv.reader(body, strict=True)
        return list(zip(names, values, strict=True))
    result = []
    offset = 0
    for span in header.split(','):
        name, start, length = span.split(':')
        value = data[offset:offset + int(length)]
        require(start == str(offset) and length == str(len(value)), 'invalid byte directory')
        result.append((name, value))
        offset += len(value)
    require(offset == len(data), 'unused bytes')
    return result


def expected_fields(provider, fields):
    if provider == 'alpha':
        return sorted(fields)
    if provider == 'idfirst':
        return sorted(fields, key=lambda pair: pair[0] != 'id')
    if provider == 'reverse':
        return list(reversed(fields))
    require(provider == 'alternate', 'unknown reference ordering')
    queue = deque(fields)
    queue.rotate(-1)
    return list(queue)


def check_record(build, binary, label, op, key, fields, *, bound_to=None):
    record = ','.join(f'{name}={value}' for name, value in fields)
    frame = f'v1 {op} {key} {record}'
    proc = build.run(label, [binary, frame], runtime=True, only_executable=binary)
    stamp, header, data, end = proc.stdout.decode('ascii').split('\n')
    provider = bound_to or key
    implementation = REVISIONS[provider]
    require(not proc.stderr and not end and stamp == f'v1 {op} {key} {implementation}', label)
    require(readback(op, [header, data]) == expected_fields(provider, fields), label + ' readback')
    if op == 'row':
        require('"' not in header + data, 'unexpected CSV quoting')
    return proc.stdout


def refuse(build, binary, label, args, reason):
    error = (reason + '\n').encode()
    proc = build.run(label, [binary, *args], runtime=True, failure=error, only_executable=binary)
    require((proc.returncode, proc.stdout, proc.stderr) == (2, b'', error), label)


def refusals(build, binary):
    cases = {
        'Arity': [[], ['v1 row alpha x=1', 'extra']],
        'Limit': [['x' * 1025], ['x' * 2048]],
        'Syntax': [[''], ['x' * 1024], ['v1  alpha x=1'], ['v1 row alpha é=2']],
        'Version': [['v0 row alpha x=1'], ['v2 pack alpha x=1']],
        'Operation': [['v1 zip alpha a=x'], ['v1 ROW alpha a=x']],
    }
    for reason, examples in cases.items():
        for i, args in enumerate(examples):
            refuse(build, binary, f'{reason}-{i}', args, reason)
    too_many = ','.join(f'x{i}=v' for i in range(17))
    invalid = {
        'Limit': ['alpha ' + too_many],
        'Syntax': ['alpha a', 'alpha a=1,', 'alpha x=2 y=1', 'alpha  x=1', 'alpha '],
        'Name': ['ALPHA x=2', 'alpha =1', 'alpha $serde_json::private::Number=1',
                 'alpha a-b=7', 'alpha ' + 'a' * 17 + '=v', 'a' * 17 + ' x=2'],
        'Value': ['alpha a=', 'alpha x=x=y', 'alpha x=3\n', 'alpha a=' + 'v' * 33, 'alpha a=()'],
        'DuplicateField': ['alpha a=x,a=x', 'idfirst id=x,z=y,id=z'],
        'Unknown': ['missing x=y', 'alpha1 a=2'],
        'Inapplicable': ['idfirst x=2', 'idfirst id_1=3,identifier=2'],
    }
    for op in ['row', 'pack']:
        for reason, tails in invalid.items():
            for i, tail in enumerate(tails):
                refuse(build, binary, f'{op}-{reason}-{i}', [f'v1 {op} {tail}'], reason)


def positive(build, binary, label):
    maximum = [('field_' + str(i).zfill(10), str(i).zfill(32)) for i in range(16)]
    examples = [*permutations(EXAMPLE), [('id', '0')],
                [('rare_7', 'A.-_9'), ('other', 'A.-_9'), ('id', '10')], maximum]
    for op in ['row', 'pack']:
        for i, fields in enumerate(examples):
            for key in REVISIONS:
                if key == 'idfirst' and 'id' not in dict(fields):
                    continue
                check_record(build, binary, f'{label}-{op}-{key}-{i}', op, key, fields)
        for width in range(1, 17):
            fields = [(f'f{i:02}', 'v' + str(i) * (1 + i % 4)) for i in range(width)]
            tag = f'{label}-{op}-width-{width}'
            check_record(build, binary, tag + '-reverse', op, 'reverse', fields)
            output = check_record(build, binary, tag + '-alternate', op, 'alternate', fields)
            if width >= 3:
                once = readback(op, output.decode('ascii').splitlines()[1:])
                require(once != fields[-1:] + fields[:-1], 'inverse ordering')
                twice = check_record(build, binary, tag + '-twice', op, 'alternate', once)
                require(readback(op, twice.decode('ascii').splitlines()[1:]) != fields, 'self-inverse ordering')
    refuse(build, binary, label + '-unknown', ['v1 pack absent a=1'], 'Unknown')


def checked_build(build):
    result = build.cold_graph()
    build.check_libraries('release', build.release / CLI)
    return result


def replace_once(file, old, new):
    original = file.read_text()
    require(original.count(old) == 1, 'edit anchor drift')
    file.write_text(original.replace(old, new))
    return original


def layout_tests(build):
    for mode in ['debug', 'release']:
        args = ['cargo', 'test', *build.selection(), '--frozen', '--offline']
        if mode == 'release':
            args.append('--release')
        test = build.run('tests-' + mode, args)
        for case in ['selection_and_substitution', 'invalid_orders_never_reach_consumers',
                     'last_field_first', 'first_field_moves_to_end']:
            require(f'test {case} ... ok' in test.stdout.decode(), 'missing Rust control')


def surviving_bindings(build, label, missing):
    for op in ['row', 'pack']:
        for key in REVISIONS:
            if key != missing:
                check_record(build, build.release / CLI, f'{label}-{key}-{op}', op, key, EXAMPLE)


def registration_edits(build, provider, planner, substitute, impact):
    binary = build.release / CLI
    key = Path(LAYOUT.dirs[provider]).name
    target = Path(LAYOUT.dirs[substitute]).name
    source = build.root / LAYOUT.source(provider)
    cli = build.root / LAYOUT.source(CLI)
    entry = f'    {BINDINGS[provider]},\n'
    replacement = f'    Binding {{ key: "{key}", ..{BINDINGS[substitute]} }},\n'

    def rebuild(action, *, local=False):
        label = f'{key}-{action}'
        impact[label] = warm_build(build, label, [provider, CLI] if local else [CLI])

    # Same key, different compiled binding, then restore the cold composition.
    composition = replace_once(cli, entry, replacement)
    rebuild('substitute')
    for op in ['row', 'pack']:
        result = check_record(build, binary, f'{key}-substitute-{op}', op, key, EXAMPLE, bound_to=target)
        cold = (build.logs / f'release-{op}-{target}-0.stdout').read_bytes()
        require(result == cold.replace(f' {target} '.encode(), f' {key} '.encode(), 1), 'stale substitution')
    cli.write_text(composition)
    rebuild('restore')
    for op in ['row', 'pack']:
        restored = check_record(build, binary, f'{key}-restored-{op}', op, key, EXAMPLE)
        require(restored == (build.logs / f'release-{op}-{key}-0.stdout').read_bytes(), 'stale restoration')

    replace_once(cli, entry, '')
    rebuild('absent')
    surviving_bindings(build, key + '-absent', key)
    for op in ['row', 'pack']:
        refuse(build, binary, f'{key}-absent-{op}', [f'v1 {op} {key} id=1'], 'Unknown')
    cli.write_text(composition)
    rebuild('present')
    original = replace_once(source, f'Some({planner})', 'None')
    rebuild('disable', local=True)
    surviving_bindings(build, key + '-disabled', key)
    for op in ['row', 'pack']:
        refuse(build, binary, f'{key}-disabled-{op}', [f'v1 {op} {key} id=1'], 'Disabled')
    source.write_text(original)
    replace_once(source, f'Some({planner})', 'Some(|_| panic!("provider reached"))')
    rebuild('trap', local=True)
    surviving_bindings(build, key + '-dormant', key)
    for op in ['row', 'pack']:
        build.run(f'{key}-trigger-{op}', [binary, f'v1 {op} {key} id=1'], runtime=True,
                  only_executable=binary, failure=b'provider reached')
    # Keep the trap compiled while rebinding its key at the sole composition site.
    replace_once(cli, entry, replacement)
    rebuild('rebind-trap')
    for op in ['row', 'pack']:
        check_record(build, binary, f'{key}-rebound-{op}', op, key, EXAMPLE, bound_to=target)
    cli.write_text(composition)
    source.write_text(original)
    rebuild('restore-source', local=True)
    for op in ['row', 'pack']:
        restored = check_record(build, binary, f'{key}-final-{op}', op, key, EXAMPLE)
        require(restored == (build.logs / f'release-{op}-{key}-0.stdout').read_bytes(), 'stale build')


def removal(build, provider):
    # The copy lacks the provider's entire directory and starts with an empty target.
    root = build.root
    directory = LAYOUT.dirs[provider]
    key = Path(directory).name
    require(not (root / directory).exists(), 'provider still present')
    replace_once(root / 'Cargo.toml', f'"{directory}", ', '')
    replace_once(root / 'layout/cli/Cargo.toml', f'{provider} = {{ path = "../{key}" }}\n', '')
    replace_once(root / LAYOUT.source(CLI), f'    {BINDINGS[provider]},\n', '')
    build.run('lock', ['cargo', 'generate-lockfile', '--offline'])
    lock = (root / 'Cargo.lock').read_text()
    require(provider not in lock, 'stale lock')
    (build.logs / 'Cargo.lock').write_text(lock)
    inputs = {n: digest(root / n) for n in sorted(build.workspace.inputs)}
    result = checked_build(build)
    result['inputs'] = inputs
    binary = build.release / CLI
    surviving_bindings(build, 'surviving', key)
    for op in ['row', 'pack']:
        refuse(build, binary, 'removed-' + op, [f'v1 {op} {key} id=1'], 'Unknown')
    return result


def replay(stage, denied, probe, logs):
    require(tree_hash(stage) == TOOLS_HASH, 'staged tool drift')
    require(denied in probe.parents and probe.is_file() and probe.read_bytes(), 'bad denial control')
    declare_canonical_root(ROOT)
    logs.mkdir()
    snapshot = fixture_snapshot(ROOT)
    cold = []
    reduced = {}
    impact = {}
    for label, omitted in [('0', None), ('1', None), ('removed', ID_FIRST),
                           ('removed-reverse', REVERSE), ('removed-alternate', ALTERNATE)]:
        with tempfile.TemporaryDirectory(dir=stage.parent) as td:
            profile = layout_profile(remove=omitted)
            build = Build(Path(td), stage, denied, logs / label, workspace=workspace_profile(profile), selected=profile)
            require(all(digest(build.root / name) == snapshot[name] for name in build.workspace.inputs), 'copy drift')
            build.isolation_controls(probe)
            build.run('checkout-denied', ['cat', ROOT / 'Cargo.toml'], failure=b'Operation not permitted')
            if omitted:
                reduced[omitted] = removal(build, omitted)
                continue
            result = checked_build(build)
            binary = build.release / CLI
            build.run('exec-denied', ['/usr/bin/true'], runtime=True, only_executable=binary,
                      failure=b'Operation not permitted')
            positive(build, binary, 'release')
            stripped = build.work / 'stripped'
            build.run('strip', ['strip', '-o', stripped, binary])
            build.check_libraries('stripped', stripped)
            positive(build, stripped, 'stripped')
            result['stripped'] = digest(stripped)
            cold.append(result)
            if label == '0':
                refusals(build, binary)
                impact['noop'] = warm_build(build, 'noop', [])
                registration_edits(build, ID_FIRST, 'id_first', ALPHA, impact)
                registration_edits(build, REVERSE, 'reverse', ALTERNATE, impact)
                registration_edits(build, ALTERNATE, 'rotate_left', REVERSE, impact)
                require(all(digest(build.root / n) == h for n, h in snapshot.items()), 'scratch restoration drift')
                layout_tests(build)
    require(cold[0] == cold[1], 'cold artifact drift')
    require(tree_hash(stage) == TOOLS_HASH, 'tool drift')
    require(fixture_snapshot(ROOT) == snapshot, 'source drift')
    summary = dict(inputs=snapshot, stage=TOOLS_HASH, cold=cold, removed=reduced, impact=impact)
    (logs / 'result.json').write_text(json.dumps(summary, indent=2) + '\n')
    print('PASS layout builds, sandbox, readbacks, refusals, tests, edits and removal')


if __name__ == '__main__':
    os.umask(0o077)
    replay(*(Path(arg).resolve() for arg in sys.argv[1:]))
