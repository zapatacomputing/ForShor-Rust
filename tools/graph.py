"""Closed fixture and layout profiles. New manifest forms need explicit review."""
from dataclasses import dataclass
from graphlib import TopologicalSorter, CycleError
import json
from pathlib import Path
import re
import shlex
import tomllib

from provision import digest

@dataclass(frozen=True)
class Profile:
    binaries: tuple[str, ...]
    dirs: dict
    roles: dict
    edges: dict

    def source(self, name):
        file = 'main.rs' if name in self.binaries else 'lib.rs'
        return f'{self.dirs[name]}/src/{file}'

    @property
    def inputs(self):
        return {'Cargo.toml', 'Cargo.lock', *(d + '/Cargo.toml' for d in self.dirs.values()),
                *(self.source(n) for n in self.dirs)}


LIB = 'fixture-window'
BIN = 'fixture-probe'
ROLES = {LIB: 'component', BIN: 'generic'}
EDGES = {LIB: [], BIN: [LIB]}
FIXTURE = Profile((BIN,), {LIB: 'component', BIN: 'consumer'}, ROLES, EDGES)
SOURCE = {name: FIXTURE.source(name) for name in EDGES}

API = 'layout-api'
CLI = 'field-layout'
ALPHA = 'layout-provider-alpha'
ID_FIRST = 'layout-provider-idfirst'
REVERSE = 'layout-provider-reverse'
ALTERNATE = 'layout-provider-alternate'


def layout_profile(*, remove=None):
    dirs = {API: 'api', 'layout-row': 'row', 'layout-pack': 'pack', ALPHA: 'alpha'}
    roles = {API: 'component', 'layout-row': 'generic', 'layout-pack': 'generic', ALPHA: 'provider'}
    optional = {ID_FIRST: 'idfirst', REVERSE: 'reverse', ALTERNATE: 'alternate'}
    if remove is not None:
        del optional[remove]
    dirs.update(optional)
    roles.update(dict.fromkeys(optional, 'provider'))
    edges = {name: [API] for name in dirs if name != API}
    edges[API] = []
    edges[CLI] = sorted(dirs)
    dirs[CLI] = 'cli'
    return Profile((CLI,), {n: 'layout/' + d for n, d in dirs.items()}, {**roles, CLI: 'component'}, edges)


LAYOUT = layout_profile()


def workspace_profile(layout=LAYOUT):
    return Profile((BIN, CLI), FIXTURE.dirs | layout.dirs, ROLES | layout.roles, EDGES | layout.edges)


WORKSPACE = workspace_profile()
INPUTS = WORKSPACE.inputs


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def check_graph(edges, roles):
    require(edges and edges.keys() == roles.keys(), 'graph coverage')
    for name, deps in edges.items():
        require(roles[name] in {'generic', 'component', 'provider'}, 'unknown role')
        require(set(deps) <= roles.keys(), 'unknown edge')
    try:
        order = list(TopologicalSorter(edges).static_order())
    except CycleError as error:
        raise ValueError('cycle') from error
    providers = set()
    for name in order:
        if providers.intersection(edges[name]):
            require(roles[name] != 'provider', 'sibling provider')
            require(roles[name] != 'generic', 'generic to provider')
            providers.add(name)
        if roles[name] == 'provider':
            providers.add(name)


def declare(root, profile=WORKSPACE):
    allowed = profile.inputs | {'README.md'}
    for path in root.rglob('*'):
        rel = path.relative_to(root)
        if rel.parts[0] in {'.git', 'tools'}:
            continue
        require(not path.is_symlink(), 'symlink')
        if path.is_file():
            require(str(rel) in allowed, 'unlisted build input')
    require(all((root / name).is_file() for name in profile.inputs), 'missing input')
    workspace = tomllib.loads((root / 'Cargo.toml').read_text())
    require(workspace == {'workspace': {'members': list(profile.dirs.values()), 'resolver': '3'},
                          'profile': {'release': {'overflow-checks': True, 'strip': 'none'}}},
            'workspace coverage')
    edges = {}
    for name, directory in profile.dirs.items():
        manifest = tomllib.loads((root / directory / 'Cargo.toml').read_text())
        require(manifest.pop('package') == {'name': name, 'version': '0.1.0', 'edition': '2024'},
                'package identity')
        deps = manifest.pop('dependencies', {})
        for dep, value in deps.items():
            require(dep in profile.dirs and Path(directory).parent == Path(profile.dirs[dep]).parent
                    and value == {'path': '../' + Path(profile.dirs[dep]).name}, 'foreign dependency')
        edges[name] = sorted(deps)
        lint = {'unexpected_cfgs': {'level': 'deny', 'check-cfg': ['cfg(verus_keep_ghost)']}}
        require(manifest == ({'lints': {'rust': lint}} if name == LIB else {}), 'hidden manifest')
        src = (root / profile.source(name)).read_text()
        require(src.startswith('#![forbid(unsafe_code)]'), 'unsafe policy')
        if name == CLI:
            src = src.replace('std::env::args_os()', '', 1)
        require(not re.search(r'\b(include\w*|link\w*|extern|path|env|option_env|global_asm|mod|macro_rules)\b|\.rlib|[/]Users[/]', src),
                'hidden source import')
    check_graph(edges, profile.roles)
    require(edges == profile.edges, 'declared edges')
    packages = []
    for name, deps in sorted(edges.items()):
        package = {'name': name, 'version': '0.1.0'}
        if deps:
            package['dependencies'] = deps
        packages.append(package)
    lock = tomllib.loads((root / 'Cargo.lock').read_text())
    require(lock == {'version': 4, 'package': packages}, 'lock coverage')
    return edges


def package_ids(root, profile):
    return {f'path+{(root / directory).as_uri()}#{name}@0.1.0': name
            for name, directory in profile.dirs.items()}


def check_target(root, profile, name, manifest, target):
    library = name not in profile.binaries
    kind = ['lib' if library else 'bin']
    require(manifest == str(root / profile.dirs[name] / 'Cargo.toml') and
            target['src_path'] == str(root / profile.source(name)), 'foreign target')
    require(target == dict(name=name.replace('-', '_') if library else name, kind=kind, crate_types=kind,
                           src_path=str(root / profile.source(name)), edition='2024',
                           doc=True, doctest=library, test=True), 'target identity')


def resolved(root, metadata, declared, profile=WORKSPACE):
    require(declared == profile.edges and metadata['workspace_root'] == str(root), 'resolution profile')
    packages = metadata['packages']
    ids = {p['id']: p['name'] for p in packages}
    require(len(packages) == len(ids) and ids == package_ids(root, profile)
            and sorted(ids) == sorted(metadata['workspace_members']) == sorted(metadata['workspace_default_members']),
            'resolution coverage')
    for pkg in packages:
        name = pkg['name']
        require(len(pkg['targets']) == 1, 'target coverage')
        check_target(root, profile, name, pkg['manifest_path'], pkg['targets'][0])
        require(pkg['source'] is None and pkg['version'] == '0.1.0' and pkg['edition'] == '2024'
                and pkg['features'] == {}, 'foreign target')
    edges = {}
    for node in metadata['resolve']['nodes']:
        name = ids[node['id']]
        require(name not in edges and not node['features'], 'resolution duplicate or feature')
        edges[name] = sorted(ids[d] for d in node['dependencies'])
        require(sorted(ids[d['pkg']] for d in node['deps']) == edges[name], 'resolution coverage')
        for dep in node['deps']:
            require(dep['name'] == ids[dep['pkg']].replace('-', '_') and
                    dep['dep_kinds'] == [{'kind': None, 'target': None}], 'resolution alias or kind')
    require(edges == declared, 'resolved edges')
    return ids, edges


def compile_trace(stderr, release, expected):
    libraries, edges = trace_profile(stderr, release, expected, FIXTURE)
    return libraries[LIB], edges


def compiler_jobs(stderr, profile, *, wrapper=None):
    """Identify actual Cargo -vv starts independently of freshness messages."""
    for line in stderr.splitlines():
        if not line.lstrip().startswith('Running '):
            continue
        matched = re.fullmatch(r'\s*Running `([^`]+)`', line)
        require(matched, 'compiler trace format')
        command = shlex.split(matched[1])
        start = command.index('rustc')
        env = command[:start]
        if wrapper is not None:
            require(env and env.pop() == str(wrapper), 'missing job wrapper')
        require(all(re.fullmatch(r'(CARGO(?:_[A-Z_]+)?|DYLD_FALLBACK_LIBRARY_PATH)=.*', field)
                    for field in env), 'compiler wrapper')
        args = command[start + 1:]
        name = args[1].replace('_', '-')
        require(name in profile.dirs and args[:4] == ['--crate-name', name.replace('-', '_'), '--edition=2024',
                                                      profile.source(name)], 'compiler target')
        kind = 'bin' if name in profile.binaries else 'lib'
        require(args.count('--crate-type') == 1 and args[args.index('--crate-type') + 1] == kind, 'compiler kind')
        yield name, args


def trace_profile(stderr, release, expected, profile):
    """Consume pinned Cargo -vv argv; unknown flags, extra steps and other layouts fail."""
    edges = {}
    libraries = {}
    for name, args in compiler_jobs(stderr, profile):
        require(name in expected and name not in edges, 'compiler coverage')
        is_lib = name not in profile.binaries
        out = Path(args[args.index('--out-dir') + 1])
        token = out.parent.name
        require(re.fullmatch('[a-f0-9]{16}', token) and out == release / 'build' / name / token / 'out',
                'foreign compiler output')
        meta = [a for a in args if re.fullmatch('metadata=[0-9a-f]{16}', a)]
        require(len(meta) == 1, 'metadata coverage')
        crate = name.replace('-', '_')
        flags = ['--crate-name', crate, '--edition=2024', profile.source(name),
                 '--error-format=json', '--json=diagnostic-rendered-ansi,artifacts,future-incompat,unused-externs-silent',
                 '--crate-type', 'lib' if is_lib else 'bin',
                 '--emit=dep-info,metadata,link' if is_lib else '--emit=dep-info,link',
                 '-C', 'opt-level=3', '-C', 'embed-bitcode=no']
        if name == LIB:
            flags += ['--deny=unexpected_cfgs', '--check-cfg', 'cfg(verus_keep_ghost)']
        flags += ['-C', 'overflow-checks=on', '--check-cfg', 'cfg(docsrs,test)',
                  '--check-cfg', 'cfg(feature, values())', '-C', meta[0]]
        if is_lib:
            flags += ['-C', 'extra-filename=-' + token]
            libraries[name] = out / f'lib{crate}-{token}.rlib'
        flags += ['--out-dir', str(out)]
        deps = profile.edges[name]
        require(set(deps) <= libraries.keys(), 'compiler coverage')
        # Pinned Cargo pipelines library metadata, then links the corresponding rlibs.
        if name == CLI:
            flags += ['-L', f'dependency={libraries[API].parent}']
        for dep in deps:
            artifact = libraries[dep].with_suffix('.rmeta') if is_lib else libraries[dep]
            flags += ['--extern', dep.replace('-', '_') + '=' + str(artifact)]
        flags += [f'--remap-path-prefix={release.parents[1] / "source"}=.', '--force-warn=unused_crate_dependencies']
        require(args == flags, 'unexpected compiler inputs')
        edges[name] = [args[i + 1].split('=', 1)[0].replace('_', '-')
                       for i, flag in enumerate(args) if flag == '--extern']
    require(edges == expected == profile.edges, 'compiler coverage')
    return libraries, edges


def release_events(root, release, stdout, profile, *, interrupted=False, warnings=False):
    """Check each selected job against the same closed contract as Cargo metadata."""
    ids = package_ids(root, profile)
    messages = [json.loads(line) for line in stdout.splitlines()]
    require(messages and messages.pop() == {'reason': 'build-finished', 'success': not interrupted},
            'unexpected build finish')
    artifacts = {}
    for event in messages:
        name = ids.get(event.get('package_id'))
        require(name is not None, 'foreign build event')
        check_target(root, profile, name, event['manifest_path'], event['target'])
        if warnings and event['reason'] == 'compiler-message':
            # Registration edits can deliberately leave an unused planner or dependency.
            require(event['message']['level'] == 'warning' and event['message']['code']['code'] in
                    {'dead_code', 'unused_crate_dependencies'}, 'unexpected warm diagnostic')
            continue
        require(event['reason'] == 'compiler-artifact' and name not in artifacts and
                type(event['fresh']) is bool, 'unexpected build event')
        require(event['features'] == [] and event['profile'] == dict(opt_level='3', debuginfo=0,
                debug_assertions=False, overflow_checks=True, test=False), 'artifact profile')
        if name in profile.binaries:
            executable = str(release / name)
            files = [executable]
        else:
            executable = None
            stem = 'lib' + name.replace('-', '_')
            require(len(event['filenames']) == 2, 'artifact identity')
            token = Path(event['filenames'][1]).parent.parent.name
            require(re.fullmatch('[0-9a-f]{16}', token), 'artifact token')
            metadata = release / 'build' / name / token / 'out' / f'{stem}-{token}.rmeta'
            files = [str(release / (stem + '.rlib')), str(metadata)]
        require(event['filenames'] == files and event['executable'] == executable, 'artifact identity')
        artifacts[name] = event
    expected = profile.dirs.keys() - {CLI} if interrupted else profile.dirs.keys()
    require(artifacts.keys() == expected, 'artifact coverage')
    return artifacts


def built(root, release, result, ids, expected, profile=FIXTURE):
    libraries, edges = trace_profile(result.stderr.decode(), release, expected, profile)
    events = release_events(root, release, result.stdout, profile)
    artifacts = {binary: release / binary for binary in profile.binaries}
    for name, library in libraries.items():
        artifacts[name] = release / ('lib' + name.replace('-', '_') + '.rlib')
        require(digest(library) == digest(artifacts[name]), 'component artifact mismatch')
    for name, event in events.items():
        require(ids.get(event['package_id']) == name and not event['fresh'], 'unexpected build event')
        artifact = artifacts[name]
        if name in libraries:
            require(event['filenames'][1] == str(libraries[name].with_suffix('.rmeta')), 'compiler artifact path')
        inputs = artifact.with_suffix('.d').read_text().strip().split(': ')
        sources = sorted(str(root / profile.source(n)) for n in [name, *edges[name]])
        require(inputs == [str(artifact), ' '.join(sources)],
                'dep-info mismatch')
    if profile is FIXTURE:
        require(list(events) == [LIB, BIN], 'artifact coverage')
    return {'edges': edges, 'hashes': {n: digest(p) for n, p in artifacts.items()},
            'extern_digests': collect_artifact_digests(events, profile)}


def fixture_manifest(profile=WORKSPACE):
    """Render exact 10-crate build-graph fixture Cargo.toml."""
    if profile == WORKSPACE:
        return (
            '[workspace]\n'
            'members = [\n'
            '    "component", "consumer",\n'
            '    "layout/api", "layout/row", "layout/pack", "layout/alpha",\n'
            '    "layout/idfirst", "layout/reverse", "layout/alternate", "layout/cli",\n'
            ']\n'
            'resolver = "3"\n\n'
            '[profile.release]\n'
            'overflow-checks = true\n'
            'strip = "none"\n'
        )
    members = ', '.join(f'"{d}"' for d in profile.dirs.values())
    return (
        f'[workspace]\nmembers = [{members}]\nresolver = "3"\n\n'
        '[profile.release]\noverflow-checks = true\nstrip = "none"\n'
    )


def fixture_lock(profile=WORKSPACE):
    """Render exact build-graph fixture Cargo.lock."""
    lines = [
        '# This file is automatically @generated by Cargo.',
        '# It is not intended for manual editing.',
        'version = 4',
    ]
    for name, deps in sorted(profile.edges.items()):
        lines.extend(['', '[[package]]', f'name = "{name}"', 'version = "0.1.0"'])
        if deps:
            lines.append('dependencies = [')
            for dep in sorted(deps):
                lines.append(f' "{dep}",')
            lines.append(']')
    return '\n'.join(lines) + '\n'


def collect_artifact_digests(events, profile):
    """Record SHA-256 digests of every emitted .rlib/.rmeta/bin artifact."""
    out = {}
    for name, event in events.items():
        if name in profile.binaries:
            out[name] = {'bin': digest(Path(event['filenames'][0]))}
        else:
            out[name] = {'rlib': digest(Path(event['filenames'][0])),
                         'rmeta': digest(Path(event['filenames'][1]))}
    return out


def verify_warm_externs(root, release, stderr, events, profile, expected_digests):
    """Enforce closed warm compiler flag contract, extern digests & .d dep-info."""
    current = collect_artifact_digests(events, profile)
    for name, event in events.items():
        if event['fresh']:
            require(name in expected_digests and current[name] == expected_digests[name],
                    'warm extern digest mismatch')
    rel_resolved = release.resolve()
    seen_jobs = set()
    for name, args in compiler_jobs(stderr, profile):
        require(name not in seen_jobs, 'duplicate warm compiler job')
        seen_jobs.add(name)
        is_lib = name not in profile.binaries
        require('--out-dir' in args and args.index('--out-dir') + 1 < len(args),
                'unexpected warm compiler inputs')
        out = Path(args[args.index('--out-dir') + 1])
        token = out.parent.name
        require(re.fullmatch('[a-f0-9]{16}', token) and out == release / 'build' / name / token / 'out',
                'foreign warm compiler output')
        meta = [a for a in args if re.fullmatch('metadata=[0-9a-f]{16}', a)]
        require(len(meta) == 1, 'warm metadata coverage')
        crate = name.replace('-', '_')
        flags = ['--crate-name', crate, '--edition=2024', profile.source(name),
                 '--error-format=json', '--json=diagnostic-rendered-ansi,artifacts,future-incompat,unused-externs-silent',
                 '--crate-type', 'lib' if is_lib else 'bin',
                 '--emit=dep-info,metadata,link' if is_lib else '--emit=dep-info,link',
                 '-C', 'opt-level=3', '-C', 'embed-bitcode=no']
        if name == LIB:
            flags += ['--deny=unexpected_cfgs', '--check-cfg', 'cfg(verus_keep_ghost)']
        flags += ['-C', 'overflow-checks=on', '--check-cfg', 'cfg(docsrs,test)',
                  '--check-cfg', 'cfg(feature, values())', '-C', meta[0]]
        if is_lib:
            flags += ['-C', 'extra-filename=-' + token]
        flags += ['--out-dir', str(out)]
        deps = profile.edges[name]
        if name == CLI:
            flags += ['-L', f'dependency={Path(events[API]["filenames"][1]).parent}']
        expected_externs = {}
        for dep in deps:
            dep_rmeta = Path(events[dep]['filenames'][1])
            art_path = dep_rmeta if is_lib else dep_rmeta.with_suffix('.rlib')
            flags += ['--extern', dep.replace('-', '_') + '=' + str(art_path)]
            expected_externs[dep] = art_path
        flags += [f'--remap-path-prefix={root}=.', '--force-warn=unused_crate_dependencies']
        require(args == flags, 'unexpected warm compiler inputs')
        for dep, ext_path in expected_externs.items():
            ext_res = ext_path.resolve()
            require(rel_resolved in ext_res.parents and ext_res.is_file(), 'foreign warm extern')
            kind = 'rmeta' if is_lib else 'rlib'
            require(dep in current and digest(ext_res) == current[dep][kind],
                    'warm extern digest mismatch')
            if events[dep]['fresh']:
                require(digest(ext_res) == expected_digests[dep][kind],
                        'warm extern digest mismatch')
        out_art = (release / name) if not is_lib else (release / ('lib' + crate + '.rlib'))
        dep_file = out_art.with_suffix('.d')
        require(dep_file.is_file(), 'warm dep-info missing')
        dep_parts = dep_file.read_text().strip().split(': ')
        require(len(dep_parts) == 2 and dep_parts[0] == str(out_art), 'warm dep-info mismatch')
        dep_srcs = [s for s in dep_parts[1].split(' ') if s]
        allowed_srcs = {str(root / profile.source(n)) for n in [name, *deps]}
        require(str(root / profile.source(name)) in dep_srcs and set(dep_srcs) <= allowed_srcs,
                'warm dep-info mismatch')
    return current


def declare_canonical_root(root):
    import product_graph
    return product_graph.declare_canonical_root(root, WORKSPACE, fixture_lock(WORKSPACE))


def verify_product_build(ws_root, manifest, *, expected_extern_digests=None, check_disk=True):
    import product_graph
    return product_graph.verify_product_build(
        ws_root, manifest, WORKSPACE, fixture_lock(WORKSPACE),
        expected_extern_digests=expected_extern_digests, check_disk=check_disk,
    )
