#!/usr/bin/env python3
"""Fresh kernel checking, complete spec/proof coverage, layer and axiom audits."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

# Windows release builds run Python isolated (-I), which leaves this script's folder off sys.path.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import spec_dependencies  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
LAYERS = {name: ROOT / 'SRC/LEAN' / name for name in ['CODE', 'SPEC', 'PROOF']}
TOOLCHAIN = (ROOT / 'lean-toolchain').read_text(encoding='utf-8').strip()
TOOLCHAIN_DIR = Path(os.environ.get('LEANWRITE_TOOLCHAIN', Path.home() / '.elan/toolchains' / TOOLCHAIN.replace('/', '--').replace(':', '---')))
LEAN = TOOLCHAIN_DIR / ('bin/lean.exe' if os.name == 'nt' else 'bin/lean')
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


# The VeriApps Challenge (SPEC/Challenge.lean, SPEC/Challenge/): restatements of the primary specs,
# checked by VeriLib's Lean Comparator, not part of the SPEC library.
CHALLENGE = (LAYERS['SPEC'] / 'Challenge.lean', LAYERS['SPEC'] / 'Challenge')


def is_challenge(path):
    return path == CHALLENGE[0] or CHALLENGE[1] in path.parents


def inventory():
    modules = {}
    for layer, directory in LAYERS.items():
        for path in sorted(directory.rglob('*.lean')):
            if is_challenge(path):
                continue
            name = '.'.join(path.relative_to(directory).with_suffix('').parts)
            if name in modules:
                raise RuntimeError('Duplicate module: ' + name)
            modules[name] = (layer, path)
    # Root configuration is TOML; all actively maintained Lean sources must be in these layers.
    for path in ROOT.iterdir():
        if path.suffix == '.lean':
            raise RuntimeError('Lean source outside SRC/LEAN: ' + str(path))
    for path in (ROOT / 'SRC').rglob('*.lean'):
        if path not in {p for _, p in modules.values()} and not is_challenge(path):
            raise RuntimeError('Lean source outside CODE/SPEC/PROOF: ' + str(path))
    edges = {}
    ranks = {'CODE': 0, 'SPEC': 1, 'PROOF': 2}
    for name, (layer, path) in modules.items():
        imports = [i for line in re.findall(r'^import\s+([^\n]+)', path.read_text(encoding='utf-8'), re.M) for i in line.split()]
        edges[name] = [i for i in imports if i in modules]
        for dependency in edges[name]:
            if ranks[modules[dependency][0]] > ranks[layer]:
                raise RuntimeError(f'Reversed dependency: {name} imports {dependency}')
    order = []
    visiting = set()
    def visit(name):
        if name in order:
            return
        if name in visiting:
            raise RuntimeError('Import cycle: ' + name)
        visiting.add(name)
        for dependency in edges[name]:
            visit(dependency)
        visiting.remove(name)
        order.append(name)
    visit('LeanWriteProof')
    catalogue = json.loads((LAYERS['SPEC'] / 'catalog.json').read_text(encoding='utf-8'))
    names = [item['name'] for item in catalogue]
    specs = [n for layer, p in modules.values() if layer == 'SPEC'
             for n in re.findall(r'^def\s+(\w+)\s*:\s*Prop\s*:=', p.read_text(encoding='utf-8'), re.M)]
    proofs = [n for layer, p in modules.values() if layer == 'PROOF'
              for n in re.findall(r'^theorem\s+(\w+)\s*:\s*Spec\.\1\s*:=', p.read_text(encoding='utf-8'), re.M)]
    public = [n for layer, p in modules.values() if layer == 'PROOF'
              for n in re.findall(r'^theorem\s+(\w+)', p.read_text(encoding='utf-8'), re.M)]
    if not names or any(len(x) != len(set(x)) for x in [names, specs, proofs, public]):
        raise RuntimeError('Empty or duplicate spec/proof inventory')
    if not set(names) == set(specs) == set(proofs) == set(public):
        raise RuntimeError('Every specification must have exactly one directly typed public proof')
    for item in catalogue:
        if not item['description'] or item['spec'] != 'LeanWrite.Spec.' + item['name'] or item['proof'] != 'LeanWrite.Proofs.' + item['name']:
            raise RuntimeError('Invalid specification catalogue entry')
        kind = item.get('kind')
        folders = {'PRIMARY': 'SPECS_FOR_HUMAN', 'SECONDARY': 'SECONDARY_SPECS'}
        if kind not in folders:
            raise RuntimeError('Missing specification audience: ' + item['name'])
        directory = LAYERS['SPEC'] / 'LeanWriteSpec' / folders[kind]
        if kind == 'PRIMARY':
            category = item.get('category')
            if category not in {'Security', 'Privacy', 'Stability', 'Correctness'}:
                raise RuntimeError('Missing or invalid specification category: ' + item['name'])
            directory = directory / category
        source = directory / (item['group'] + '.lean')
        if item.get('source') != source.relative_to(ROOT).as_posix():
            raise RuntimeError('Specification in wrong audience directory: ' + item['name'])
        comment = '/--' + kind + ' SPEC\n' + item['description'] + '\n-/\ndef ' + item['name'] + ' : Prop :='
        if comment not in source.read_text(encoding='utf-8'):
            raise RuntimeError('Missing or inconsistent marked English description: ' + item['name'])
    for name, dependencies in edges.items():
        if '.SPECS_FOR_HUMAN.' in name and any('.SECONDARY_SPECS.' in dep for dep in dependencies):
            raise RuntimeError('User-facing statements import helper specifications: ' + name)
    return modules, edges, order, catalogue


def main():
    os.chdir(ROOT)
    evidence = ROOT / 'verification.json'
    evidence.unlink(missing_ok=True)
    modules, edges, order, catalogue = inventory()
    inputs = [p.relative_to(ROOT).as_posix() for _, p in modules.values()] + [
        'SRC/LEAN/SPEC/catalog.json', 'lakefile.toml', 'lean-toolchain', 'SRC/TOOLS/check_proofs.py',
        'SRC/TOOLS/spec_dependencies.py', 'SRC/LEAN/SPEC/dependencies.json',
        'SRC/LEAN/SPEC/dependencies.dot', 'SRC/LEAN/SPEC/dependencies.svg',
        'SRC/LEAN/SPEC/DEPENDENCIES.md']
    def hashes():
        return {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in inputs}
    before = hashes()
    logs = ROOT / 'tmp/proofs'
    logs.mkdir(parents=True, exist_ok=True)
    build = Path(tempfile.mkdtemp(prefix='fresh-', dir=logs))
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_SYSROOT=str(TOOLCHAIN_DIR))
    transcript = []
    def run(args):
        result = subprocess.run([str(LEAN), *args], cwd=ROOT, env=env, text=True, encoding='utf-8', errors='replace', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        transcript.append('$ lean ' + ' '.join(args) + '\n' + result.stdout)
        (logs / 'audit.log').write_text('\n'.join(transcript), encoding='utf-8')
        if result.returncode:
            raise RuntimeError(result.stdout or f'Lean exited {result.returncode}')
        return result.stdout
    try:
        version = run(['--version']).strip()
        # Proof checking is platform-independent: drop the host triple so macOS, Linux and
        # Windows runs of the same toolchain write an identical record.
        version = re.sub(r'^(Lean \(version [^,]+), [^,]+, (commit )', r'\1, \2', version)
        for name in order:
            layer, source = modules[name]
            output = build.joinpath(*name.split('.')).with_suffix('.olean')
            output.parent.mkdir(parents=True, exist_ok=True)
            print('Checking ' + source.relative_to(ROOT).as_posix(), flush=True)
            run(['-DwarningAsError=true', '-R', str(LAYERS[layer]), '-o', str(output), str(source)])
        audit = build / 'Audit.lean'
        audit.write_text('import LeanWriteProof\n' + '\n'.join(
            f"example : {item['spec']} := {item['proof']}\n#print axioms {item['proof']}" for item in catalogue) + '\n', encoding='utf-8')
        result = run(['-DwarningAsError=true', str(audit)])
        found = {}
        pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        for match in re.finditer(pattern, result):
            name, axiom_text = match.groups()
            axioms = sorted(a.strip() for a in (axiom_text or '').split(',') if a.strip())
            if name in found or set(axioms) - ALLOWED_AXIOMS:
                raise RuntimeError(f'Duplicate theorem or unapproved axiom: {name}: {axioms}')
            found[name] = axioms
        if set(found) != {item['proof'] for item in catalogue}:
            raise RuntimeError('Axiom output does not cover every specification proof')
        extraction = build / 'Dependencies.lean'
        extraction.write_text(spec_dependencies.extractor_source(catalogue), encoding='utf-8')
        graph = spec_dependencies.dependency_graph(catalogue,
            spec_dependencies.parse_extraction(run(['-DwarningAsError=true', str(extraction)])))
        spec_dependencies.validate_classification(catalogue, graph)
        spec_dependencies.check_artifacts(graph)
        if before != hashes():
            raise RuntimeError('Sources changed during verification; rerun the checker')
        record = {
            # No check time: release builds regenerate this record and ship it in the release
            # output, which must be byte for byte the same on both reproducibility runs (the
            # transcript in tmp/proofs/audit.log has the details).
            'status': 'passed',
            'lean_version': version, 'toolchain': TOOLCHAIN,
            'fresh_production_dependencies': True, 'warnings_as_errors': True,
            'public_theorem_count': len(found), 'specification_count': len(catalogue),
            'specifications_without_proofs': [], 'layer_dependencies_checked': True,
            'specification_audiences_checked': True,
            'specification_categories_checked': True,
            'specification_dependency_graph_checked': True,
            'specification_dependency_edge_count': graph['edge_count'],
            'primary_category_counts': {
                category: sum(item.get('category') == category for item in catalogue if item['kind'] == 'PRIMARY')
                for category in ['Security', 'Privacy', 'Stability', 'Correctness']
            },
            'primary_specification_count': sum(item['kind'] == 'PRIMARY' for item in catalogue),
            'secondary_specification_count': sum(item['kind'] == 'SECONDARY' for item in catalogue),
            'local_imports': edges, 'allowed_axioms': sorted(ALLOWED_AXIOMS),
            'source_sha256': before, 'theorems': found,
            'specifications': catalogue,
            'scope': 'Lean source semantics; stated hypotheses apply. No C, AppKit, OS, filesystem or whole-app safety proof.',
        }
        evidence.write_bytes((json.dumps(record, indent=2) + '\n').encode())
        print(f'PASS: {len(catalogue)} specifications; {len(found)} public proofs; fresh dependencies; standard axioms only.')
        print('PASS: CODE imports no SPEC/PROOF; SPEC imports no PROOF; every specification has a proof.')
        print(f"PASS: {record['primary_specification_count']} primary and {record['secondary_specification_count']} secondary specifications; directory placement and English markers checked.")
        print('Evidence: verification.json; transcript: tmp/proofs/audit.log')
        print(f"PASS: proof dependency graph, {graph['edge_count']} edges; root/dependency classifications and graph artifacts checked.")
    finally:
        shutil.rmtree(build)


if __name__ == '__main__':
    main()
