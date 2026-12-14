#!/usr/bin/env python3
"""Extract spec dependencies from elaborated Lean proofs and render their graph.

Edges point from a specification to another specification whose public proof
is referenced, possibly through private/generated proof helpers. Stop at public
proofs so the graph retains intermediate spec nodes instead of transitive edges.
"""
import argparse
from collections import Counter
import html
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
GRAPH_DIR = ROOT / 'SRC/LEAN/SPECS'


CATEGORIES = ['Privacy & Security', 'Stability', 'Correctness']
# The folder of each category under SPECS_FOR_HUMAN: Lean module names, so no spaces or '&'.
CATEGORY_FOLDERS = {'PrivacyAndSecurity': 'Privacy & Security', 'Stability': 'Stability', 'Correctness': 'Correctness'}
FOLDERS = {'PRIMARY': 'SPECS_FOR_HUMAN', 'SECONDARY': 'SECONDARY_SPECS'}
MARKED = re.compile(r'^/--(\w+) SPEC\n(.*?)\n-/\ndef (\w+) : Prop :=', re.M | re.S)


def load_catalogue():
    """Build the specification inventory from the Lean files themselves.

    Folder gives the audience (and, for primary specs, the category), the file
    name gives the group, the marked docstring gives the description, and the
    definition gives the name. There is no separate catalogue file.
    """
    catalogue = []
    for kind, folder in FOLDERS.items():
        base = GRAPH_DIR / 'LeanWriteSpec' / folder
        for path in sorted(base.rglob('*.lean')):
            parts = path.relative_to(base).parts
            if kind == 'PRIMARY':
                if len(parts) != 2 or parts[0] not in CATEGORY_FOLDERS:
                    raise RuntimeError('Missing or invalid specification category: ' + path.as_posix())
            elif len(parts) != 1:
                raise RuntimeError('Specification in wrong audience directory: ' + path.as_posix())
            text = path.read_text()
            declared = re.findall(r'^def\s+(\w+)\s*:\s*Prop\s*:=', text, re.M)
            marked = MARKED.findall(text)
            if [name for _, _, name in marked] != declared:
                raise RuntimeError('Missing or inconsistent marked English description in ' + path.as_posix())
            for marker, description, name in marked:
                if marker != kind:
                    raise RuntimeError(f'Specification in wrong audience directory: {name}')
                if not description.strip() or '/--' in description:
                    raise RuntimeError('Missing or inconsistent marked English description: ' + name)
                item = {'name': name, 'group': path.stem, 'description': description,
                        'spec': 'LeanWrite.Spec.' + name, 'proof': 'LeanWrite.Proofs.' + name,
                        'kind': kind, 'source': path.relative_to(ROOT).as_posix()}
                if kind == 'PRIMARY':
                    item['category'] = CATEGORY_FOLDERS[parts[0]]
                catalogue.append(item)
    return catalogue


def extractor_source(catalogue):
    names = ', '.join('``' + item['proof'] for item in catalogue)
    return '''import LeanWriteProof
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names : Array Name := #[NAMES]
  let mut pending := names
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing declaration {n}"
    let refs := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    let refs := refs.filter fun d => d.toString.startsWith "LeanWrite.Proofs." || d.toString.startsWith "_private.LeanWriteProof."
    liftIO <| IO.println ("SPEC_DEP " ++ (Json.mkObj [("name", toJson n.toString), ("references", toJson (refs.map Name.toString))]).compress)
    pending := pending ++ refs
'''.replace('NAMES', names)


def parse_extraction(output):
    raw = {}
    for line in output.splitlines():
        if line.startswith('SPEC_DEP '):
            item = json.loads(line.removeprefix('SPEC_DEP '))
            if item['name'] in raw:
                raise RuntimeError('Duplicate extracted declaration: ' + item['name'])
            raw[item['name']] = sorted(set(item['references']))
    return raw


def dependency_graph(catalogue, raw):
    public = {item['proof']: item['name'] for item in catalogue}
    edges, witnesses = {}, {}
    for proof, name in public.items():
        if proof not in raw:
            raise RuntimeError('Missing extracted proof: ' + proof)
        dependencies, paths = set(), {}
        pending = [(ref, [proof, ref]) for ref in raw[proof]]
        seen = set()
        while pending:
            ref, path = pending.pop(0)
            if ref in seen:
                continue
            seen.add(ref)
            if ref in public:
                dependencies.add(public[ref])
                paths[public[ref]] = path
            else:
                if ref not in raw:
                    raise RuntimeError('Missing extracted helper: ' + ref)
                pending.extend((child, path + [child]) for child in raw[ref])
        edges[name] = sorted(dependencies)
        witnesses[name] = paths
    visited, active = set(), set()
    def visit(name):
        if name in active:
            raise RuntimeError('Cyclic specification dependency: ' + name)
        if name in visited:
            return
        active.add(name)
        for child in edges[name]:
            visit(child)
        active.remove(name)
        visited.add(name)
    for name in edges:
        visit(name)
    parents = {name: sorted(parent for parent, deps in edges.items() if name in deps) for name in edges}
    roots = sorted(name for name in edges if not parents[name])
    def descendants(name):
        result = set()
        for child in edges[name]:
            result.add(child)
            result.update(descendants(child))
        return result
    nodes = []
    for item in sorted(catalogue, key=lambda x: x['name']):
        name = item['name']
        nodes.append({**item, 'kind': 'SECONDARY' if parents[name] else 'PRIMARY',
                      'dependencies': edges[name], 'used_by': parents[name],
                      'primary_ancestors': [r for r in roots if name in descendants(r)]})
    return {'method': 'Elaborated proof values and types; private/generated LeanWrite proof helpers expanded; stop at another catalogued public proof.',
            'edge_direction': 'specification -> specification used by its proof',
            'classification': 'PRIMARY iff in-degree is zero; SECONDARY otherwise. Isolated nodes are PRIMARY.',
            'scope': 'Dependencies of the current proofs, not mathematical necessity, module imports, or runtime calls. Library lemmas and uncatalogued helpers are not spec nodes.',
            'node_count': len(nodes), 'edge_count': sum(map(len, edges.values())),
            'primary_count': len(roots), 'secondary_count': len(nodes) - len(roots),
            'nodes': nodes, 'edges': [{'from': parent, 'to': child, 'proof_path': witnesses[parent][child]}
                                    for parent in sorted(edges) for child in edges[parent]]}


def validate_classification(catalogue, graph):
    actual = {node['name']: node for node in graph['nodes']}
    for item in catalogue:
        node = actual[item['name']]
        if item['kind'] != node['kind']:
            raise RuntimeError(f"Graph requires {node['kind']} classification for {item['name']}")
        if 'dependencies' in item and item['dependencies'] != node['dependencies']:
            raise RuntimeError('Stale catalog dependencies: ' + item['name'])
        if node['kind'] == 'SECONDARY' and not node['primary_ancestors']:
            raise RuntimeError('Secondary spec is not reachable from a primary: ' + item['name'])


def svg_graph(graph):
    nodes = {n['name']: n for n in graph['nodes']}
    remaining = set(nodes)
    components = []
    while remaining:
        todo = [min(remaining)]; component = set()
        while todo:
            name = todo.pop()
            if name in component:
                continue
            component.add(name)
            todo.extend(nodes[name]['dependencies'] + nodes[name]['used_by'])
        remaining -= component
        components.append(component)
    connected = sorted((c for c in components if len(c) > 1), key=lambda c: (-len(c), min(c)))
    isolated = sorted(next(iter(c)) for c in components if len(c) == 1)
    width = 1700
    parts = []
    positions = {}
    routes = {}
    y = 150
    def rect(name, x, row):
        n = nodes[name]; primary = n['kind'] == 'PRIMARY'
        fill, stroke = ('#e6f2ff', '#2563a6') if primary else ('#fff2dc', '#9a650b')
        label = html.escape(name)
        tip = html.escape(n['description'] + ' | ' + n['kind'])
        href = html.escape(n['source'].removeprefix('SRC/LEAN/SPECS/'))
        parts.append(f'<a href="{href}"><g id="{label}"><title>{tip}</title><rect x="{x}" y="{row}" width="340" height="38" rx="7" fill="{fill}" stroke="{stroke}"/><text x="{x+12}" y="{row+24}" font-size="14">{label}</text></g></a>')
        positions[name] = (x, row)
    for index, component in enumerate(connected, 1):
        levels = {}
        def level(name):
            if name not in levels:
                levels[name] = max((level(p) + 1 for p in nodes[name]['used_by']), default=0)
            return levels[name]
        for name in component:
            level(name)
        rows = max(Counter(levels.values()).values())
        long_edges = [e for e in graph['edges'] if e['from'] in component
                      and levels[e['to']] > levels[e['from']] + 1]
        height = rows * 56 + 75 + len(long_edges) * 14
        for lane, edge in enumerate(long_edges):
            routes[(edge['from'], edge['to'])] = (y + rows * 56 + 58 + lane * 14, lane)
        parts.append(f'<rect x="12" y="{y}" width="1676" height="{height}" rx="10" fill="#f8fafc" stroke="#cbd5e1"/>')
        parts.append(f'<text x="28" y="{y+27}" font-size="16" font-weight="bold">Dependency component {index} · {len(component)} specifications</text>')
        for depth in sorted(set(levels.values())):
            for row, name in enumerate(sorted(n for n in component if levels[n] == depth)):
                rect(name, 28 + depth * 420, y + 48 + row * 56)
        y += height + 22
    y += 14
    parts.append(f'<text x="28" y="{y}" font-size="19" font-weight="bold">{len(isolated)} isolated primary specifications (no spec dependencies and no parents)</text>')
    y += 24
    for i, name in enumerate(isolated):
        rect(name, 28 + (i % 4) * 420, y + (i // 4) * 54)
    y += ((len(isolated) + 3) // 4) * 54 + 30
    lines = []
    for edge in graph['edges']:
        x1, y1 = positions[edge['from']]; x2, y2 = positions[edge['to']]
        x1 += 340; y1 += 19; y2 += 19
        middle = (x1+x2)/2
        route = routes.get((edge['from'], edge['to']))
        if route:
            bottom, lane = route
            left, right = x1 + 12 + lane * 3, x2 - 12 - lane * 3
            path = f'M{x1},{y1} H{left} V{bottom} H{right} V{y2} H{x2}'
        else:
            path = f'M{x1},{y1} C{middle},{y1} {middle},{y2} {x2},{y2}'
        lines.append(f'<path d="{path}" fill="none" stroke="#718096" stroke-width="1.4" marker-end="url(#arrow)"/>')
    # Edges overlay component backgrounds; node boxes overlay edges.
    backgrounds = [p for p in parts if not p.startswith('<a')]
    boxes = [p for p in parts if p.startswith('<a')]
    return f'''<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{y}" viewBox="0 0 {width} {y}">
<title>LeanWrite specification dependency graph</title>
<desc>All {graph['node_count']} specifications. Arrows point from a specification to a dependency used in its proof. Blue: primary roots. Amber: secondary dependencies.</desc>
<defs><marker id="arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse"><path d="M 0 0 L 10 5 L 0 10 z" fill="#718096"/></marker></defs>
<rect width="100%" height="100%" fill="white"/>
<g font-family="Arial, sans-serif" fill="#172b46">
<text x="28" y="40" font-size="27" font-weight="bold">LeanWrite · specification dependencies</text>
<text x="28" y="73" font-size="18">{graph['node_count']} specs · {graph['primary_count']} primary roots (blue) · {graph['secondary_count']} secondary dependencies (amber) · {graph['edge_count']} arrows</text>
<text x="28" y="104" font-size="16">Arrow: parent spec → spec used in its proof. Private helper paths are expanded. Isolated specs are primary.</text>
<text x="28" y="128" font-size="14">Current proof dependencies, not mathematical necessity or a judgment of human relevance. Click a node for its source.</text>
{''.join(backgrounds)}{''.join(lines)}{''.join(boxes)}</g></svg>
'''


def artifact_texts(graph):
    dot = ['digraph Specifications {', '  rankdir=LR;', '  node [shape=box, style="rounded,filled"];']
    mermaid = ['flowchart LR']
    for n in graph['nodes']:
        color = '#e6f2ff' if n['kind'] == 'PRIMARY' else '#fff2dc'
        dot.append(f'  "{n["name"]}" [fillcolor="{color}"];')
        mermaid.append(f'  {n["name"]}["{n["name"]}"]:::{n["kind"].lower()}')
    for e in graph['edges']:
        dot.append(f'  "{e["from"]}" -> "{e["to"]}";')
        mermaid.append(f'  {e["from"]} --> {e["to"]}')
    dot.append('}')
    mermaid += ['  classDef primary fill:#e6f2ff,stroke:#2563a6', '  classDef secondary fill:#fff2dc,stroke:#9a650b']
    md = f'''# Specification dependency graph

[Open the complete graph](dependencies.svg) · [JSON with proof paths](dependencies.json) · [Graphviz source](dependencies.dot)

**{graph['node_count']} specifications, {graph['primary_count']} primary roots,
{graph['secondary_count']} secondary dependencies, {graph['edge_count']} edges.**

An arrow `A -> B` means the elaborated proof of A uses the public proof of B,
possibly through private or compiler-generated helpers. We expand those helpers
and stop at the next catalogued public proof. Transitive dependencies follow the
arrows. Standard library lemmas and internal helpers are not additional spec nodes.
Each JSON edge includes a witness path of Lean declaration names.

PRIMARY means zero incoming arrows; SECONDARY means at least one incoming arrow.
Isolated specs are PRIMARY. Every SECONDARY is reachable from a PRIMARY root.
This records dependencies of the current proof terms, not logical necessity or
human relevance. A helper-looking theorem unused by other spec proofs is PRIMARY
under this rule. Changing a proof can change this classification without changing
its statement. Module imports are a separate graph in `verification.json`.

Regenerate with `make spec-graph`; validate with `make test-proofs`. The fresh
proof audit independently re-extracts the graph and rejects stale classifications,
folder placement, markers or generated artifacts. All original propositions and their
hypotheses are retained.

## All nodes and direct dependencies

| Specification | Kind | Uses |
| --- | --- | --- |
'''
    for n in graph['nodes']:
        source = n['source'].removeprefix('SRC/LEAN/SPECS/')
        md += f"| [`{n['name']}`]({source}) | {n['kind']} | {', '.join('`'+d+'`' for d in n['dependencies']) or 'None'} |\n"
    md += '\n## Mermaid source\n\n```mermaid\n' + '\n'.join(mermaid) + '\n```\n'
    return {'dependencies.json': json.dumps(graph, indent=2) + '\n', 'dependencies.dot': '\n'.join(dot) + '\n',
            'dependencies.svg': svg_graph(graph), 'DEPENDENCIES.md': md}


def write_artifacts(graph):
    for filename, text in artifact_texts(graph).items():
        (GRAPH_DIR / filename).write_text(text)


def check_artifacts(graph):
    for filename, text in artifact_texts(graph).items():
        path = GRAPH_DIR / filename
        if not path.exists() or path.read_text() != text:
            raise RuntimeError('Stale graph artifact: ' + filename + '; run make spec-graph')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    catalogue = load_catalogue()
    subprocess.run(['bash', 'SRC/TOOLS/lake.sh', 'build', 'LeanWriteProof'], cwd=ROOT, check=True)
    folder = ROOT / 'tmp/spec-graph'; folder.mkdir(parents=True, exist_ok=True)
    extract = folder / 'Extract.lean'; extract.write_text(extractor_source(catalogue))
    result = subprocess.run(['bash', 'SRC/TOOLS/lake.sh', 'env', 'lean', str(extract)], cwd=ROOT,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True)
    graph = dependency_graph(catalogue, parse_extraction(result.stdout))
    validate_classification(catalogue, graph)
    if args.check:
        check_artifacts(graph)
    else:
        write_artifacts(graph)
    print(f"PASS: {graph['node_count']} graph nodes; {graph['edge_count']} edges; {graph['primary_count']} primary; {graph['secondary_count']} secondary.")


if __name__ == '__main__':
    main()
