#!/usr/bin/env python3
"""After `leanblueprint pdf` and `leanblueprint web`: the dependency graph and Lean
source links are present, and every `\\lean{}` declaration uses only standard axioms."""
import json
import subprocess
from pathlib import Path

from audit import ROOT, resolve, standard_axioms


def main():
    web = ROOT / 'blueprint/web'
    html = (web / 'index.html').read_text()
    graph = web / 'dep_graph_document.html'
    assert graph.is_file() and 'thm:obstruction' in graph.read_text()

    revision = subprocess.check_output(
        ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True
    ).strip()
    assert f'/blob/{revision}/GarrabrantPakCatalan/' in html, (
        'source links are not linked to HEAD'
    )
    assert 'mathlib4_docs/find/#doc/GarrabrantPakCatalan.' not in html
    locations = json.loads((ROOT / 'blueprint/source-links.json').read_text())
    for name, location in locations.items():
        lines = (ROOT / location['path']).read_text().splitlines()
        assert 1 <= location['line'] <= len(lines), name

    names = sorted(set((ROOT / 'blueprint/lean_decls').read_text().split()))
    assert set(names) == set(locations), (
        'source-links.json and lean_decls name different declarations'
    )
    resolve(names)
    standard_axioms(names)
    print(
        f'dependency graph, {len(locations)} source links (at {revision[:7]}) and '
        f'{len(names)} blueprint declarations verified (standard axioms only)'
    )


if __name__ == '__main__':
    main()
