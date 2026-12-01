#!/usr/bin/env python3
"""Regenerate or verify blueprint/source-links.json from the blueprint's \\lean{} names
using Lean's declaration ranges.

    python3 scripts/source_links.py [--check]
"""
import argparse
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHAPTERS = ROOT / 'blueprint/src/chapter'
MAP = ROOT / 'blueprint/source-links.json'


def blueprint_names():
    names = set()
    for tex in CHAPTERS.glob('*.tex'):
        for group in re.findall(r'\\lean\{([^}]*)\}', tex.read_text()):
            names.update(n.strip() for n in group.split(',') if n.strip())
    return sorted(names)


def locate(names):
    """Ask Lean for the module and first line of every declaration."""
    body = [
        'import GarrabrantPakCatalan',
        'open Lean',
        '',
        'def names : List Name := [',
        ',\n'.join(f'  ``{name}' for name in names),
        ']',
        '',
        '#eval show CoreM Unit from do',
        '  let env ← getEnv',
        '  for n in names do',
        '    let some idx := env.getModuleIdxFor? n | throwError m!"no module for {n}"',
        '    let some ranges ← findDeclarationRanges? n | throwError m!"no range for {n}"',
        '    IO.println s!"{n} {env.header.moduleNames[idx.toNat]!} {ranges.range.pos.line}"',
    ]
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as f:
        f.write('\n'.join(body) + '\n')
        tmp = f.name
    try:
        out = subprocess.run(
            ['lake', 'env', 'lean', tmp], cwd=ROOT, capture_output=True, text=True
        )
    finally:
        os.unlink(tmp)
    if out.returncode:
        raise SystemExit(out.stdout + out.stderr)
    locations = {}
    for line in out.stdout.splitlines():
        name, module, number = line.split()
        locations[name] = {'line': int(number), 'path': module.replace('.', '/') + '.lean'}
    return locations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    locations = locate(blueprint_names())
    text = json.dumps(locations, indent=2, sort_keys=True) + '\n'
    if args.check:
        assert MAP.read_text() == text, 'blueprint/source-links.json is stale'
        print(f'{len(locations)} source links are current')
    else:
        MAP.write_text(text)
        print(f'wrote {len(locations)} source links')


if __name__ == '__main__':
    main()
