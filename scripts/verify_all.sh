#!/usr/bin/env bash
# End-to-end verification: Lean build, tests, linter, policy, axioms, blueprint PDF & web.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

echo "==> 1. Lean build"
lake build

echo "==> 2. Lean tests & axiom snapshots (warnings as errors)"
lake --wfail test

echo "==> 3. Lean linter"
lake lint

echo "==> 4. Repository policy & layer checks"
./scripts/policy.sh

echo "==> 5. Blueprint PDF"
leanblueprint pdf
if grep -E 'Citation .* undefined|There were undefined references' blueprint/print/print.log; then
  echo "FAIL: undefined references or citations in print.log" >&2
  exit 1
fi
cp blueprint/print/print.bbl blueprint/src/web.bbl

echo "==> 6. Blueprint web & declaration/axiom audit"
test -s blueprint/src/web.bbl
leanblueprint web
lake exe checkdecls blueprint/lean_decls
python3 scripts/source_links.py --check
python3 scripts/check_blueprint.py

echo "==> ALL VERIFICATION GATES PASSED"
