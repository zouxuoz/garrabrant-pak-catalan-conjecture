#!/usr/bin/env bash
# Repository policy checks, run in CI alongside the build.
set -uo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

LEAN_FILES=()
while IFS= read -r f; do LEAN_FILES+=("$f"); done < <(git ls-files '*.lean')
NON_TEST_FILES=()
for f in "${LEAN_FILES[@]}"; do
  case "$f" in GarrabrantPakCatalanTests.lean|GarrabrantPakCatalanTests/*) ;; *) NON_TEST_FILES+=("$f") ;; esac
done

if [[ ${#LEAN_FILES[@]} -eq 0 ]]; then
  echo "FAIL: no Lean files found; is this a git checkout?" >&2
  exit 1
fi

status=0

check() { # check <label> <grep-extended-regex> <file...>
  local label=$1 pattern=$2
  shift 2
  local hits
  hits=$(grep -nE "$pattern" "$@" 2>/dev/null || true)
  if [[ -n $hits ]]; then
    echo "    FAIL: $label" >&2
    printf '%s\n' "$hits" >&2
    status=1
  else
    echo "    ok: $label"
  fi
}

echo "==> Lean source policy"
check "no sorry"                '(^|[^[:alnum:]_.])sorry([^[:alnum:]_]|$)' "${LEAN_FILES[@]}"
check "no admit"                '(^|[^[:alnum:]_.])admit([^[:alnum:]_]|$)' "${LEAN_FILES[@]}"
check "no new axioms"           '^[[:space:]]*axiom[[:space:]]' "${LEAN_FILES[@]}"
check "no bare import Mathlib"  '^import Mathlib$' "${LEAN_FILES[@]}"
check "no native_decide outside GarrabrantPakCatalanTests" \
  '(^|[^[:alnum:]_.])native_decide([^[:alnum:]_]|$)' "${NON_TEST_FILES[@]}"

echo "==> Lean layer rules (ARCHITECTURE.md)"
if ! python3 "$ROOT_DIR/scripts/test_check_imports.py"; then
  status=1
fi
if python3 "$ROOT_DIR/scripts/check_imports.py"; then
  echo "    ok: every import respects the layer table"
else
  echo "    FAIL: import rule violated (see above)" >&2
  status=1
fi

exit "$status"
