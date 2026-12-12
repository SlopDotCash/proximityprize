#!/usr/bin/env bash
# pg-iterate.sh — FAST single-file iteration for the Proximity Gap challenge (#334).
#
# WHY: `./scripts/lake-locked.sh build <module>` traces the whole 3000+-job dependency graph (~2-3 min even
# no-op) and takes the .lake build LOCK (serializes concurrent agents). `lake env lean
# <file>` elaborates ONE file against the already-built oleans — ~30s, NO lock — so many
# agents iterate in parallel on this 16-core box without clogging.
#
# USAGE:
#   scripts/pg-iterate.sh path/to/Frontier.lean        # type-check + emitted admission checks
#   scripts/pg-iterate.sh -q path/to/Frontier.lean     # quiet (errors only)
#
# REQUIREMENT: the file's imports must already be BUILT (oleans present). Build the
# substrate once with `./scripts/lake-locked.sh build <SubstrateModule>` (or `./scripts/lake-locked.sh exe cache get` for mathlib),
# then iterate with this script. Keep frontier imports MINIMAL — import only the specific
# substrate modules you consume, never the whole ProximityGap cone (cuts olean-load time).
#
# WHAT ✅ MEANS: the file compiles, the reported axiom set of every `#print axioms` line is
# inside {propext, Classical.choice, Quot.sound} plus the documented residuals of
# `scripts/residual_axioms.txt`, and CI gate 1 (`scripts/forbidden_tokens.py`) accepts the
# file. `requiredTests` records this script as the narrow check for prize work, so a ✅ here
# must not certify a file that `./scripts/validate.sh` rejects.
set -euo pipefail
QUIET=0; [[ "${1:-}" == "-q" ]] && { QUIET=1; shift; }
# Exactly one file: silently ignoring extra paths would print ✅ for a
# check that never looked at them.
if [[ $# -ne 1 ]]; then
  echo "usage: pg-iterate.sh [-q] <file.lean>" >&2
  exit 2
fi
F="$1"
# Resolve this script's own directory, following symlinks: invoked via a
# symlink, `dirname "${BASH_SOURCE[0]}"` points at the link's directory, so
# the gate scripts below would be "missing" and misreported as gate 1
# rejecting the checked file. (No cd: $F is relative to the caller's cwd.)
script_path="${BASH_SOURCE[0]}"
while [[ -L "$script_path" ]]; do
  script_dir="$(cd "$(dirname "$script_path")" && pwd)"
  script_path="$(readlink "$script_path")"
  [[ "$script_path" != /* ]] && script_path="$script_dir/$script_path"
done
SCRIPT_DIR="$(cd "$(dirname "$script_path")" && pwd)"
START=$(date +%s)
OUT="$(lake env lean -DautoImplicit=false -Dpp.fullNames=true "$F" 2>&1)" && RC=0 || RC=$?
ELAPSED=$(( $(date +%s) - START ))
if (( RC != 0 )); then
  printf '%s\n' "$OUT" >&2
  exit "$RC"
fi
# Compiler status above owns compile errors. Inspect only actual admission warnings
# and printed axiom reports. Full names match the residual manifest.
if ! command -v python3 >/dev/null; then
  echo "❌ FAIL: python3 is required for the source and axiom checks." >&2
  exit 1
fi
if ! GATE1="$(python3 "$SCRIPT_DIR/forbidden_tokens.py" "$F" 2>&1)"; then
  printf '❌ FAIL (%ss) — CI gate 1 (forbidden_tokens) rejects %s:\n' "$ELAPSED" "$F" >&2
  printf '%s\n' "$GATE1" | sed -n '1,20p' >&2
  exit 1
fi
DEBT="$(printf '%s\n' "$OUT" | python3 "$SCRIPT_DIR/check-iteration-output.py")" && DEBT_RC=0 || DEBT_RC=$?
if (( DEBT_RC != 0 )); then
  printf '❌ Admission check failed (%ss):\n%s\n' "$ELAPSED" "$DEBT" >&2
  exit "$DEBT_RC"
fi

if [[ $QUIET -eq 0 ]]; then
  printf '%s\n' "$OUT" | grep "depends on axioms" | sed -n '1,10p' || true
fi
echo "✅ OK (${ELAPSED}s) — $F"
