#!/usr/bin/env bash
# CI axiom audit — delegates to scripts/axiom_audit.py (manifest: flagship_axioms.txt).
#
# The legacy shell implementation and scripts/flagship-theorems.txt are deprecated.
# Use: python3 scripts/axiom_audit.py
#
# Implements requirements (3) and (4) of issue #47.
set -euo pipefail

# Resolve this script's own directory, following symlinks: invoked by path
# or through a symlink while standing in another checkout, resolving the
# root from the caller's cwd would audit that tree and report its result
# for this one -- the same wrong-checkout trap scripts/pg-warm.sh already
# resolves its own directory to avoid.
script_path="${BASH_SOURCE[0]}"
while [[ -L "$script_path" ]]; do
  script_dir="$(cd "$(dirname "$script_path")" && pwd -P)"
  script_path="$(readlink "$script_path")"
  [[ "$script_path" != /* ]] && script_path="$script_dir/$script_path"
done
SCRIPT_DIR="$(cd "$(dirname "$script_path")" && pwd -P)"
cd "$SCRIPT_DIR/.."

exec python3 ./scripts/axiom_audit.py "$@"
