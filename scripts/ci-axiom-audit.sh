#!/usr/bin/env bash
# CI axiom audit — delegates to scripts/axiom_audit.py (manifest: flagship_axioms.txt).
#
# The legacy shell implementation and scripts/flagship-theorems.txt are deprecated.
# Use: python3 scripts/axiom_audit.py
#
# Implements requirements (3) and (4) of issue #47.
set -euo pipefail

# Resolve this script's own directory, following symlinks: invoked by
# path (or through a symlink) while standing in another checkout,
# `git rev-parse --show-toplevel` in the caller's cwd points at that
# tree, so this script would act on the wrong checkout and report its
# result -- the same trap scripts/pg-warm.sh already resolves its own
# directory to avoid.
script_path="${BASH_SOURCE[0]}"
case "$script_path" in
  */*) ;;
  *) script_path="$(command -v -- "$script_path")" || exit 1 ;;
esac
while [[ -L "$script_path" ]]; do
  script_dir="$(cd "$(dirname "$script_path")" && pwd -P)" || exit 1
  script_path="$(readlink "$script_path")" || exit 1
  [[ "$script_path" != /* ]] && script_path="$script_dir/$script_path"
done
script_dir="$(cd "$(dirname "$script_path")" && pwd -P)" || exit 1
REPO_ROOT="$(cd "$script_dir/.." && pwd -P)" || exit 1
cd "$REPO_ROOT" || exit 1

exec python3 ./scripts/axiom_audit.py "$@"
