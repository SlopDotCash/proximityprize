#!/usr/bin/env bash
# Keep doc-gen4 and checkdecls out of the dependency graph of ArkLib users.
set -euo pipefail
if (( $# )); then
  echo "Usage: ./scripts/prepare-docbuild.sh" >&2
  exit 2
fi
# Resolve this script's own directory, following symlinks, and prepare that
# checkout: `git rev-parse --show-toplevel` resolves the caller's tree, so
# invoking this script by path (or through a symlink) from inside another
# checkout copied that checkout's bibliography into its docbuild tree and
# updated its docbuild package, reporting success for a tree it never
# looked at.
script_path="${BASH_SOURCE[0]}"
while [[ -L "$script_path" ]]; do
  script_dir="$(cd "$(dirname "$script_path")" && pwd -P)"
  script_path="$(readlink "$script_path")"
  [[ "$script_path" != /* ]] && script_path="$script_dir/$script_path"
done
cd "$(cd "$(dirname "$script_path")/.." && pwd -P)"
mkdir -p docbuild/docs
cp website/blueprint/src/references.bib docbuild/docs/references.bib
MATHLIB_NO_CACHE_ON_UPDATE=1 ./scripts/lake-locked.sh -d docbuild update Arklib
