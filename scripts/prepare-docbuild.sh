#!/usr/bin/env bash
# Keep doc-gen4 and checkdecls out of the dependency graph of ArkLib users.
set -euo pipefail
if (( $# )); then
  echo "Usage: ./scripts/prepare-docbuild.sh" >&2
  exit 2
fi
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
cd "$script_dir/.." || exit 1
mkdir -p docbuild/docs
cp website/blueprint/src/references.bib docbuild/docs/references.bib
MATHLIB_NO_CACHE_ON_UPDATE=1 ./scripts/lake-locked.sh -d docbuild update Arklib
