#!/usr/bin/env bash
# Keep doc-gen4 and checkdecls out of the dependency graph of ArkLib users.
set -euo pipefail
if (( $# )); then
  echo "Usage: ./scripts/prepare-docbuild.sh" >&2
  exit 2
fi
cd "$(git rev-parse --show-toplevel)"
mkdir -p docbuild/docs
cp website/blueprint/src/references.bib docbuild/docs/references.bib
MATHLIB_NO_CACHE_ON_UPDATE=1 ./scripts/lake-locked.sh -d docbuild update Arklib
