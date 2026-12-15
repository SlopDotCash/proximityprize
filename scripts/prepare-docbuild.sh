#!/usr/bin/env bash
# Keep doc-gen4 and checkdecls out of the dependency graph of ArkLib users.
set -euo pipefail
if (( $# )); then
  echo "Usage: ./scripts/prepare-docbuild.sh" >&2
  exit 2
fi
cd "$(git rev-parse --show-toplevel)"
# Refuse a symlinked destination (as build-web.sh does for its site
# output) instead of copying the bibliography through the link: a
# docbuild, docbuild/docs or references.bib link would make cp
# overwrite whatever file or directory it points at, outside the
# generated docbuild tree, before Lake ever runs. A hard-linked
# destination is the same trap without a link to see, and a
# non-regular destination (a directory, a FIFO) is not the file
# the doc build reads.
for path in docbuild docbuild/docs docbuild/docs/references.bib; do
  if [ -L "$path" ]; then
    echo "Error: $path must not be a symlink." >&2
    exit 1
  fi
done
dest="docbuild/docs/references.bib"
if [ -e "$dest" ] && [ ! -f "$dest" ]; then
  echo "Error: $dest must be a regular file." >&2
  exit 1
fi
if [ -f "$dest" ] && [ -n "$(find "$dest" -maxdepth 0 -links +1 -print -quit)" ]; then
  echo "Error: $dest must not be hard-linked." >&2
  exit 1
fi
mkdir -p docbuild/docs
cp website/blueprint/src/references.bib docbuild/docs/references.bib
MATHLIB_NO_CACHE_ON_UPDATE=1 ./scripts/lake-locked.sh -d docbuild update Arklib
