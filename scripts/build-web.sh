#!/usr/bin/env bash
set -euo pipefail

# This wrapper takes no arguments; refuse them instead of silently dropping
# a mistyped flag (including --help) and running anyway.
if [ "$#" -ne 0 ]; then
  echo "Usage: ./scripts/build-web.sh" >&2
  exit 2
fi

repo_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_dir"

# Authored assets and generated output have separate homes.
DEST="build/site"
# Refuse a symlinked output path (as blueprint-ci.py does) instead of copying
# the library and docs through the link, outside the repository.
if [ -L build ] || [ -L "$DEST" ]; then
    echo "Error: $DEST must not be a symlink." >&2
    exit 1
fi
# Clear the previous build so deleted or renamed pages do not survive into
# the assembled site (and get the global nav injected and deployed).
rm -rf -- "$DEST"
mkdir -p "$DEST"
cp -a website/library/. "$DEST/"
# The docs copy below writes into "$DEST/docs". A symlinked docs entry in
# the authored library is copied as a link (cp -a), mkdir -p then succeeds
# through it, and the generated documentation is written to the link's
# target outside the repository -- the same escape the symlinked "$DEST"
# check above refuses, one level down. Refuse it before anything is built.
if [ -L "$DEST/docs" ]; then
    echo "Error: $DEST/docs must not be a symlink." >&2
    exit 1
fi

# Build the Lean Project Documentation
echo "Fetching Cache..."
./scripts/lake-locked.sh exe cache get

echo "Building Blueprint Declaration Environment..."
./scripts/lake-locked.sh build ArkLibBlueprint

echo "Building Project Documentation..."
./scripts/prepare-docbuild.sh
./scripts/lake-locked.sh -d docbuild build ArkLib:docs ArkLibExtensions:docs \
    ResearchProximityPrize:docs ProximityPrizeExtensions:docs ArkLibBlueprint:docs

# Build the Blueprint
echo "Building Blueprint..."
uv run --no-project --python 3.12 python scripts/blueprint-ci.py render
./scripts/lake-locked.sh -d docbuild build BlueprintDecls
./scripts/lake-locked.sh -d docbuild exe checkdecls "$PWD/website/blueprint/lean_decls"

# Prepare the Website Directory
echo "Assembling Website..."
mkdir -p "$DEST/docs"

# Copy Documentation
if [ -d "docbuild/.lake/build/doc" ]; then
    echo "Copying docs..."
    cp -a docbuild/.lake/build/doc/. "$DEST/docs/"
else
    echo "Error: Docs build directory not found." >&2
    exit 1
fi

echo "Website build complete in $DEST/"

# Inject Global Navigation
echo "Injecting Global Navigation..."
# The nav is part of the assembled site; a missing injector must fail the
# build instead of silently deploying pages without global navigation.
if [ ! -f "scripts/inject_nav.py" ]; then
    echo "Error: scripts/inject_nav.py not found; cannot inject global navigation." >&2
    exit 1
fi
uv run --no-project --python 3.12 python scripts/inject_nav.py "$DEST"

echo "Open $DEST/index.html to view."
