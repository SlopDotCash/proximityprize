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
# cp -a below preserves symlinks, so a linked asset under website/library
# would land in the assembled site as a link out of the repository: a
# linked docs/ or blueprint/ directory is then written through when the
# generated pages are copied/rendered into it, and a linked page or
# stylesheet at the site root is deployed as-is (inject_nav only walks
# docs/ and blueprint/). Refuse linked assets before clearing $DEST.
if [ -L website ] || [ -L website/library ] || [ ! -d website/library ]; then
    echo "Error: website/library must be a directory without a symlink." >&2
    exit 1
fi
symlinked_asset="$(find website/library -type l -print -quit)"
if [ -n "$symlinked_asset" ]; then
    echo "Error: website asset must not be a symlink: $symlinked_asset" >&2
    exit 1
fi
# Clear the previous build so deleted or renamed pages do not survive into
# the assembled site (and get the global nav injected and deployed).
rm -rf -- "$DEST"
mkdir -p "$DEST"
cp -a website/library/. "$DEST/"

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
