#!/usr/bin/env bash
set -euo pipefail

# This wrapper takes no arguments; refuse them instead of silently dropping
# a mistyped flag (including --help) and running anyway.
if [ "$#" -ne 0 ]; then
  echo "Usage: ./scripts/build-web.sh" >&2
  exit 2
fi

# Resolve this script's own directory, following symlinks, and build that
# checkout: `dirname "${BASH_SOURCE[0]}"` names the link's directory, so
# invoking this script through a symlink placed in another checkout cleared
# that checkout's build/site, copied its website/library, and ran its lake
# wrapper, reporting success for a tree it never looked at.
script_path="${BASH_SOURCE[0]}"
while [[ -L "$script_path" ]]; do
  script_dir="$(cd "$(dirname "$script_path")" && pwd -P)"
  script_path="$(readlink "$script_path")"
  [[ "$script_path" != /* ]] && script_path="$script_dir/$script_path"
done
cd "$(cd "$(dirname "$script_path")/.." && pwd -P)"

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
