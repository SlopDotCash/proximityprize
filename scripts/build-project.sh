#!/usr/bin/env bash

# Compile-only helper. For the recommended routine validation wrapper, use ./scripts/validate.sh.

set -euo pipefail

# This wrapper takes no arguments; refuse them instead of silently dropping
# a mistyped flag and starting a full build (including for --help).
if [ "$#" -ne 0 ]; then
  echo "Usage: ./scripts/build-project.sh" >&2
  exit 2
fi

# Resolve this script's own directory, following symlinks, and build that
# checkout: `git rev-parse --show-toplevel` resolves the caller's tree, so
# invoking this script by path (or through a symlink) from inside another
# checkout built that checkout and reported success for a tree it never
# looked at.
script_path="${BASH_SOURCE[0]}"
while [[ -L "$script_path" ]]; do
  script_dir="$(cd "$(dirname "$script_path")" && pwd -P)"
  script_path="$(readlink "$script_path")"
  [[ "$script_path" != /* ]] && script_path="$script_dir/$script_path"
done
SCRIPT_DIR="$(cd "$(dirname "$script_path")" && pwd -P)"
cd "$SCRIPT_DIR/.."

echo "# Building project"
./scripts/lake-locked.sh build
