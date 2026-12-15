#!/usr/bin/env bash
# Regenerate the canonical ArkLib umbrella and downstream library ownership.
set -euo pipefail

# This wrapper takes no arguments; refuse them instead of silently dropping
# a mistyped flag and regenerating the library surfaces (including --help).
if [ "$#" -ne 0 ]; then
  echo "Usage: ./scripts/update-lib.sh" >&2
  exit 2
fi

# Resolve this script's own directory, following symlinks: invoked by path
# or through a symlink while standing in another checkout, resolving the
# root from the caller's cwd would regenerate that tree's library surfaces
# and report success while this checkout's umbrella stays stale -- the
# same wrong-checkout trap scripts/pg-warm.sh already resolves its own
# directory to avoid.
script_path="${BASH_SOURCE[0]}"
while [[ -L "$script_path" ]]; do
  script_dir="$(cd "$(dirname "$script_path")" && pwd -P)"
  script_path="$(readlink "$script_path")"
  [[ "$script_path" != /* ]] && script_path="$script_dir/$script_path"
done
SCRIPT_DIR="$(cd "$(dirname "$script_path")" && pwd -P)"
cd "$SCRIPT_DIR/.."
python3 scripts/update-library-surfaces.py
