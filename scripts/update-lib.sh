#!/usr/bin/env bash
# Regenerate the canonical ArkLib umbrella and downstream library ownership.
set -euo pipefail

# This wrapper takes no arguments; refuse them instead of silently dropping
# a mistyped flag and regenerating the library surfaces (including --help).
if [ "$#" -ne 0 ]; then
  echo "Usage: ./scripts/update-lib.sh" >&2
  exit 2
fi

cd "$(git rev-parse --show-toplevel)"
python3 scripts/update-library-surfaces.py
