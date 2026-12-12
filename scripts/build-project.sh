#!/usr/bin/env bash

# Compile-only helper. For the recommended routine validation wrapper, use ./scripts/validate.sh.

set -euo pipefail

# This wrapper takes no arguments; refuse them instead of silently dropping
# a mistyped flag and starting a full build (including for --help).
if [ "$#" -ne 0 ]; then
  echo "Usage: ./scripts/build-project.sh" >&2
  exit 2
fi

REPO_ROOT="$(git rev-parse --show-toplevel)"
cd "$REPO_ROOT"

echo "# Building project"
./scripts/lake-locked.sh build
