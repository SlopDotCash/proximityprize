#!/usr/bin/env bash

# Compile-only helper. For the recommended routine validation wrapper, use ./scripts/validate.sh.

set -euo pipefail

# This wrapper takes no arguments; refuse them instead of silently dropping
# a mistyped flag and starting a full build (including for --help).
if [ "$#" -ne 0 ]; then
  echo "Usage: ./scripts/build-project.sh" >&2
  exit 2
fi

# Resolve this script's own directory, following symlinks: invoked by
# path (or through a symlink) while standing in another checkout,
# `git rev-parse --show-toplevel` in the caller's cwd points at that
# tree, so this script would build the wrong checkout and report its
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

echo "# Building project"
./scripts/lake-locked.sh build
