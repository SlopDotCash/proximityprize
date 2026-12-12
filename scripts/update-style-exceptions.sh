#!/usr/bin/env bash

# Regenerate the Proximity Prize style baseline from the current tracked tree.

set -euo pipefail

# This wrapper takes no arguments; refuse them instead of silently dropping
# a mistyped flag (including --help) and running anyway.
if [ "$#" -ne 0 ]; then
  echo "Usage: ./scripts/update-style-exceptions.sh" >&2
  exit 2
fi

repo_root="$(git rev-parse --show-toplevel)"
cd "$repo_root"

raw="$(mktemp "${TMPDIR:-/tmp}/proximity-style-raw.XXXXXX")"
generated="$(mktemp "${TMPDIR:-/tmp}/proximity-style-generated.XXXXXX")"
backup="$(mktemp "${TMPDIR:-/tmp}/proximity-style-backup.XXXXXX")"
baseline_saved=0
completed=0
cleanup() {
  # The baseline is truncated in place while lint-style.py runs, so any
  # exit before the regenerated file lands -- Ctrl-C, SIGTERM, or a
  # failing awk/sort/mv under `set -e` -- must put the backup back
  # instead of deleting the only copy of the original baseline.
  if (( baseline_saved == 1 && completed == 0 )); then
    cp "$backup" scripts/style-exceptions.txt || true
  fi
  rm -f "$raw" "$generated" "$backup"
}
trap cleanup EXIT

cp scripts/style-exceptions.txt "$backup"
baseline_saved=1
: > scripts/style-exceptions.txt

set +e
# NUL-delimited throughout: a tracked path containing a space (or a
# newline, which git would otherwise quote) must reach lint-style.py as
# one argument, or its exceptions are silently dropped from the baseline.
{
  printf '%s\0' ArkLib/Data/CodingTheory/ProximityGap.lean
  git ls-files -z 'ArkLib/Data/CodingTheory/ProximityGap/*.lean' 'ArkLib/Research/ProximityGap/*.lean'
} | sort -z -u | xargs -0 ./scripts/lint-style.py > "$raw"
lint_status=$?
set -e

if (( lint_status != 0 && lint_status != 1 && lint_status != 123 )); then
  cp "$backup" scripts/style-exceptions.txt
  echo "ERROR: style baseline generation failed with status $lint_status" >&2
  exit "$lint_status"
fi

# Exceptions are file-and-rule scoped (except the long-file watermark), so
# retain one representative line for each file/rule pair.
awk -F ' : ' '!seen[$1 FS $3]++' "$raw" | LC_ALL=C sort > "$generated"
mv "$generated" scripts/style-exceptions.txt
completed=1

echo "Updated scripts/style-exceptions.txt with $(wc -l < scripts/style-exceptions.txt) entries."
