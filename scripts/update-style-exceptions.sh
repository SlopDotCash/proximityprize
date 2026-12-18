#!/usr/bin/env bash

# Regenerate the Proximity Prize style baseline from the current tracked tree.

set -euo pipefail

# This wrapper takes no arguments; refuse them instead of silently dropping
# a mistyped flag (including --help) and running anyway.
if [ "$#" -ne 0 ]; then
  echo "Usage: ./scripts/update-style-exceptions.sh" >&2
  exit 2
fi

# Resolve this script's own directory, following symlinks: invoked from
# another checkout, `git rev-parse --show-toplevel` names the caller's
# tree, so the caller's style baseline would be truncated and regenerated
# instead of this checkout's.
script_path="${BASH_SOURCE[0]}"
while [[ -L "$script_path" ]]; do
  script_dir="$(cd "$(dirname "$script_path")" && pwd -P)"
  script_path="$(readlink "$script_path")"
  [[ "$script_path" != /* ]] && script_path="$script_dir/$script_path"
done
SCRIPT_DIR="$(cd "$(dirname "$script_path")" && pwd -P)"
cd "$SCRIPT_DIR/.."

raw="$(mktemp "${TMPDIR:-/tmp}/proximity-style-raw.XXXXXX")"
lint_failures="$(mktemp "${TMPDIR:-/tmp}/proximity-style-failures.XXXXXX")"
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
  rm -f "$raw" "$generated" "$backup" "$lint_failures"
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
} | sort -z -u | LINT_FAILURES="$lint_failures" xargs -0 bash -c '
  ./scripts/lint-style.py "$@"
  status=$?
  # GNU xargs maps exits 1 through 125 to 123, so a crashing batch
  # (status 2+, e.g. lint-style.py exiting 3 on an unreadable file) was
  # indistinguishable from a batch that merely found style errors (1)
  # and the partial output silently became the new baseline. Record any
  # status other than 0/1 so the caller can fail closed.
  if (( status > 1 )); then
    echo "$status" >> "$LINT_FAILURES"
  fi
  exit "$status"
' _ > "$raw"
lint_status=$?
set -e

if (( lint_status != 0 && lint_status != 1 && lint_status != 123 )); then
  cp "$backup" scripts/style-exceptions.txt
  echo "ERROR: style baseline generation failed with status $lint_status" >&2
  exit "$lint_status"
fi

if [[ -s "$lint_failures" ]]; then
  cp "$backup" scripts/style-exceptions.txt
  batch_status="$(head -n 1 "$lint_failures")"
  echo "ERROR: style baseline generation failed: a lint batch exited $batch_status" >&2
  # Preserve the same abort status on BSD xargs (which exits 1 when
  # the child exits 255) as on GNU xargs (which exits 124).
  if (( batch_status == 255 )); then
    exit 124
  fi
  exit "$batch_status"
fi

# Exceptions are file-and-rule scoped (except the long-file watermark), so
# retain one representative line for each file/rule pair.
awk -F ' : ' '!seen[$1 FS $3]++' "$raw" | LC_ALL=C sort > "$generated"
mv "$generated" scripts/style-exceptions.txt
completed=1

echo "Updated scripts/style-exceptions.txt with $(wc -l < scripts/style-exceptions.txt) entries."
