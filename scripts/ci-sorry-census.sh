#!/usr/bin/env bash
# CI sorry census: scans ArkLib/ for live `sorry`/`admit` tokens outside
# comments and docstrings.  Exits non-zero if any live holes remain.
#
# Usage:  ./scripts/ci-sorry-census.sh [--json census.json]
#
# The scanner decides what is live code with the shared Lean lexer
# (scripts/lean_lexer.py), like scripts/sorry_census.py, so a comment marker
# inside a string literal or a quote inside a character literal cannot mask
# the live `sorry`/`admit` tokens that follow it.
#
# Implements requirement (2) of issue #47.
set -euo pipefail

JSON_OUT=""
while (( $# )); do
  case "$1" in
    --json)
      shift
      # A trailing --json with no value used to leave JSON_OUT empty, so
      # the census ran, wrote no JSON, and still exited 0 on a clean tree:
      # a caller gating on the census file saw success with no artifact.
      if (( ! $# )) || [[ -z "$1" ]]; then
        echo "ERROR: --json requires an output path" >&2
        exit 1
      fi
      JSON_OUT="$1"
      shift
      ;;
    *) echo "Unknown arg: $1" >&2; exit 1 ;;
  esac
done

# Resolve this script's own checkout, following symlinks, instead of
# `git rev-parse --show-toplevel` in the caller's cwd: invoked by path
# (or through a symlink) while standing in another checkout, that
# scanned the caller's ArkLib/ with the caller's lean_lexer.py and
# wrote --json there, so a clean foreign tree reported 0 holes and
# exited 0 while this checkout's live sorry/admit tokens were never
# scanned -- the same wrong-checkout trap scripts/pg-warm.sh already
# resolves its own directory to avoid. Argument refusal above still
# happens first, and a failed resolution exits before any scan or
# write. A relative --json path stays relative to the scanned root,
# as it was when the root came from the caller's checkout.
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
REPO_ROOT="$(cd "$script_dir/.." && pwd -P)" || exit 1
cd "$REPO_ROOT" || exit 1

# The JSON report is written with a plain open(..., "w") below, so refuse
# an output that is not an unlinked report file of its own, exactly as
# scripts/sorry_census.py guards its --out: `--json ArkLib/Clean.lean`
# overwrote the scanned source with the census JSON (and still exited 0
# on a clean tree), a symlink or hard link wrote through to its target,
# and a FIFO blocked the write forever. Check before scanning so a
# refused output fails fast instead of after the census ran.
if [[ -n "$JSON_OUT" ]]; then
  if ! python3 -c '
import sys
from pathlib import Path

out = Path(sys.argv[1])
if out.is_symlink() or out.suffix.casefold() == ".lean" or (
        out.exists() and (not out.is_file() or out.stat().st_nlink > 1)):
    print(f"ERROR: --json must be an unlinked report file: {out}",
          file=sys.stderr)
    raise SystemExit(1)
' "$JSON_OUT"; then
    exit 1
  fi
fi

# ---------------------------------------------------------------------------
# Strip comments from a Lean file and search for sorry/admit tokens.
# Returns NUL-terminated records in the format: filename:line_number:token
# (NUL, not newline: a tracked filename may itself contain a newline, and
# a line-based protocol would split one hole into two fragments, inflate
# the count, and corrupt the --json file field.)
# ---------------------------------------------------------------------------
scan_file() {
  local f="$1"
  python3 -c "
import re, sys

sys.path.insert(0, sys.argv[2])
import lean_lexer

path = sys.argv[1]
with open(path, encoding='utf-8', errors='replace') as fh:
    text = fh.read()

# A character counts as live when it is code in at least one reading of the
# file (see lean_lexer.explore); past the exploration budget nothing is
# masked, so the census fails closed instead of hiding holes.
readings, exhausted = lean_lexer.explore(text)
live = bytes([1]) * len(text) if exhausted else lean_lexer.live_mask(readings)

# Search for sorry/admit as whole Lean identifiers in live code, so quoted
# or primed names such as «sorry» and sorry' are not holes.
token_re = re.compile(lean_lexer.ID_START + r'(sorry|admit)' + lean_lexer.ID_END)
for m in token_re.finditer(text):
    if not live[m.start(1)]:
        continue
    line_no = text.count('\n', 0, m.start(1)) + 1
    sys.stdout.write(f'{path}:{line_no}:{m.group(1)}\0')
" "$f" "$REPO_ROOT/scripts"
}

# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
echo "🔍 Running sorry/admit census on ArkLib/ ..."

HOLES=()
# NUL-delimited so a tracked path containing spaces (or glob characters)
# reaches scan_file whole instead of as fragments that fail to open and
# are silently skipped, which would report 0 holes for an unscanned file.
# A scan failure is fatal for the same reason: this gate must fail closed.
# Materialize the file list first and check the pipeline's status (pipefail
# propagates a find failure): a process substitution's exit status is never
# checked, so a find that fails partway -- e.g. an unreadable ArkLib
# subdirectory -- would scan a partial list and could report 0 holes for
# files it never reached.
FILE_LIST="$(mktemp)"
SCAN_OUT="$(mktemp)"
trap 'rm -f "$FILE_LIST" "$SCAN_OUT"' EXIT
if ! find -L ArkLib -type f -name '*.lean' -print0 | sort -z > "$FILE_LIST"; then
  echo "ERROR: failed to enumerate ArkLib/*.lean files" >&2
  exit 1
fi
while IFS= read -r -d '' f; do
  # Via a file, not command substitution: bash variables cannot hold the
  # NUL record separators.
  if ! scan_file "$f" > "$SCAN_OUT"; then
    echo "ERROR: failed to scan $f" >&2
    exit 1
  fi
  while IFS= read -r -d '' line; do
    [[ -n "$line" ]] && HOLES+=("$line")
  done < "$SCAN_OUT"
done < "$FILE_LIST"

if [[ -n "$JSON_OUT" ]]; then
  # Pass the output path as an argument, never interpolate it into the
  # Python source: a path containing a quote (it's.json) was a SyntaxError
  # and no census was written. Split each hole from the right for the
  # same reason paths are NUL-delimited above: a tracked file whose name
  # contains a colon (ArkLib/Has:Colon.lean) made int() parse the rest of
  # the filename as the line number and crashed the JSON write.
  python3 -c '
import json, sys
out, lines = sys.argv[1], sys.argv[2:]
entries = []
for l in lines:
    parts = l.rsplit(":", 2)
    if len(parts) == 3:
        entries.append({"file": parts[0], "line": int(parts[1]), "token": parts[2]})
with open(out, "w", encoding="utf-8") as fh:
    json.dump(entries, fh, indent=2)
print(f"Census written to {out} ({len(entries)} entries)")
' "$JSON_OUT" "${HOLES[@]+"${HOLES[@]}"}"
fi

COUNT=${#HOLES[@]}

if (( COUNT == 0 )); then
  echo "✅ Sorry census: 0 live holes found."
  exit 0
else
  echo ""
  echo "❌ Sorry census: $COUNT live sorry/admit hole(s) found:"
  echo ""
  for h in "${HOLES[@]}"; do
    echo "  $h"
  done
  echo ""
  echo "All sorry/admit tokens in ArkLib/ must be inside comments or docstrings."
  echo "See issue #47 for details."
  exit 1
fi
