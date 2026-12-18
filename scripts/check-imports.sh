#!/usr/bin/env bash
# Check the library/research boundary and both generated module umbrellas.
set -euo pipefail

# This wrapper takes no arguments; refuse them instead of silently dropping
# a mistyped flag (including --help) and running anyway.
if [ "$#" -ne 0 ]; then
  echo "Usage: ./scripts/check-imports.sh" >&2
  exit 2
fi
# Resolve this script's own directory, following symlinks: invoked by
# path (or through a symlink) while standing in another checkout,
# `git rev-parse --show-toplevel` in the caller's cwd points at that
# tree, so this script would check (and regenerate/restore umbrellas
# in) the wrong checkout and report its result -- the same trap
# scripts/pg-warm.sh already resolves its own directory to avoid.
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
python3 scripts/integration/check_consolidation.py
python3 scripts/check-research-boundary.py
backup_dir="$(mktemp -d "${TMPDIR:-/tmp}/proximity-imports.XXXXXX")"
generated_files=(
  ArkLib.lean
  lakefile.toml
  ArkLib/Extensions.lean
  ArkLib/Downstream.lean
  ArkLib/Research/ProximityGap/All.lean
)
backup_names=(
  ArkLib.lean
  lakefile.toml
  Extensions.lean
  Downstream.lean
  Research-All.lean
)
# cp -p: the backup carries the original mtime/mode, so restoring it does
# not bump every umbrella's mtime on every run (clean runs included).
# A generated file that is missing before the run is recorded with a
# marker, like snapshot() below: it is exactly the out-of-date state this
# check exists to report, but an unguarded cp died on it before any
# generator ran, with only a raw `cp: cannot stat` and no verdict.
for i in "${!generated_files[@]}"; do
  if [[ -f "${generated_files[$i]}" ]]; then
    cp -p "${generated_files[$i]}" "$backup_dir/${backup_names[$i]}"
  else
    : > "$backup_dir/${backup_names[$i]}.missing"
  fi
done
# Which generator rewrites which umbrella: update-lib.sh writes the
# first four, update-research-lib.py only the research umbrella. An edit
# that lands while a generator runs, on a file that generator does not
# rewrite, is a concurrent edit -- snapshot between the generators (and
# know which phase a failure interrupted) so it is not captured into
# the generated snapshot and then restored over.
phase=lib
snapshot() {
  local dir="$1" i
  mkdir "$backup_dir/$dir"
  for i in "${!generated_files[@]}"; do
    # A file deleted while a generator ran is recorded with a marker
    # instead of dying on cp: the remaining generators and comparisons
    # still run, and the deletion is handled like a concurrent edit.
    if [[ -f "${generated_files[$i]}" ]]; then
      cp "${generated_files[$i]}" "$backup_dir/$dir/${backup_names[$i]}"
    else
      : > "$backup_dir/$dir/${backup_names[$i]}.missing"
    fi
  done
}
# Record the current content of $2 (index $1) as a concurrent edit to
# preserve, if it differs from the baseline snapshot file $3. A missing
# $2 is a concurrent deletion, preserved via a marker file.
flag_concurrent() {
  local i="$1" dest="$2" baseline="$3"
  if [[ ! -f "$baseline" ]]; then
    # The baseline itself was missing (marker recorded): still missing is
    # no change, but a file appearing while a generator that does not
    # rewrite it ran is a concurrent creation to preserve.
    if [[ -f "$dest" ]]; then
      mkdir -p "$backup_dir/preserve"
      cp "$dest" "$backup_dir/preserve/${backup_names[$i]}"
    fi
  elif [[ ! -f "$dest" ]]; then
    mkdir -p "$backup_dir/preserve"
    : > "$backup_dir/preserve/${backup_names[$i]}.missing"
  elif ! cmp -s "$baseline" "$dest"; then
    mkdir -p "$backup_dir/preserve"
    cp "$dest" "$backup_dir/preserve/${backup_names[$i]}"
  fi
}
restore_original() {
  local i dest backup generated preserve baseline
  for i in "${!generated_files[@]}"; do
    dest="${generated_files[$i]}"
    backup="$backup_dir/${backup_names[$i]}"
    generated="$backup_dir/generated/${backup_names[$i]}"
    preserve="$backup_dir/preserve/${backup_names[$i]}"
    # A concurrent deletion spotted between the generators, still in
    # effect (a later generator recreating the file supersedes it):
    # keep the file deleted and say so, like a concurrent edit.
    if [[ -f "$preserve.missing" && ! -f "$dest" ]]; then
      echo "warning: $dest changed during check-imports;" \
        "leaving the newer edit in place." >&2
      continue
    fi
    # A concurrent edit spotted between the generators, still in place
    # (a later generator rewriting the file supersedes it): keep it.
    if [[ -f "$preserve" ]] && cmp -s "$preserve" "$dest"; then
      echo "warning: $dest changed during check-imports;" \
        "leaving the newer edit in place." >&2
      continue
    fi
    # Once generation has finished we know exactly what the generators
    # wrote. A file that now matches neither that output nor the backup
    # was edited concurrently after generation; restoring over it would
    # silently discard that edit, so leave it and say so.
    if [[ -f "$generated" ]] && ! cmp -s "$generated" "$dest" \
        && ! cmp -s "$backup" "$dest"; then
      echo "warning: $dest changed during check-imports;" \
        "leaving the newer edit in place." >&2
      continue
    fi
    # Generation left the file missing but it exists now with content
    # that is not the backup: it was recreated after generation.
    if [[ -f "$generated.missing" && -f "$dest" ]] \
        && ! cmp -s "$backup" "$dest"; then
      echo "warning: $dest changed during check-imports;" \
        "leaving the newer edit in place." >&2
      continue
    fi
    # A generator failed or was interrupted: files it does not rewrite
    # that differ from their pre-generator baseline were edited while
    # it ran, so keep those too. Its own (partial) output is restored.
    if [[ "$phase" == lib && "$i" -eq 4 ]]; then
      baseline="$backup"
    elif [[ "$phase" == research && "$i" -ne 4 ]]; then
      baseline="$backup_dir/after-lib/${backup_names[$i]}"
    else
      baseline=""
    fi
    if [[ -n "$baseline" && -f "$baseline" ]] \
        && ! cmp -s "$baseline" "$dest"; then
      echo "warning: $dest changed during check-imports;" \
        "leaving the newer edit in place." >&2
      continue
    fi
    # The baseline was missing and the file appeared while a generator
    # that does not rewrite it ran: a concurrent creation, kept like a
    # concurrent edit. (The generator's own output has no baseline and
    # falls through to the restore below.)
    if [[ -n "$baseline" && ! -f "$baseline" && -f "$dest" ]]; then
      echo "warning: $dest changed during check-imports;" \
        "leaving the newer edit in place." >&2
      continue
    fi
    if [[ -f "$backup.missing" ]]; then
      # Originally absent: restoring means removing the generated file.
      rm -f "$dest"
    else
      cp -p "$backup" "$dest"
    fi
  done
  rm -rf "$backup_dir"
}
trap restore_original EXIT
./scripts/update-lib.sh
snapshot after-lib
# update-lib.sh does not rewrite the research umbrella: any change to
# it since the backup landed while update-lib.sh was running.
flag_concurrent 4 "${generated_files[4]}" "$backup_dir/${backup_names[4]}"
phase=research
python3 scripts/update-research-lib.py
snapshot generated
# The research generator rewrites only its own umbrella: any change to
# the other four since update-lib.sh finished landed while it ran.
for i in 0 1 2 3; do
  flag_concurrent "$i" "${generated_files[$i]}" \
    "$backup_dir/after-lib/${backup_names[$i]}"
done
phase=done
status=0
if ! cmp -s "$backup_dir/ArkLib.lean" ArkLib.lean; then
  echo 'ArkLib.lean is out of date; run scripts/update-lib.sh.'
  status=1
fi
if ! cmp -s "$backup_dir/Research-All.lean" ArkLib/Research/ProximityGap/All.lean; then
  echo 'Research All.lean is out of date; run scripts/update-research-lib.py.'
  status=1
fi
if ! cmp -s "$backup_dir/lakefile.toml" lakefile.toml; then
  echo 'Downstream library ownership is out of date; run scripts/update-lib.sh.'
  status=1
fi
if ! cmp -s "$backup_dir/Extensions.lean" ArkLib/Extensions.lean; then
  echo 'ArkLib/Extensions.lean is out of date; run scripts/update-lib.sh.'
  status=1
fi
if ! cmp -s "$backup_dir/Downstream.lean" ArkLib/Downstream.lean; then
  echo 'ArkLib/Downstream.lean is out of date; run scripts/update-lib.sh.'
  status=1
fi
exit "$status"
