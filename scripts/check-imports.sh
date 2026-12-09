#!/usr/bin/env bash
# Check the library/research boundary and both generated module umbrellas.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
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
for i in "${!generated_files[@]}"; do
  cp -p "${generated_files[$i]}" "$backup_dir/${backup_names[$i]}"
done
restore_original() {
  local i dest backup generated
  for i in "${!generated_files[@]}"; do
    dest="${generated_files[$i]}"
    backup="$backup_dir/${backup_names[$i]}"
    generated="$backup_dir/generated/${backup_names[$i]}"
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
    cp -p "$backup" "$dest"
  done
  rm -rf "$backup_dir"
}
trap restore_original EXIT
./scripts/update-lib.sh
python3 scripts/update-research-lib.py
mkdir "$backup_dir/generated"
for i in "${!generated_files[@]}"; do
  cp "${generated_files[$i]}" "$backup_dir/generated/${backup_names[$i]}"
done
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
