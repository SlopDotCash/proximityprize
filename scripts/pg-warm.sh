#!/usr/bin/env bash
# pg-warm.sh — pre-build the Proximity Gap (#334) SUBSTRATE oleans ONCE, so every agent's
# `pg-iterate.sh` (lake env lean) starts hot and never stalls on a missing olean.
#
# Run this ONCE per machine (or after a mathlib bump). Do NOT run it per-iteration. It takes
# the build lock, so run it while no agent is mid-`./scripts/lake-locked.sh build`. After it finishes, all agents
# iterate lock-free in parallel via `scripts/pg-iterate.sh`.
#
# It builds only the substrate the Frontier lanes consume — NOT the full 808-file cone.
set -euo pipefail

# This wrapper takes no arguments; refuse them instead of silently dropping
# a mistyped flag (including --help) and running anyway.
if [ "$#" -ne 0 ]; then
  echo "Usage: ./scripts/pg-warm.sh" >&2
  exit 2
fi
# Resolve this script's own directory, following symlinks: invoked via a
# symlink or from another checkout, `dirname "$0"` points at the caller's
# tree, so lake-locked.sh would be missing (exit 127) or -- worse -- warm
# the wrong checkout and still report success.
script_path="${BASH_SOURCE[0]}"
while [[ -L "$script_path" ]]; do
  script_dir="$(cd "$(dirname "$script_path")" && pwd -P)"
  script_path="$(readlink "$script_path")"
  [[ "$script_path" != /* ]] && script_path="$script_dir/$script_path"
done
SCRIPT_DIR="$(cd "$(dirname "$script_path")" && pwd -P)"
cd "$SCRIPT_DIR/.."
MODS=(
  ArkLib.Data.CodingTheory.ProximityGap.MCAThresholdLedger
  ArkLib.Data.CodingTheory.ProximityGap.KKH26WitnessSpread
  ArkLib.Data.CodingTheory.ProximityGap.KKH26ThornerZaman
  ArkLib.Data.CodingTheory.ProximityGap.KKH26PolyFieldCeiling
  ArkLib.Data.CodingTheory.ProximityGap.MCAWitnessSpread
  ArkLib.Data.CodingTheory.ProximityGap.JohnsonListBound
  ArkLib.Data.CodingTheory.ProximityGap.InterleavingStabilityMCA
  ArkLib.Data.CodingTheory.ProximityGap.InterleavingStabilityMCAP
  ArkLib.Data.CodingTheory.Connections.ListDecodingAndCA
)
echo "Warming ${#MODS[@]} substrate modules (one-time, holds the build lock)…"
# one lake invocation builds them in parallel across all cores (shared dependency graph)
warm_log="$(mktemp "${TMPDIR:-/tmp}/pg-warm.XXXXXX")"
trap 'rm -f "$warm_log"' EXIT
if "$SCRIPT_DIR/lake-locked.sh" build "${MODS[@]}" >"$warm_log" 2>&1; then
  tail -n 2 "$warm_log"
else
  warm_status=$?
  cat "$warm_log" >&2 || true
  exit "$warm_status"
fi
echo "Done. Agents may now iterate lock-free with scripts/pg-iterate.sh."
