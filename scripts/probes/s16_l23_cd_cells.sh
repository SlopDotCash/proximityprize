#!/usr/bin/env bash
# Runner for s16_l23_cd_cells.c (swarm 2026-12-16, lane 23).
# Reproduces scripts/probes/_out_s16_l23_cd_cells.txt.  Total about 4 core-hours; the two
# large mode-B runs (p = 41, 73) are split into parts and may be run in parallel.
#   usage: scripts/probes/s16_l23_cd_cells.sh [small|all]
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
bin="$(mktemp -d)/cells"
gcc -O2 -march=native -o "$bin" "$here/s16_l23_cd_cells.c"
what="${1:-small}"
echo "## octagon n=8 k=4 (r=4), e=2, all syndrome lines"
for dom in mu ap; do for p in 17 41 73 97; do "$bin" $p 8 4 2 A $dom; done; done
echo "## n=8 k=2 (r=6), e=3 (t=4=2r/3), all lines with at least two labels"
"$bin" 17 8 2 3 B mu
"$bin" 17 8 2 3 B ap
if [ "$what" = all ]; then
  for i in 0 1 2 3 4 5; do "$bin" 41 8 2 3 B mu $i 6; done
  for i in 0 1 2 3 4 5 6; do "$bin" 73 8 2 3 B mu $i 7; done
fi
