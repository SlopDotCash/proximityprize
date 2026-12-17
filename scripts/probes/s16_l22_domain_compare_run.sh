#!/bin/bash
set -euo pipefail
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-8}
bin=${1:-"${L22WORK:-$HOME/l22work}/domain_compare"}
P="97 113 193 257 337 401 1153 4801 12289 974198593"
for ke in "8 5" "10 4"; do
  for D in mu ap rand1 rand2 rand3; do
    DOMAIN=$D "$bin" 16 $ke 3 20000 $P
  done
done
