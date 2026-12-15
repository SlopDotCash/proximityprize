#!/usr/bin/env bash
# Capped/truncated order three at the budgets 2^118 (every p >= 2^246) and 2^96 (every
# p >= 2^224), to compare with SecondOrderSponsorLists (340,677,306 / 583,726,647 /
# 745,667,914 / 852,782,123 errors).  Usage: run_capped_vs_order2.sh
set -u
if [ "$#" -ne 0 ]; then
  echo "Usage: run_capped_vs_order2.sh" >&2
  exit 2
fi
run() { out=$1; shift; echo "[$(date +%T)] $out"; systemd-run --user --scope --quiet -p MemoryMax=4G nice -n 10 python3 order3_capped_trunc_search.py "$@" > "$out" 2>&1; }
run capped_trunc_r2_246.out  2 246 8 90 4 60 0 20 160 2
run capped_trunc_r4_246.out  4 246 8 90 4 75 0 25 220 2
run capped_trunc_r8_246.out  8 246 8 90 4 90 0 30 290 2
run capped_trunc_r16_246.out 16 246 8 90 4 100 0 33 380 2
run capped_trunc_r2_224.out  2 224 2 50 1 40 0 13 80 2
run capped_trunc_r4_224.out  4 224 2 50 1 45 0 15 110 2
run capped_trunc_r8_224.out  8 224 2 50 1 50 0 16 140 2
run capped_trunc_r16_224.out 16 224 2 50 1 55 0 18 180 2
echo "[$(date +%T)] done"
