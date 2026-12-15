#!/usr/bin/env bash
# Runs every capped/truncated order-three search of the follow-up (3 worker processes each).
# Usage: run_capped_trunc.sh  (from scripts/probes/fourth_order_lists)
if [ "$#" -ne 0 ]; then
  echo "Usage: run_capped_trunc.sh" >&2
  exit 2
fi
set -u
run() { out=$1; shift; echo "[$(date +%T)] $out"; systemd-run --user --scope --quiet -p MemoryMax=4G nice -n 10 python3 order3_capped_trunc_search.py "$@" > "$out" 2>&1; }
run capped_trunc_r2_bls.out  2 bls 75 145 30 95 0 31 230 3
run capped_trunc_r4_bls.out  4 bls 70 140 45 120 0 40 300 3
run capped_trunc_r8_bls.out  8 bls 65 135 55 140 0 46 380 3
run capped_trunc_r16_bls.out 16 bls 60 135 65 160 0 53 470 3
run capped_trunc_r2_255.out  2 255 75 145 30 95 0 31 230 3
run capped_trunc_r4_255.out  4 255 70 140 45 120 0 40 300 3
run capped_trunc_r8_255.out  8 255 65 135 55 140 0 46 380 3
run capped_trunc_r16_255.out 16 255 60 135 65 160 0 53 470 3
echo "[$(date +%T)] done"
