#!/usr/bin/env bash
# Regenerates every *.out of this directory (run from scripts/probes/fourth_order_lists).
# Every script prints its own command line as the first line of its output.
# Usage: reproduce.sh [legacy|capped|all]   (default all).  At most 3 worker processes.
set -u
what=${1:-all}
if [ "$#" -gt 1 ]; then
  echo "Usage: reproduce.sh [legacy|capped|all]" >&2
  exit 2
fi
case "$what" in
  legacy|capped|all) ;;
  *)
    echo "Usage: reproduce.sh [legacy|capped|all]" >&2
    exit 2
    ;;
esac
py() { out=$1; shift; echo "[$(date +%T)] $out"; systemd-run --user --scope --quiet -p MemoryMax=4G nice -n 10 python3 "$@" > "$out" 2>&1; }
if [[ $what == legacy || $what == all ]]; then
  py fo4core_selftest.out fo4core.py
  py order4_obstruction.out order4_obstruction.py
  py order4_truncated.out order4_truncated.py
  for r in 2 4 8 16; do
    py tiered_r${r}_bls.out order3_tiered_search.py $r bls tiered 70 140 20 140
    py tiered_r${r}_255.out order3_tiered_search.py $r 255 tiered 70 140 20 140
  done
  py tiered_r2_246.out order3_tiered_search.py 2 246 tiered 10 90 4 60
  py capped_r2_wide.out order3_capped_search.py 2 bls 10 150 3 90 1,2,4,8
  py dfree_r2.out order3_dfree_probe.py 2 bls 1,1.05,1.1,1.2 85 160 20 90
  py order2_r2.out order2_search.py 2 246 common 107,150,200,250,300
  { for r in 4 8 16; do nice -n 10 python3 order2_search.py $r 246 common 107,150,200,250,300; done; } > order2_r4816.out 2>&1
  { nice -n 10 python3 order2_search.py 2 246 common 256,280,300,320
    for r in 4 8 16; do nice -n 10 python3 order2_search.py $r 246 common 220,240,256,280; done; } > order2_fine.out 2>&1
  py verify_tiered_profiles.out verify_tiered_profiles.py
  py verify_order2_profiles.out verify_order2_profiles.py
  py exact_block_rank.out exact_block_rank.py
  py tight_rows_probe.out tight_rows_probe.py
fi
if [[ $what == capped || $what == all ]]; then
  py capcore_selftest.out capcore.py
  ./run_capped_trunc.sh
  ./run_capped_vs_order2.sh
  py capped_trunc_r16_246_wide.out order3_capped_trunc_search.py 16 246 4 120 2 140 0 46 500 3
  py capped_trunc_r8_246_wide.out order3_capped_trunc_search.py 8 246 4 120 2 120 0 40 400 3
  py capped_trunc_r2_bls_allc.out order3_capped_trunc_search.py 2 bls 10 150 3 95 0 31 230 1
  py crossover_r2.out crossover_r2.py 2
  py verify_capped_profiles.out verify_capped_profiles.py
fi
echo "[$(date +%T)] done"
