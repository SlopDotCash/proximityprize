#!/bin/bash
# Reproduce the computations of docs/research/proximity-gap/surveys/2026-11-29-transfer-separating-inputs.md
# Run from this directory.  Uses at most 3 threads; total machine time a few hours on a loaded machine.
#   gcc -O3 -march=native -pthread -o penum penum.c
#   gcc -O3 -march=native -pthread -o plcheck plcheck.c
if [ "$#" -ne 0 ]; then
  echo "Usage: run_batch.sh" >&2
  exit 2
fi
set -u
cd "$(dirname "$0")"
mkdir -p raw outputs
run() { f=raw/raw_$1_$2_$3.txt; if [ ! -s $f ] || ! tail -1 $f | grep -q done; then nice -n 10 ./penum $1 $2 $3 3 > $f.part && mv $f.part $f; fi; echo "$(date +%T) $1 $2 $3 $(tail -1 $f)"; }
# section 6.1: censuses
for p in 17 97 113 193 241 257 337 353 401 433 449 577 593 641 673 769 881 929 977 1009 1153 1201 1217 1249 1297 1361 1409 1489 1553 1601 1697 1777 1873 1889 2017 2081 2113 2129 2161 2273 2417 2593 2609 2657 2689 2753 2801 2833 2897 3041 3089 3121 3137 3169 3217 3313 3329 3361 3457 3617 3697 3761 3793 3889 4001 4049 4129 4177 4241 4273 4289 4337 4481 4513 4561 4657 4673 4721 4801 4817 4993 65537; do for d in 3 4 5; do run 16 $d $p; done; done
for p in 97 193 257 353 449 577 641 673 769 929 1153 1217 1249 1409 1601 1697 1889 2017 2081 2113 2273 2593 2657 2689 2753 3041 3137 3169 3329 3361 3457 3617 4001 4129 4289 4481 4513 4673 4801 4993; do run 32 5 $p; done
for p in 97 193 577 641 673 769 929 1153; do run 32 6 $p; done
run 32 7 193
run 32 4 10177
# section 6.4: characteristic-0 census at (32, 8) in affine mode
f=raw/aff_32_8_1000033.txt; [ -s $f ] || nice -n 10 ./penum 32 8 1000033 3 affine > $f
# section 6.2: parity-lemma failure profiles
for p in 17 97 113 193 337 449 577 1153 4129 65537; do f=outputs/pl_16_$p.txt; [ -s $f ] || nice -n 10 ./plcheck 16 $p 8 3 > $f; done
for p in 97 193 257 353 449 577 1153 10177 1000033 1073741857; do f=outputs/pl5_32_$p.txt; [ -s $f ] || nice -n 10 ./plcheck 32 $p 5 3 > $f; done
f=outputs/pl_32_1000033.txt; [ -s $f ] || nice -n 10 ./plcheck 32 1000033 6 3 > $f
# analyses
python3 certificates_invariants.py
python3 production_primes_2adic.py
python3 pl4_certificate.py > pl4_certificate.out
python3 pigeonhole_small.py > pigeonhole_small.out
rm -f census_32_6.jsonl census_32_7.jsonl
{ python3 census_analysis.py raw 32 6 97 193 577 641 673 769 929 1153; python3 census_analysis.py raw 32 7 193; } > outputs/census_summary.out
python3 v2_statistics.py raw 32 5; for d in 3 4 5; do python3 v2_statistics.py raw 16 $d; done
python3 census_32_8_char0.py raw
(cd outputs && python3 ../pl_heuristic.py pl5_32_97.txt pl5_32_257.txt pl5_32_353.txt pl5_32_10177.txt pl5_32_1000033.txt > pl_heuristic.out)
