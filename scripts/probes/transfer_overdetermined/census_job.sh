#!/bin/bash
# Exhaustive per-prime census of three-full-fibre pencils on mu_32 over primes p = 1 mod 32,
# with penum from ../transfer_separating_inputs (build: gcc -O3 -march=native -pthread -o penum penum.c).
# Usage: bash census_job.sh [RAWDIR]   (default ./raw; resumable; 16 threads; several hours)
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
PENUM=$HERE/../transfer_separating_inputs/penum
RAW=${1:-$HERE/raw}
mkdir -p "$RAW"
[ -x "$PENUM" ] || gcc -O3 -march=native -pthread -o "$PENUM" "$PENUM.c"
run() {
  f=$RAW/raw_$1_$2_$3.txt
  if [ ! -s "$f" ] || ! tail -1 "$f" | grep -q done; then "$PENUM" $1 $2 $3 16 > "$f.part" && mv "$f.part" "$f"; fi
  echo "$(date +%T) $1 $2 $3 $(tail -1 "$f")"
}
for p in $(python3 "$HERE/primes.py" 97 100000); do run 32 5 $p; done
for p in $(python3 "$HERE/primes.py" 97 20000); do run 32 6 $p; done
for p in $(python3 "$HERE/primes.py" 97 5000); do run 32 7 $p; done
for p in $(python3 "$HERE/primes.py" 97 2500); do run 32 8 $p; done
for p in $(python3 "$HERE/primes.py" 97 200000); do run 32 4 $p; done
echo ALLDONE
