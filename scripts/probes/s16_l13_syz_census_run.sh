#!/bin/bash
# Lane 13: p-sweep driver for s16_l13_syz_census.c (see that file for the definitions).
# usage: s16_l13_syz_census_run.sh <census-binary> > _out_s16_l13_syz_census.txt
set -euo pipefail
BIN=${1:-./s16_l13_syz_census}
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
primes() { # n, count of small primes, then a few large ones: all = 1 mod n, < 2^31
python3 - "$1" "$2" <<'PY'
import sys
n=int(sys.argv[1]); cnt=int(sys.argv[2])
def isp(m):
    if m<2: return False
    i=2
    while i*i<=m:
        if m%i==0: return False
        i+=1
    return True
out=[]; p=n+1
while len(out)<cnt:
    if isp(p): out.append(p)
    p+=n
for lo in (10**4,10**5,10**6,10**8,2**31-10**6):
    p=lo-(lo%n)+1
    while not isp(p) or p in out: p+=n
    if p<2**31: out.append(p)
print(*out)
PY
}
for nd in "12 3 14" "12 4 14" "16 4 14" "16 5 14" "18 6 14" "20 6 8" "20 5 5"; do
  set -- $nd
  if [ "$1 $2" != "12 3" ]; then echo; fi
  ps=$(primes "$1" "$3")
  for p in $ps; do "$BIN" census "$1" "$2" "$p"; done
done
