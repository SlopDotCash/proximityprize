#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
W=${L13WORK:-"$HOME/l13work"}
O=_out_s16_l13_syz_census_extra.txt
[[ -x "$W/census" ]] || { echo "Build $W/census first" >&2; exit 1; }
: > "$O"
bigp() { python3 -c "
import sys
n=int(sys.argv[1]); lo=int(sys.argv[2]); p=lo-(lo%n)+1
def isp(m):
    i=2
    while i*i<=m:
        if m%i==0: return False
        i+=1
    return True
while not isp(p): p+=n
print(p)" $1 $2; }
for p in 17 97 193 1000033 2146483681; do "$W/census" census 16 3 $p; done >> $O
p1=$(bigp 21 1000000)
p2=$(bigp 21 2146000000)
for p in 43 127 1009 "$p1" "$p2"; do "$W/census" census 21 7 $p; done >> $O
"$W/census" census 16 4 2146483681 "$W/dump_16_4.txt" >> $O
"$W/census" census 18 6 2146483657 "$W/dump_18_6.txt" >> $O
"$W/census" census 24 8 2146483657 "$W/dump_24_8.txt" >> $O
echo EXTRA DONE >> $O
