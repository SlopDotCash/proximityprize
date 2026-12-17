#!/bin/bash
export OMP_NUM_THREADS=8
P="97 113 193 257 337 401 1153 4801 12289 974198593"
for ke in "8 5" "10 4"; do
  for D in mu ap rand1 rand2 rand3; do
    DOMAIN=$D /tmp/l22_dc 16 $ke 3 20000 $P
  done
done
