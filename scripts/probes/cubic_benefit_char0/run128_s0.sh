#!/bin/bash
# mu_128 two-full census, s = 0 branches only (third fibre meets both parity classes, normalised
# to contain 0 and 1), |A3| >= 11, kernel enumeration up to dimension 12, parity pruning
# (branches with >= 3 even and >= 3 odd test points are x^2-pullbacks and are skipped).
cd "$(dirname "$0")"
if [ "$#" -ne 0 ]; then
  echo "Usage: run128_s0.sh" >&2
  exit 2
fi
for p in $(seq 0 11); do
  SLIST=0 nice -n 15 python3 twofull_lattice7.py 128 11 12 12 $p > runs128/tl7_128_t11_s0_p$p.log 2>&1 &
done
wait
echo "S0 ALL DONE"
