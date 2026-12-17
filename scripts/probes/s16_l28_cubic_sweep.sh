#!/bin/bash
# usage: cubic_sweep.sh n maxp out : run the cubic-fibre count mod every prime p = 1 mod n below maxp
n=$1; maxp=$2; out=$3
python3 -c "
from s16_l28_lib import is_prime
print(' '.join(str(q) for q in range($n+1,$maxp,$n) if is_prime(q)))" > primes_$n.txt
for p in $(cat primes_$n.txt); do
  echo "$p $(./cubic $n $p 99 | grep max | awk '{print $NF}')" >> $out
done
