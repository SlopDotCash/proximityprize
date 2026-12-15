#!/bin/bash
# usage: run_chunks.sh n m rmin repfile nchunks tag [a2lo a2hi]
if [ "$#" -lt 6 ] || [ "$#" -gt 8 ]; then
  echo "Usage: run_chunks4.sh n m rmin repfile nchunks tag [a2lo a2hi]" >&2
  exit 2
fi
n=$1; m=$2; r=$3; rep=$4; nc=$5; tag=$6; a2lo=${7:-0}; a2hi=${8:-99}
G=$(python3 -c "from cb_lib import *; print(primitive_nth_root($n,2013265921))")
tot=$(wc -l < $rep)
per=$(( (tot + nc - 1) / nc ))
for ((c=0;c<nc;c++)); do
  s=$((c*per)); e=$(((c+1)*per))
  nice -n 15 ./cbsearch4 $n $m $r $G $rep $s $e $a2lo $a2hi > runs/${tag}_c$c.txt 2> runs/${tag}_c$c.err &
done
wait
echo "ALL DONE $tag"
