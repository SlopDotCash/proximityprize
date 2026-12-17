#!/bin/bash
# certify.sh n m a c b s [extra flags]  -> writes DIMACS, runs cadical with DRAT proof, checks with drat-trim.
# Output: ~/cert/<tag>.{cnf,drat,cad.log,trim.log}; final line VERIFIED / FAILED / SAT
set -u
n=$1; m=$2; a=$3; c=$4; b=$5; s=$6; shift 6
tag=n${n}m${m}_${a}_${c}_${b}_s${s}${*:+_$(echo "$*" | tr -d ' -')}
mkdir -p ~/cert; cd ~/w08
python3 cw_cnf.py $n $m $a $c $b --s $s "$@" --dimacs ~/cert/$tag.cnf > ~/cert/$tag.gen.log
cadical --unsat -q ~/cert/$tag.cnf ~/cert/$tag.drat > ~/cert/$tag.cad.log 2>&1
rc=$?
if [ $rc -eq 20 ]; then
  ~/drat-trim/drat-trim ~/cert/$tag.cnf ~/cert/$tag.drat -t 50000 > ~/cert/$tag.trim.log 2>&1
  if grep -q "s VERIFIED" ~/cert/$tag.trim.log; then echo "$tag VERIFIED"; else echo "$tag FAILED"; fi
  sha256sum ~/cert/$tag.cnf | cut -c1-16
  rm -f ~/cert/$tag.drat
elif [ $rc -eq 10 ]; then echo "$tag SAT"; else echo "$tag rc=$rc"; fi
