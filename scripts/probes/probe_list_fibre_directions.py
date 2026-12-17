#!/usr/bin/env python3
"""Check the weighted 36-fibre puncture bound using exact integers."""

from fractions import Fraction as F
from math import comb
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = BLS // (1 << 128)


def check(ok):
    if not ok:
        raise ArithmeticError("failed fibre count")


def pencils():
    source = Path(__file__).with_name("probe_list_cubic_pencils.cpp")
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"pencils")
        run(["c++","-std=c++17","-O3",str(source),"-o",exe],check=True)
        result = run([exe],capture_output=True,text=True,check=True)
    print(result.stdout,end="")
    count = int(result.stdout.split()[-1])
    check(count == 13554688)
    return count//6


def calculation(total):
    triples = comb(223,3)
    max_credit = 2*comb(256,36)+total*comb(247,27)
    print("Total credit at most",max_credit)
    print("Credit / C(223,3) / budget:",F(max_credit,triples*B))
    check(F(max_credit,triples*B) < F(726,1000))

    # Units of 1/1785. Monochromatic triples are charged only the
    # weakest universal rate here. Partition 223 into positive sizes.
    def loss(k):
        return ((1785-17)*comb(k,3) +
                (1785-210)*comb(k,2)*(223-k))

    def minimum(max_size):
        best = [0]
        for s in range(1,224):
            best.append(max(loss(k)+best[s-k] for k in range(1,min(s,max_size)+1)))
        return F(1785*triples-best[-1],1785)

    good = minimum(26)
    check(good > F(73,100)*triples)
    check(minimum(27)*B < max_credit)
    print("Exact 33, maximum class 26. Minimum credit:",good)

    def rich(r):
        return F(2*33,45*34)*comb(r,33)*comb(256-r,3)

    check(min(rich(r) for r in range(34,254)) == rich(34))
    check(rich(34) > good)
    print("34 through 253 full fibres. Minimum credit:",rich(34))
    count = int(max_credit/good)+1
    check(count*1000 < 994*B)
    print("At most",count,"messages outside the concentrated or dispersed cases")
    print("Outliers required at size B+1:",B+1-count)

    # Sparse-quotient extension, credits in units of 1/5355.
    for j,weight in enumerate([5355,630,630,51]):
        check(5355+2957*comb(j,2) <= weight+4725*j)
        if j >= 2:
            check(5355+2957*comb(j,2) <= 4725*j+51)
    check(comb(222,2) == 24531)
    check(24*222+19000 <= comb(222,2)+300)
    check(2957*19000 > 51*24531)
    for d in range(223):
        check(24*d <= comb(d,2)+300)

    def sparse_credit(edges):
        return 5355*triples-4725*221*edges+2957*(48*edges-300*223)

    sparse_bound = max_credit*5355//sparse_credit(2752)
    check(sparse_bound == 154094699209435107900114994603637113949)
    check(sparse_bound < B < max_credit*5355//sparse_credit(2753))
    print("Mean at most 2752 edges. List upper bound:",sparse_bound)


if __name__ == "__main__":
    calculation(pencils())
