"""Error counts at n = 2^30 for the in-tree (already instantiated) theorems."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from decimal import Decimal, getcontext
from math import isqrt
getcontext().prec = 60
n = 2**30
ks = [2**29, 2**28, 2**27, 2**26]
P_BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
import math
print("BLS P bits: %.4f" % math.log2(P_BLS))
def per4096(a): return a * (n // 4096)
def per65536(a): return a * (n // 65536)
print("Johnson: first count beyond finite Johnson radius e_J = n - floor(sqrt(n(k-1)))  (agreements A_J = floor(sqrt(n(k-1)))+1 needed > sqrt)")
for k in ks:
    s = isqrt(n*(k-1))
    # strict Johnson: A^2 > n(k-1)  <=> A >= s+1 ; errors e = n - A
    print(k, "sqrt(n(k-1)) floor", s, " largest e with A^2>n(k-1):", n-(s+1), " docstring Johnson count (first beyond):", n - s)
print()
print("First-order lists (ultra-fine 65536):", [per65536(a) for a in [20314,34801,44611,51226]])
print("Second-order lists (1293.. per 4096):", [per4096(a) for a in [1293,2220,2838,3245]])
print("FO MCA four_rates (p>=2^225):", [per4096(a) for a in [1262,2166,2780,3195]])
print("FO MCA four_rates_wide (p>=2^240):", [per4096(a) for a in [1269,2174,2788,3201]])
sq = [(2048,2830,36),(1024,1925,37),(512,1311,37),(256,897,37),(2048,2827,44),(1024,1922,42),(512,1308,45),(256,895,41),(2048,2826,55),(1024,1921,47),(512,1307,58),(256,894,47)]
for (k,A,b) in sq:
    print(f"  squarefree case k0={k} A0={A}: radius {4096-A}/4096 -> e={per4096(4096-A)}, needs p >= 2^{128+b+60}")
print("SO MCA stratified BLS (rates 1/4,1/8,1/16):", [per4096(a) for a in [2176,2800,3216]])
print("SO MCA sharp BLS sixteenth:", per4096(3206))
# RateIntervalJohnsonGain: delta = 1 - sqrt((k-1)/n) + 1/100, closed ball: e <= delta n
for k in ks:
    # floor((1 - sqrt((k-1)/n) + 1/100) * n) = n + n/100 - ceil(sqrt((k-1) n))  carefully
    x = Decimal(k-1)/Decimal(n)
    d = (1 - x.sqrt() + Decimal(1)/100) * n
    print("RateIntervalJohnsonGain k=",k," delta*n =", d, " floor:", int(d))
# Johnson budget ladder rungs
rungs = {36:[809436144,632740718,483183820,364507091],38:[800832444,597588455,443740243,326934125],40:[787677771,576017749,419537945,305133330],
         44:[771039427,552579357,395422598,282712840],48:[764044098,543143957,385879738,274060575],52:[761164849,539364921,382103221,270660568],
         56:[760012142,537861339,380608005,269317315],60:[759552892,537264063,380015046,268785235],64:[759370333,537026949,379779812,268574235],
         72:[759269061,536895487,379649432,268457309],80:[759253107,536874782,379628900,268438896],88:[759250594,536871521,379625666,268435997],
         96:[759250199,536871008,379625157,268435540]}
for b in [64,96]:
    print(f"Johnson ladder beta={b} (q>=2^{128+b}):", [n-A for A in rungs[b]])
print("Failure (reserved fiber):", [126*(n//256)+1, 190*(n//256)+1, 222*(n//256)+1, 478*(n//512)+1])
