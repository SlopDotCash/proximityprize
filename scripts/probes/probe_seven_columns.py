"""Dyadic and residue constraints for the six-overlap profile.
Mikhail Izhutkin (@mashingaan)
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit(
            "probe_seven_columns: run with assertions "
            "enabled (python -O strips its verification asserts)")

from fractions import Fraction
from math import isqrt

n = 2**30
for power in range(4,31):
    M = 2**power
    cap = (1+isqrt(1+4*(M//2-3)))//2
    assert cap*8 <= M
    if M > n//8:
        assert cap <= 32768 and 16*cap < M
assert Fraction(192,7)*Fraction(22,7) < 87
target = 625*(Fraction(15*n,28)-112)
assert 544*25706**2 + 1250*25706 < target <= 544*25707**2 + 1250*25707
assert (n//4-25706)*10000 > 4061*25706**2
assert 895**2+105**2 < 812200
assert 500000+550**2 < 812200 and 1000000-434**2 < 812200
assert 895*566 > 500000
assert 66*25706//1000 == 1696

assert (n//4-2*25706)*10000 > 4060*25706**2
survivors = 0
for a in range(500,1001):
    for b in range(1001-a):
        # a and b are the lower endpoints in units of one thousandth.
        e = 1000-a-b
        extra = max(e*e,2*(b+1)*e)
        if (a+1)**2 + extra <= 406100 or 2*(a+1)*(b+1)+e**2 <= 406100:
            continue
        assert a >= 601 and b >= 282 and e <= 66
        survivors += 1
        square = Fraction((a+1)**2+2*extra-406000,a*a)
        u = Fraction(isqrt(square.numerator*10**12 // square.denominator)+1,10**6)
        v = Fraction(2*(a+1)*(b+1)+2*e*e-406000,2*a*b)
        assert square <= u*u and u < Fraction(1,2)
        assert 4*v/(1-u)+v/(1-2*u) < Fraction(77,100)
assert survivors == 2954
print("Both Fourier constraints exclude all", survivors, "surviving boxes")
