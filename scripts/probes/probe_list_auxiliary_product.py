"""Exact arithmetic for the auxiliary-product bound on arbitrary physical data.

Uses the coupled-direction and uniform-anchor certificates. In particular
the scalar calculation never assumes the received word is Laurent.
"""

from fractions import Fraction
from math import comb

from probe_list_coupled_directions import B, coupled, window_budget
from probe_list_uniform_anchor import BUDGET, RADII, bound, exact_cap


def check(condition):
    if not condition:
        raise AssertionError("auxiliary-product inequality failed")


def main():
    check(B == BUDGET and 2*153-256 > 33)
    caps = {r: exact_cap(r) for r in RADII}
    u = bound(33, caps)
    check(u == 2748060743418748785683452687)
    h = 2**22
    for n, small, two, same in [
        (254, 741888, 761037, 749593),
        (255, 847207, 866356, 854912),
        (256, 967599, 986748, 975304),
    ]:
        remaining = coupled(n, window_budget(n))
        check(remaining*10**6 < small*B)
        for label, sites, ceiling in [
            ("arbitrary target word", 256*h, two),
            ("same word", 103*h, same),
        ]:
            check(10**6*sites*u <= (ceiling-small)*B)
            print(n, label, "strictly below", ceiling, "millionths of B")
        limit = (10**6-small)*B//(10**6*u)
        check(small*B+10**6*limit*u <= 10**6*B < small*B+10**6*(limit+1)*u)
        print(n, "total allowed symbols", limit)
    check(limit == 1816858737)
    check(3*comb(256, 31) < Fraction(325143, 10**6)*496*B)
    check(741888*B + 10**6*h*u < 741963*B)
    print("Other quadratic templates and one query fibre passed")


if __name__ == "__main__":
    main()
