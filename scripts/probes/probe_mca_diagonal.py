#!/usr/bin/env python3
"""Check the boundary examples of mca-diagonal.md by evaluating every site."""

from collections import Counter
from math import isqrt

from probe_mu64_unit_lattice import require


def boundary(s, r, d, p, z):
    q = s-2*r+1
    m = (s-1)*d
    n = s*m
    require(q > 1 and r >= 2 and (s-1) % r == 0, "parameters")
    require(p > 1 and all(p % j for j in range(2, isqrt(p)+1)), "prime")
    require(pow(z, n, p) == 1 and
            all(pow(z, j, p) != 1 for j in range(1, n) if n % j == 0), "grid")
    # Expand the geometric series in the physical variable.
    terms = {}
    for j in range((s-1)//r-1):
        i = r*d + s*d*r*j
        terms[i] = 1
        terms[i+s*d] = -1
    require(max(terms) == q*m-(r-1)*d and any(i % m > d for i in terms), "residues")
    discrepancies = Counter()
    x = 1
    for _ in range(n):
        y = pow(x, m, p)
        u = y*pow(x, d, p) % p
        w = pow(y, s-r, p)*(u-1) % p
        value = sum(c*pow(x, i, p) for i, c in terms.items()) % p
        require((value != w) == (u != 1 and pow(u, r, p) == 1), "exact support")
        discrepancies[y] += int(value != w)
        x = x*z % p
    require(len(discrepancies) == s and set(discrepancies.values()) == {(r-1)*d},
            "fiber counts")
    e = sum(discrepancies.values())
    require(e == (r-1)*s*d < r*(m-d), "counterexample at equality")
    print(f"q={q} s={s} m={m} d={d} p={p}   {e} discrepancies < {r*(m-d)}")


if __name__ == "__main__":
    boundary(5, 2, 1, 41, 36)
    boundary(16, 3, 4, 4801, 2404)
    boundary(133, 3, 1, 105337, 51967)
    boundary(133, 3, 2, 105337, 1000)
    require((2**22-1)//132 == 31775, "template threshold")
    require(3*(2**22-3) - 2**22 == 8388599, "outside 133 fibers")
