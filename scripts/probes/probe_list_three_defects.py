"""Check the three-label prices by rational arithmetic and test every
nonzero choice of the four coefficients on a small projective plane.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

from probe_list_uniform_anchor import (
    BUDGET as B, MOMENT, PRICE, RADII, bound, exact_cap, sqrt_hi, sqrt_lo,
)


def check(ok):
    if not ok:
        raise AssertionError("three-defect check failed")


def anchor(size, caps):
    def price(n):
        r = 16 if n >= 26 else 15 if n >= 23 else 14 if n >= 20 else 13
        c = n-r
        check(17 <= n <= 29)
        g = n*sqrt_hi(MOMENT/3)/(1+sqrt_lo(F(c*(n-1), r)))
        theta = (PRICE-g-F(4607, 10**6))/(PRICE+F(1595, 1000))
        check(theta > 0)
        return comb(240, c)*caps[r]//(comb(n, r)*theta)

    total = 0
    for e in range(16):
        n = size-e
        if n < 17:
            count = price(17)*comb(240, 17-n)//comb(240-n, 17-n)
        else:
            count = price(n)
        total += comb(15, e)*count
    print("U", size, "<=", total)
    return total


def prices():
    caps = {r: exact_cap(r) for r in RADII}
    u32, u33 = (bound(k, caps) for k in (32, 33))
    u28, u29 = 427*10**21, 257*10**22
    check(anchor(28, caps) < u28 and anchor(29, caps) < u29)
    for d in range(113):
        check(d*(d-1)*(d-5)-210*d+1650 == (d-10)*(d-11)*(d+15) >= 0)

    for m, maximum in [(256, 8), (254, 13)]:
        for d in range(maximum+2):
            n = m-d
            choices = comb(n, 2)
            one = 256*d*u32
            two = comb(d, 2)*F(6*comb(n, 29)+256*choices**2*u29, 1350)
            three = comb(d, 3)*F(1650*comb(n, 28)+256*choices**3*u28, 91350)
            rest = sum(F(comb(d, j)*comb(n, 32-j), 33-j) for j in range(4, d+1))
            dirty = (one+two+three+rest)/B if d else F(0)
            physical = dirty+F(986748 if n == 256 else 866356 if n == 255 else 761037, 10**6)
            scalar = dirty+F(2**22*u33, B)
            many = dirty+F(2**30*u33, B)
            if d <= maximum:
                if m == 256:
                    check(physical < F(998157, 10**6))
                else:
                    check(scalar < F(872892, 10**6) and many < F(891965, 10**6))
            else:
                check((physical if m == 256 else scalar) > 1)
            print(m, d, "upper prices per million, rounded up",
                  *(-(-x*10**6//1) for x in (dirty, physical, scalar, many)))


def plane():
    p = 17
    a, b, c = 1, 2, 3

    def inv(x):
        return pow(x, -1, p)

    entries = []
    for i, j in combinations(range(4, p), 2):
        z = [inv((q-i)*(q-j)) for q in (a, b, c)]
        u, v, w = z
        direction = v*inv(u) % p, w*inv(u) % p
        entries.append((inv(i*j), u, v, w, direction))
    check(len({row[-1] for row in entries}) == len(entries) == 78)
    sizes = Counter()
    maximum = 0
    for A, U, V in product(range(1, p), repeat=3):
        groups = defaultdict(list)
        for it, u, v, w, direction in entries:
            W = (1-A*it-U*u-V*v)*inv(w) % p
            if W:
                groups[W].append(direction)
        for W in range(1, p):
            rows = groups[W]
            sizes[len(rows)] += 1
            for x, y in rows:
                rays = Counter(None if z == x else (t-y)*inv(z-x) % p
                               for z, t in rows if (z, t) != (x, y))
                maximum = max(maximum, 1+max(rays.values(), default=0))
    check(sum(sizes.values()) == 16**4 and maximum == 5)
    witness = {(4, 12), (5, 14), (5, 16), (6, 8), (14, 16)}
    for i, j in witness:
        u, v, w = (inv((q-i)*(q-j)) for q in (a, b, c))
        check((1-inv(i*j)-u-13*v-16*w) % p == 0)
        check((w-4*v-5*u) % p == 0)
    print("F17 checks:", sum(sizes.values()), "maximum collinear:", maximum)


if __name__ == "__main__":
    prices()
    plane()
