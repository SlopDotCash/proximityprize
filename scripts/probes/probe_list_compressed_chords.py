#!/usr/bin/env python3
"""A prescribed product and several locator queries on the 256th roots.

All polynomials use nonnegative rational coefficients through degree 33.
The bounds do not depend on the positions or the values of the queries.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, isqrt

from probe_list_uniform_anchor import BLS, independence, log_interval, square_bound

MAX = 33
ZERO = (F(0),)*(MAX+1)
ONE = (F(1),)+ZERO[1:]
X = (F(0), F(1))+ZERO[2:]


def check(condition):
    if not condition:
        raise ArithmeticError("compressed chord certificate failed")


def moments():
    lo, hi = log_interval(F(2))
    check(hi < F(693148, 10**6))
    check(log_interval(F(BLS))[0] > 64*F(276, 100))
    for step in (1, 2, 4, 8, 16, 32):
        sq = sum(square_bound(min(i*step % 256, -i*step % 256))
                 for i in range(1, 128, 2))/64
        shift = max(abs(step*y/128-F(152, 10000)) for y in (lo, hi))
        bound = sq/F(956, 1000) + shift**2/F(44, 1000)
        check(bound < 3*F(518, 1000)**2)
        print("order", 256//step, "moment at most", -(-bound*10**6//1), "millionths")


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(a, c):
    return tuple(c*x for x in a)


def mul(a, b):
    result = list(ZERO)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:MAX+1-i]):
                if y:
                    result[i+j] += x*y
    return tuple(result)


@lru_cache(None)
def tables():
    """Cores sum over sibling choices. Remainders use coefficient maxima."""
    f = X
    core, rest = [ONE]+[ZERO]*18, [ONE]+[ZERO]*19
    for depth in range(8):
        u = [ONE]
        for j in range(1, MAX+1):
            u.append(scale(mul(u[-1], f), F(1, j)))
        if depth == 6:
            frozen = add(ONE, f)
        elif depth == 7:
            frozen = mul(frozen, tuple(map(sum, zip(*u))))
        else:
            for _ in range(32 >> depth):
                nc, nr = [ZERO]*len(core), [ZERO]*len(rest)
                for k in range(len(core)):
                    for j in range(k+1):
                        val = mul(core[k-j], u[j])
                        nc[k] = add(nc[k], scale(val, 2 if j else 1))
                for k in range(len(rest)):
                    for j in range(k+1):
                        val = mul(rest[k-j], u[j])
                        nr[k] = tuple(map(max, nr[k], val))
                core, rest = nc, nr
        f = add(X, mul(f, f))
    return frozen, core, rest


def group_bound(t, r):
    if r == t:
        return F(1)
    scale = 10**10
    root = isqrt((t-1)*r*scale**2//(t-r))
    h = F(t*scale, scale+root)
    delta = F(276, 100)-F(518, 1000)*h
    return min(((F(176, 100)+F(693148, 10**6)*j)/(delta-F(1, 2**j))
                for j in range(20) if delta > F(1, 2**j)), default=None)


@lru_cache(None)
def representation_bounds():
    frozen, core, rest = tables()
    out = list(ZERO)
    for t in range(MAX+1):
        options = []
        for r in range(max(0, t-19), min(18, t)+1):
            g = group_bound(t, r)
            if g is not None:
                options.append(scale(mul(frozen, mul(core[r], rest[t-r])), g/comb(t, r)))
        check(options)
        out = add(out, tuple(map(min, zip(*options))))
    return out


def binary(m, distance):
    if m < distance:
        return 1
    length = m-(distance % 2 == 0)
    sphere = sum(comb(length, k) for k in range((distance-1)//2+1))
    return 2**length//sphere


def sign_bound(n, sites):
    def singles(m):
        cap = binary(m, sites+2)
        if m >= 4:
            # Taylor majorant averaged over the 256 characters.
            cap = min(cap, 2**m//(2*m) + 2**((m+1)//2))
        return cap

    return max(2**a*singles(n-2*a-e)
               for a in range(n//2+1) for e in (0, 1) if n >= 2*a+e)


def locator(n, sites):
    return int(representation_bounds()[n]*sign_bound(n, sites))


if __name__ == "__main__":
    independence()
    moments()
    for n, j in ((33, 1), (32, 1), (29, 2), (28, 3), (27, 4), (26, 5), (25, 6)):
        print("length", n, "queries", j, "caps by number of distinct sites",
              [locator(n, s) for s in range(j, 2*j)])
    check(locator(27, 4) < 6*10**19)
