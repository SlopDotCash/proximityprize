"""Exact puncture bounds at k+1 agreements. See punctured-product-lists.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, isqrt, perm


def transpositions(n):
    """A non-dihedral line through two disjoint pair points has at most three."""
    p = 998244353
    assert all(p % d for d in range(2, 31600)) and 31600**2 > p
    g = pow(3, (p-1)//n, p)
    x = [pow(g, j, p) for j in range(n)]
    assert len(set(x)) == n and x[n//2] == p-1 and pow(g, n, p) == 1
    inv = [0] + [pow(a-1, -1, p) for a in x[1:]]
    best = 0
    # Rotate an unordered first pair to {1,g^j}, choosing its shorter arc.
    for j in range(1, n//2+1):
        slopes = Counter()
        for a, b in combinations((u for u in range(1, n) if u != j), 2):
            h = (a+b-j) % n
            if not h or (j == n//2 and b-a == n//2):
                continue  # inversion or negation
            # Common multiple g^j of the slope in (product, sum).
            slopes[(x[a]+x[b]-1-x[j])*inv[h] % p] += 1
        best = max(best, 1 + max(slopes.values()))
    assert best == 3
    return best


def product_bound(n, k, e):
    m = k+1+e
    if n == 16:
        return max(
            max(Counter(sum(t) % n for t in combinations(A, e)).values())
            for A in combinations(range(n), m)
        )
    missing = n-m
    assert missing > 0
    # Extract a coefficient of the full-domain product divided by
    # the factors on the missing sites, using absolute values.
    numerator = comb(m, e)
    for u in range(1, n.bit_length()):
        h = 1 << u
        numerator += (h//2) * sum(
            comb(n//h, j) * comb(missing-1+e-j*h, missing-1)
            for j in range(e//h+1)
        )
    return min(comb(m, e-1)//e, numerator//n)


def small(n):
    k = n//2
    T = transpositions(n)
    m = k+4
    f = ((m-2)*T + 2*((m-1)//2))//3
    trace = [f]
    pure = []
    for e in range(4, n-k):
        m = k+1+e
        g = product_bound(n, k, e-1)
        pure.append(g)
        f = ((m-1)*f + max(f, g))//e
        trace.append(f)
    P, rem = divmod(comb(n, k+1), n)
    assert rem == 0 and f < P
    if n == 16:
        assert pure == [17, 47, 127, 315] and trace == [13, 43, 121, 303, 694]
    print("n", n, "T", T, "other centres <=", f, "maximum", P)



# Each entry gives (B,C,D,h,j,t) in order of doubling n, starting
# at n=64*d^2. A=floor(n/C). Stop before the uniform range n>=32768.
ROWS = {
    2: [(5, 3, 13, 5, 27, 31), (10, 3, 26, 5, 38, 50),
        (17, 3, 45, 5, 55, 84), (16, 3, 45, 5, 78, 144),
        (26, 3, 74, 5, 111, 254), (36, 3, 104, 5, 160, 461),
        (50, 3, 146, 5, 231, 855)],
    4: [(14, 5, 55, 6, 25, 30), (16, 3, 45, 5, 37, 54),
        (26, 3, 74, 5, 53, 89), (36, 3, 104, 5, 74, 151),
        (50, 3, 146, 5, 105, 264)],
    8: [(26, 6, 131, 6, 24, 29), (36, 3, 104, 6, 40, 58),
        (50, 3, 146, 6, 54, 93)],
    16: [(48, 7, 298, 6, 24, 28)],
}


def second_moment(n, m, h):
    """Expected sum of squares of product counts in a uniform m-subset."""
    disjoint = [1]
    for r in range(1, h+1):
        # Count all ordered pairs of r-sets with equal product by characters.
        total, rem = divmod(sum(
            max(u//2, 1)*comb(n//u, r//u)**2
            for u in (1 << b for b in range(n.bit_length())) if r % u == 0
        ), n)
        assert not rem
        overlaps = sum(disjoint[i]*comb(n-2*i, r-i) for i in range(r))
        assert total >= overlaps
        disjoint.append(total-overlaps)
    return sum(
        disjoint[i]*comb(n-2*i, h-i)*Fraction(comb(m, h+i), comb(n, h+i))
        for i in range(h+1)
    )


def check_moment():
    for n in (4, 8):
        for m in range(2, n+1):
            for h in range(1, m//2+1):
                census = sum(
                    sum(z*z for z in Counter(sum(t) % n for t in combinations(A, h)).values())
                    for A in combinations(range(n), m)
                )
                assert census == comb(n, m)*second_moment(n, m, h)


def sample(n, d, h, t, tail):
    k = n//d
    m = k+1+h
    assert n % d == 0 and k % 2 == 0 and 3 <= h <= m//2 and m <= n
    # Expected maximum excess over uniform, relative to the uniform count.
    v = (n-1)*(n*second_moment(n, m, h)/comb(m, h)**2-1)
    assert v >= 0
    # n times the normalized nonpure bound at t and its slope.
    slope = Fraction(2*n, m*(k+3))
    bound = slope*(t+1) + Fraction(n*(h-3), m*(k+2))
    assert bound < 1
    margin = Fraction(m, n)*(1-bound)-slope*tail
    assert margin > 0 and v < margin**2
    print("n", n, "rate 1/", d, "remaining relative gap >",
          (int(margin*10**8)-isqrt(int(v*10**16))-1), "/ 10^8")


def medium():
    check_moment()
    for d, rows in ROWS.items():
        n = 64*d*d
        for B, C, D, h, j, t in rows:
            A = n//C
            assert 0 < A <= n and A*C <= n and 0 < D <= n
            assert D*(A+D-1) < B*A*C and 7*(A-1+n*(C-1)) <= 43*n
            M = (A-1+n*(C+B-2))//(2*D)
            m = n//d+1+h
            assert 2 <= j <= t+1 and j <= M and 2*j <= m
            moment = (Fraction(3*comb(n, 4)*comb(M, j), comb(M, 2))
                      * Fraction(comb(m, 2*j), comb(n, 2*j)))
            peak = max(t+1, j*t//(j-1))
            sample(n, d, h, t, moment*Fraction(peak-t, comb(peak, j)))
            n *= 2
        assert n == 32768
        # When the dyadic determinant transfers, T=3 holds without a tail.
        for n in (16*d*d, 32*d*d):
            sample(n, d, 7 if d >= 8 else 6, 3, 0)


def large():
    # n = 32768 * l, k = 2048 * l * r, a = l * r^2.
    # Bound the probability of 48*a surviving pairs by the 41*a-th moment.
    mean = Fraction(3 * 32768, 64) * Fraction(2065, 32768)**2
    assert mean**41 * 2**80 < perm(47, 41)
    # For a fixed character use exp(-32 sqrt(l)) and a union bound.
    assert sum(Fraction(32**i, factorial(i)) for i in range(64)) > 4*32768 * 2**28
    # Newton's recursion for normalized coefficients through degree 16.
    assert Fraction(1, 4) + Fraction(45, 2003) < Fraction(1, 3)*(1-Fraction(15, 2048))
    # Final ratio to the pure maximum.
    local = Fraction(96+13, 128)
    bias = Fraction(32768, 3**16)
    tail = 16 * (Fraction(1, 2**20) + Fraction(1, 2**28))
    ratio = 1 - (1-local)/16 + bias + tail
    assert ratio < Fraction(992, 1000)
    print("large dyadic non-product ratio <=", ratio)
    # Lower characteristic via the rectangular bound, B=15, C=5, D=74.
    N = 32768
    assert 74*73 < N//5
    M = Fraction(91*N, 740)
    z = (M * Fraction(2065, N)**2)**39 / perm(52, 39)
    assert 2*z < 1
    tail = Fraction(15, 2432)*N**4/(4*M**2)*z
    ratio = 1 - Fraction(7, 2048) + bias + Fraction(16, 2**28) + tail
    assert ratio < Fraction(999, 1000)
    print("weak characteristic ratio <=", ratio)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    large()
    medium()
    for size in (16, 32, 64, 128, 256):
        small(size)
