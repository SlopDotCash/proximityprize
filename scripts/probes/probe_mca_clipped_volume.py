"""Three rounds for half-rate Grand MCA, with a clipped volume bound.

See mca-clipped-volume.md. All polynomials, integration and comparisons
use exact arithmetic. Run with python3 -B and assertions enabled.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, pairwise, product
from math import comb

if not __debug__:
    raise RuntimeError("enable assertions")

n = 2**30
k = n // 2
D = k - 1
p = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = p // 2**128
A = 731806506
g = A - D


def sum_poly(f, N, deg=4):
    if N <= 0:
        return 0
    row = [f(i) for i in range(min(N, deg + 1))]
    val = 0
    for i in range(len(row)):
        val += comb(N, i + 1) * row[0]
        row = [y - x for x, y in pairwise(row)]
    return val


def tri(x):
    return x * (x + 1) // 2


def uniform(T, *, positive=True, A=A):
    """Strict source minus n times the local image bound, with the tilt."""
    m, W, L, H = T
    V = (m * A - 1) // D
    Y = m + W - V
    assert (
        H > V
        and V - 2 * Y >= W
        and 0 < 2 * Y <= L
        and 2 * L < W
        and 2 * W < m
        and max(H, m * A) < p
    )

    def wt(t):
        return (m * A - D * t) * (H + 1 - t)

    def layer(j):
        U = W - 2 * j
        return sum_poly(lambda b: (b + 1) * wt(j + b), U + 1, 3) + (U + 1) * sum_poly(
            lambda b: wt(W - j + 1 + b), V - W + j, 2
        )

    S = sum_poly(layer, L + 1) - sum_poly(
        lambda b: tri(Y - b) * (wt(V - 2 * b) + wt(V - 2 * b - 1)), Y
    )

    # subtract all gain levels -- rectangles in (s,i)
    def cost(j):
        U, f = W - 2 * j, L - j
        base = (U + 1) * (2 * H + 2 - W) * tri(m) // 2 - (U + 1) * (m**3 - m) // 6

        def saving(d, b):
            return (m + 1 - d - b) * (U + 1 - b) * (2 * H + 2 - W - m + d) // 2

        return (
            base
            - sum_poly(lambda a: saving(2 * a + 1, a + 1) + saving(2 * a + 2, a + 1), f, 3)
            - sum_poly(lambda a: saving(2 * f + 1 + a, f + 1 + a), W - 2 * L, 3)
        )

    R = sum_poly(cost, L + 1)

    # high layers, direct sum in z=m+W-t
    def psi(z):
        b = (z + 2) // 3
        return z * b - 3 * tri(b - 1)

    def prefix(z):
        # sum over d>=0 tri(z-3d) while z>3d
        b = (z + 2) // 3
        return b * tri(z) + 3 * tri(b - 1) * (b - 1 - z)

    def adjust(z, clip):
        a = (3 * Y - z + 1) // 2
        loss = prefix(z)
        if clip:
            loss -= prefix(z - a) + a * psi(z - a)
        return (H + 1 - m - W + z) * loss

    for lo, hi, st, clip in [(1, Y - 1, 3, False), (Y, 3 * Y - 1, 6, True)]:
        for j in range(lo, lo + st):
            R -= sum_poly(
                lambda b, j=j, st=st, clip=clip: adjust(j + st * b, clip), 1 + (hi - j) // st
            )
    if positive:
        assert S > n * R > 0
    return (H, V, W, L), S - n * R


def points(h, v, w, l):
    """Unclipped population in the early removal tests."""
    # exact unrestricted residual lattice points using the sum over i of the tail in t
    v = min(h, v)
    end = min(l, v, w // 2) + 1
    mid = max(0, min(end, w - v + 1))

    def row(j, i):
        return (
            (i + 1) * ((v - j + 1) * (h + 1 - v) + tri(v - j))
            - (h + 1 - j) * tri(i)
            + i * (i + 1) * (i - 1) // 6
        )

    return sum_poly(lambda j: row(j, v - j), mid, 3) + sum_poly(
        lambda j: row(j + mid, w - 2 * (j + mid)), end - mid, 3
    )


def corners(P, S, *, g=g):
    def debit(h, v, w, a):
        amount = g * sum(
            points(*(u - i * x for u, x in zip(P, (h, v, w, a))))
            for i in range(1, min(P[0] // h, P[1] // v, P[2] // w, P[3] // a) + 1)
        )
        assert amount < S
        return amount

    print(
        "early debit",
        [
            debit(*r)
            for r in [(162001, 1, 2, 1), (461, 461, 2, 1), (62, 62, 124, 1), (61, 61, 122, 61)]
        ],
    )
    for small in (True, False):
        costs = []
        for w in range(2, 124):
            h = 246000000000 // (3 * (w + 1) ** 3 if small else 48 * 460 * w) + 1
            if h <= 162000:
                costs.append(debit(h, (w + 1) // 2, w, 1))
        print("special", len(costs), max(costs))


def P(h, v, w, a):
    return 12 * a * (w - a) * (h * (2 * v - w) - v**2) + w**4 - (w - a) ** 4 - a**4


# Extract coefficient of L^3 G J in 5*b*P at r=b*t and integrate t on [0,1].
# Ordinary monomial dictionary over h,v,w,a,L,G,J,t. Keep only multidegrees <=(3,1,1).
class Poly(dict):
    """Sparse polynomials truncated only in the three polarization variables."""

    def __add__(self, x):
        ans = Poly(self)
        for k, r in x.items():
            ans[k] = ans.get(k, 0) + r
        return ans

    def __sub__(self, x):
        return self + (-1) * x

    def __rmul__(self, x):
        return Poly({k: x * r for k, r in self.items()})

    def __mul__(self, x):
        ans = defaultdict(int)
        for a, r in self.items():
            for b, s in x.items():
                if a[4] + b[4] <= 3 and a[5] + b[5] <= 1 and a[6] + b[6] <= 1:
                    ans[tuple(i + j for i, j in zip(a, b))] += r * s
        return Poly(ans)

    def __pow__(self, p):
        if p == 1:
            return self
        return (self * self) ** (p // 2) if p % 2 == 0 else self * (self ** (p - 1))


def mixed(erased):
    h, v, w, a, L, G, J, t = [Poly({tuple(int(i == j) for i in range(8)): 1}) for j in range(8)]
    b = L + J
    u = L + G + J
    z = b * t
    H, V, W = h * u - L - z, v * u - L - z, w * u - L + J - 3 * z
    E = Q(1, 2) * W if erased else a * u + J - 2 * z
    ans = defaultdict(int)
    for key, r in (b * P(H, V, W, E)).items():
        if key[4:7] == (3, 1, 1):
            ans[key[:4]] += Q(8 * r, key[7] + 1)  # C coefficient times 32
    assert all(q.denominator == 1 and i + j <= 2 and i <= 1 for (i, j, _, _), q in ans.items() if q)
    return {k: int(q) for k, q in ans.items() if q}


def supporting_plane(P0, S, *, g=g):
    """Find the least tested integer slope covering all remaining cap chambers."""
    U = tuple(x + y for x, y in zip(P0, (4, 5, 3, 1)))
    vol = P(*U)
    K = 4 * vol

    def shifted(i, d):
        return P(*(x + (d if i == j else 0) for j, x in enumerate(U)))

    grad = [
        (8 * (shifted(i, 1) - shifted(i, -1)) - shifted(i, 2) + shifted(i, -2)) // 12
        for i in range(4)
    ]
    assert min(grad) > 0 and sum(x * y for x, y in zip(grad, U)) == K

    def gap(s):
        end = (K - 1) // s
        return (24 * S) * K**4 - g * vol * sum_poly(lambda i: (K - (i + 1) * s) ** 4, end)

    lo, hi = 1, K
    while hi - lo > 1:
        q = (lo + hi) // 2
        if gap(q) > 0:
            hi = q
        else:
            lo = q
    assert (24 * S) * K**4 > g * vol * sum((K - i * hi) ** 4 for i in range(1, (K - 1) // hi + 1))
    print("slope", hi, "last", (K - 1) // hi)
    return (hi * D - grad[1] * g, *(z * D for z in grad))


def scan(budget, slopes):
    """Find the smallest height escaping the graph and largest escaping each plane."""
    limit = int(128 * budget)
    coef = [mixed(False), mixed(True)]
    out = [[] for _ in slopes]
    total = 0
    for w in range(4, 124):
        for a in range(2, w // 2 + 1):
            b = defaultdict(int)
            for (i, j, d, e), q in coef[w == 2 * a].items():
                b[i, j] += q * w**d * a**e
            b0, b1, b2, c0, c1 = [b[t] for t in ((0, 0), (0, 1), (0, 2), (1, 0), (1, 1))]
            for v in range(w + 2, 461):
                total += 1
                den = c0 + c1 * v
                assert den > 0
                h = max(v, 1 + (limit - b0 - v * (b1 + b2 * v)) // den)
                if h > 162000:
                    continue
                for m, (T, x, y, z, r) in enumerate(slopes):
                    gap = T - y * v - w * z - a * r - x * h
                    if gap > 0:
                        out[m].append(
                            (h, min(162000, h + (gap - 1) // x), v, w, a, (D * gap + y - 1) // y)
                        )
    assert total == 1375550
    for cases in out:
        print("unresolved", len(cases), [(min(row), max(row)) for row in zip(*cases)])
    return out


base = (1100, 498, 238, 550000)
early = (8000, 3650, 1740, 3240000)
middle = (100000, 45618, 21744, 41600000)
late = (8000000, 3649477, 1739520, 3328000000)
P0 = (550000, 1499, 499, 239)
P1 = (162000, 460, 124, 61)
P2 = (75000, 235, 77, 38)


def charges(profiles, pay, *, A=A):
    h, v, w, _ = P0
    d1 = 3 * w * (h * (2 * v - w) - v * v) + w**3
    d0 = 2 * h * v - v * v
    u = Q(2 * k * n, A)
    d = P(*P0) + d1
    for C, (R, _) in zip(pay, profiles[1:]):
        mult = max((y + x - 1) // x for x, y in zip(C, R))
        assert C[0] > C[1] > C[2] > 2 * C[3] > 0
        for needed in (R, profiles[1][0]):
            assert all(mult * x >= y for x, y in zip(C, needed, strict=True))
        print("charge", C, P(*C), mult)
        d += mult * P(*C)
    E = 4 * h + d * (u * u + u + 1) + d0 * (u + 1)
    cap = (B - E) / (4 * k**3)
    print("allowance floor", int(cap))
    assert cap > 246000000000 and n - A + 1 <= k
    return cap


def polyvolume(H, V, W, L, F):
    """24 times the clipped volume. Inputs are multiples of six."""
    assert all(c % 6 == 0 for c in (H, V, W, L, F))
    if min(H, V, W, L, F) <= 0:
        return 0
    V = min(V, H)
    end = min(V, W, F // 3)
    cuts = sorted({max(0, min(end, a)) for a in (0, end, W // 2, L, W - L, (F - V) // 2)})
    # Area for fixed x: j from 0..min(x,W-x,L); t from x to T=min(F-2x,V); c from 0..H-t
    # integrand 12*length*((H-x)^2-(H-T)^2); integrate by Simpson on cubic
    total = 0
    for lo, hi in pairwise(cuts):

        def p(x):
            top = min(2 * V, 2 * F - 2 * x)
            return min(x, 2 * W - x, 2 * L) * ((2 * H - x) ** 2 - (2 * H - top) ** 2)

        total += (hi - lo) * (p(2 * lo) + 4 * p(lo + hi) + p(2 * hi))
    assert total % 4 == 0
    return total // 4


def volsum(C, h, v, w, a, *, replay=False, A=A, mu=None):
    """Sum at the minimal possible five degrees for this triple."""
    H, V, W, L = C
    if mu is None:
        mu = v
    assert v <= mu <= v + 2 * w
    m = late[0]
    F = 3 * V - 2 * m
    z = 6 * D

    def row(i):
        return (
            (H + 4 - i * h) * z,
            (V + 4 - i * v) * z - (i - 1) * (A - D) * 6,
            (W + 3 - i * w) * z,
            (L + 1 - i * a) * z,
            (F + 7 - i * mu) * z,
        )

    def knots(i):
        H, V, W, L, F = row(i)
        return [0, H, W, L, V, F, W // 2, W - L, F // 3, (F - V) // 2, (F - H) // 2]

    def sample(i):
        return polyvolume(*row(i))

    end = 1 + min(H // h, V // v, W // w, L // a)
    # Only a crossing of affine knots can change the polynomial piece.
    # The values from both sides agree at a tie.
    cuts = {1, end}
    for (x, r), (y, s) in combinations(zip(knots(0), knots(1), strict=True), 2):
        if x - y != r - s:
            d = 1 + (x - y) // (x - y - r + s)
            if 1 < d < end:
                cuts.add(d)
    total = 0
    for lo, hi in pairwise(sorted(cuts)):
        total += sum_poly(lambda j, lo=lo: sample(lo + j), hi - lo)
    if replay:
        assert total == sum(sample(i) for i in range(1, end))
    den = 24 * z**4
    return (total * (A - D) + den - 1) // den


def controls():
    for h, v, w, a in product(range(9), range(8), range(9), range(5)):
        brute = sum(
            h + 1 - t
            for t in range(min(h, v) + 1)
            for j in range(min(a, t, w // 2) + 1)
            for i in range(min(w - 2 * j, t - j) + 1)
        )
        assert brute == points(h, v, w, a)
    for H, V, W, L in (P0, P1, P2, (40, 29, 20, 10)):
        assert polyvolume(6 * H, 6 * V, 6 * W, 6 * L, 6 * (V + 2 * W)) == 6**4 * P(H, V, W, L)
    for m in range(35, 85):
        W = m * 45 // 100
        L = (W - 1) // 2
        H = 4 * m
        V = (m * A - 1) // D
        F = 3 * V - 2 * m
        S = R = 0
        for t in range(V + 1):
            q = min(t, (F - t) // 2)
            for j in range(min(q, L) + 1):
                for i in range(min(q - j, W - 2 * j) + 1):
                    y = min(q - j, W - 2 * j) - i
                    gain = min(2 * y, y + L - j, W - 2 * j)
                    S += (H + 1 - t) * (m * A - D * t)
                    R += (H + 1 - t) * max(0, m - t + i + j - gain)
        assert uniform((m, W, L, H), positive=False)[1] == S - n * R


def main():
    controls()
    profiles = [uniform(t) for t in (base, early, middle, late)]
    print("profiles", profiles)
    assert profiles[0][0] == (550000, 1499, 498, 238)
    corners(*profiles[1])
    cap = charges(profiles, [P0, P1, P2])
    mid, tail = scan(cap, [supporting_plane(*profiles[2]), supporting_plane(*profiles[3])])
    assert all(H <= 75000 and v <= 235 and w <= 76 and a <= 37 for _, H, v, w, a, _ in mid)
    C, S = profiles[-1]
    worst = max((volsum(C, h, v, w, a), h, v, w, a) for h, _, v, w, a, _ in tail)
    print("largest residual charge", worst, "surplus remaining", S - worst[0])
    assert worst[0] < S
    # Rebuild the closest comparison without summation by differences.
    assert worst[0] == volsum(C, *worst[1:], replay=True)
    print("PASS", n - A + 1)


if __name__ == "__main__":
    main()
