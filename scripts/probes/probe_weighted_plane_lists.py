"""Check the dimension-24 bound in weighted-plane-lists.md using exact arithmetic."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: probe_weighted_plane_lists.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")


from fractions import Fraction as F
from functools import lru_cache
from itertools import pairwise
from math import ceil, comb, isqrt

n = 2**30
D = n // 2 - 1
N = n - D

prime = 52435875175126190479447740508185965837690552500527637822603658699938581184513
budget = prime >> 128
m = 10**12


def moment(a, t, d):
    # Descending divided differences, with repeated knots handled by derivatives.
    # E[(t-a.U)_+^d], U uniform on standard simplex (sum u_i=1)
    s = len(a) - 1
    b = sorted(map(F, a))
    g = [max(0, t - x) ** (s + d) for x in b]
    for k in range(1, s + 1):
        g = [
            (g[i] - g[i + 1]) / (b[i + k] - b[i])
            if b[i + k] != b[i]
            else comb(s + d, k) * max(0, t - b[i]) ** (s + d - k)
            for i in range(s + 1 - k)
        ]
    return F(g[0], comb(s + d, d))


@lru_cache(None)
def volume(s, w, v):
    """Return P, U_* and R of Section 4, independent of residual degree."""
    assert (w * m).denominator == (v * m).denominator == 1
    assert 0 < max(w * m, v * m, m) < 10**15
    a = [F(0)] + [w / i for i in range(1, s + 1)]
    L = moment(a, v, 1)
    Q = moment(a, v, 2)
    U = v * L - Q / 2
    J = s * (s + 1) // 2
    eps = F(1 + s * (J + s + 1), m)
    beta = [(s + 1) * w / (i * (s + 1 - i)) for i in range(1, s + 1)]
    R = (
        1
        + sum(moment(beta[:i] + [F(0)] * (s + 1 - i), F(1), 2) for i in range(1, s + 1))
    ) / (2 * (s + 1))
    R = (R + eps) * (1 + F(J, m * w)) ** s
    return L, U, R


# dimension, E breakpoint, W/m in tenths, V/m in hundredths
params = [
    (5, 403500, 44, 1338),
    (6, 525200, 48, 1200),
    (7, 636600, 53, 1098),
    (8, 739800, 57, 1019),
    (9, 836100, 61, 956),
    (10, 926500, 65, 904),
    (11, 1011900, 69, 860),
    (12, 1092900, 73, 823),
    (13, 1170000, 76, 791),
    (14, 1243700, 80, 762),
    (15, 1314200, 84, 738),
    (16, 1381900, 87, 715),
    (17, 1447100, 90, 695),
    (18, 1509900, 94, 677),
    (19, 1570600, 97, 660),
    (20, 1629200, 101, 646),
    (21, 1686100, 104, 632),
    (22, 1741200, 107, 619),
    (23, 1794700, 110, 607),
    (24, 1846700, 113, 596),
]


def verify(agreements, initial_cuts, shift, expected):
    """Check one agreement threshold and its dimension-dependent breakpoints."""
    gap = agreements - D
    print("agreements", agreements)
    assert len(initial_cuts) == 4

    def incidence(E):
        return F(N + E, gap + E)

    def jet(s, w, v, E):
        L, U, R = volume(s, w, v)
        slack = (gap + E) * L - E * U - (N + E) * R
        assert U + R > L > 0
        assert slack > 0
        return v * (gap + s) * L / slack

    def johnson(E):
        return F((N + E) * gap, gap**2 - (N - 2 * gap) * E)

    cap = [F(1)]
    for E in initial_cuts:
        assert johnson(E) > 0
        p = incidence(E)
        cap.append(max(johnson(E), p * cap[-1]))

    def short(i, E):
        k, _, w, v = params[i - 5]
        assert k == i
        return jet(i - 1, F(w, 10), F(v, 100), E)

    # New weighted plane argument. See weighted-plane-lists.md, Section 2. No floating point.
    assert 42 * gap <= N < 43 * gap and prime > 10**15
    assert budget == 154095187621958656428822154526901524485

    def plane(a, b):
        """Bound a plane for every residual degree between a and b inclusive."""
        # Each affine line contains at most 42 listed messages.
        # The ordinary plane incidence bound and shortened Johnson.
        best = int(42 * incidence(a))
        if gap**2 > (N - 2 * gap) * b:
            best = min(best, int(johnson(b)))
        if not 280000 <= a < 1300000:
            return best
        for q in range(2, 13):
            for e in range(1, 21):
                c = q * (2 * e + q + 1) // 2
                # total cost <= ((N+a)/a)*c + e+q
                T = (N + a) * c + a * (e + q)
                d = max(43, (isqrt(1 + 8 * T // (a * (e + 1))) - 1) // 2)
                assert (d + 1) * (d + 2) * (e + 1) * a > 2 * T and d < 10**15
                # exponent x = s*(q*r-d), s=6*(q-1)/(3*(2*e+q+1)+2*(q-1))
                X = 6 * (q - 1) * (q * (gap + b) - b * d)
                if X <= 0:
                    continue
                Y = b * (3 * (2 * e + q + 1) + 2 * (q - 1))
                U = ((N + a) * (e + 1) + a * d * (d - 1)) * b
                V = a * (gap + b)
                if U >= best * V:
                    continue
                # Z/W=sum_{j=0}^8 x^j/j!, so exp(-x)<=W/Z.
                Z = W = 1
                for j in range(8, 0, -1):
                    W *= Y * j
                    Z = W + X * Z
                assert Z > W
                best = min(best, (U * Z) // (V * (Z - W)))
        return best

    bins = [(a, a + 999) for a in range(0, 2000000, 1000)] + [(2000000, D)]
    assert bins[0][0] == 0 and bins[-1][1] == D
    assert all(b + 1 == a1 for (_, b), (a1, _) in pairwise(bins))
    flat = [plane(a, b) for a, b in bins]
    print(
        "plane examples", [(a, flat[a // 1000]) for a in range(300000, 1300001, 100000)]
    )

    def report(i):
        j = max(range(len(flat)), key=flat.__getitem__)
        print(i, bins[j], flat[j])

    report(2)
    general = [cap[4]] * len(bins)
    scale = 10**9
    for i in range(3, 25):
        if i >= 5:
            k, cut, _, _ = params[i - 5]
            cut -= shift
            assert k == i and short(i, cut) < incidence(cut)
        # Before overwriting each cell, include the old value in the prefix maximum.
        maximum = 0
        for j, (a, b) in enumerate(bins):
            maximum = max(maximum, flat[j])
            if i >= 5:
                price = short(i, b) if b < cut else incidence(cut)
                general[j] *= F(ceil(price * scale), scale)
            upper = cap[i] if i < 5 else general[j]
            flat[j] = min(maximum * (N + a) // (gap + a), int(upper))
        report(i)
    print("budget", budget)
    print("millionths of budget, rounded up", -((-max(flat) * 10**6) // budget))
    assert max(flat) == expected < budget


if __name__ == "__main__":
    verify(
        549453955,
        (0, 298000, 309000, 309200),
        0,
        148815787457018955485214305235063633049,
    )
    verify(
        549441955,
        (0, 298000, 307000, 308000),
        3000,
        152255763142679648965701991456426719175,
    )
