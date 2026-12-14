"""Signed terminal comparisons and tilted ranks for tilted-sixteenth.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: tilted_sixteenth.py")


from fractions import Fraction
from functools import cache
from itertools import pairwise, product
from math import comb, lcm
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import hermite_sixteenth as hs
else:
    import hermite_sixteenth as hs

dual, stopped, tc = hs.dual, hs.stopped, hs.stopped.tc
K, D, N, A = hs.K, hs.D, hs.N, 204297453
GAMMA = A - D + 4
# w, mu interval, unscaled cap X, shift
ROWS = (
    (28, 8, 18, 25207831, 7516062),
    (28, 19, 19, 25207831, 7512462),
    (28, 20, 20, 25100462, 7511760),
    (28, 21, 21, 24957790, 7511152),
    (28, 22, 28, 24759728, 7510680),
    (27, 8, 27, 25400000, 848000),
)
TILTS = ((12593438928, 7511182), (12587471064, 7511135), (12581361576, 7511087))


def differences(vals):
    while vals:
        yield vals[0]
        vals = [b - a for a, b in pairwise(vals)]


def prefix_table():
    """Newton coefficients by parity for 1,z,z²,l,zl on l+j+2a=z <= limit."""
    rows = [[1, 0, 0, 0, 0] for _ in range(12)]
    for step, t in ((1, 1), (1, 0), (2, 0)):
        for k in range(step, len(rows)):
            n, u, v, y, z = rows[k - step]
            inc = (
                n,
                u + step * n,
                v + 2 * step * u + step**2 * n,
                y + t * n,
                z + step * y + t * u + step * t * n,
            )
            rows[k] = [b + q for b, q in zip(rows[k], inc, strict=True)]
    return [
        [list(differences(col)) for col in zip(*rows[i::2], strict=True)]
        for i in range(2)
    ]


PREFIX = prefix_table()


def charge(m, C):
    e = min(C, m // 5)
    cost = (e + 1) * m - 5 * e * (e + 1) // 2
    if C < m // 5:
        last = (m - C) // 4
        cost += (last - C) * (m - C - 2 * (C + 1 + last))
    return cost


def omitted(m, v, W, c, h, B):
    """Moments Z,P,U and rank removed by hx+r <= B."""
    assert v >= W + m and h >= 1 and 5 * (2 * ((B - c) // h + 1) - W) >= 4 * m
    cap = h * W - B - 1
    step = lcm(4, 2 * h)
    end = max(0, min(c, cap // (3 * h - 1)) + 1)

    def term(r):
        k, i = divmod((cap - (3 * h - 1) * r) // h, 2)
        coeff = [comb(k, j) for j in range(6)]
        n, u, z, y, t = (
            sum(a * b for a, b in zip(col, coeff, strict=True)) for col in PREFIX[i]
        )
        x = W - 3 * r
        count = (v + 1 - x) * n + u
        moment = ((v * (v + 1) - x * (x - 1)) * n + (2 * x - 1) * u - z) // 2
        wt = W * count - (v + 1 - x) * y - t
        return count, moment, wt, n * charge(m, c - r)

    out = [0] * 4
    for lo, hi in pairwise(sorted({0, end, min(end, max(0, c - m // 5 + 1))})):
        for i in range(lo, min(hi, lo + step)):
            n = (hi - i - 1) // step + 1
            vals = [term(i + step * j) for j in range(min(6, n))]
            for j, col in enumerate(zip(*vals, strict=True)):
                out[j] += sum(
                    comb(n, k + 1) * a for k, a in enumerate(differences(col))
                )
    return tuple(out)


def cone_check(m, v, W, c, B):
    b, i, j, a, r, u = (tc.LinearForm(e + (0,)) for e in tc.I)
    p = i + 2 * j + 3 * a + 4 * r
    x = i + j + a + r
    t = b + x
    box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, v)]

    def count(extra):
        return tc.count(box, [p - W, B + 1 - 14 * x - r, *extra], k=100003)

    moments = [count([t - v, u - expr]) for expr in (1, t, p)]
    cost = count([b + r - c, u + 5 * b - m]) + count(
        [c + 1 - r - b, u + 4 * b + c - r - m]
    )
    assert (*moments, cost) == omitted(m, v, W, c, 14, B)


@cache
def moments(v, W, c, X=None):
    cuts = () if X is None else ((0, 1, X),)
    return stopped.dimensions(SimpleNamespace(v=v, W=W, c=c), cuts)


@cache
def data(m, v, W, c, B, tilt):
    assert v >= W + m and 0 < 4 * c <= W
    full = stopped.rank(m, W, m + W, c, W)
    if tilt:
        base = (*moments(v, W, c), full)
        return tuple(
            a - b for a, b in zip(base, omitted(m, v, W, c, 14, B), strict=True)
        )
    return (*moments(v, W, c, B), full - dual.corner(m, (W, c, B)))


def compare(d, w, mu, B, alpha, tau=None, check=False):
    s, W, c, anchor = (
        (36, 28757872, 4245512, 18) if w == 28 else (4, 29740000, 4346000, 20)
    )
    W, c = W * s, c * s
    tilt = tau is not None
    eta = 14 * mu + tau if tilt else mu
    b = 19957000 * s + anchor * alpha
    L = b * A - alpha * (d * D - w + GAMMA)
    v = L // D
    assert (alpha + 1) * (d + w) < b < 24500000 * s and b + W + d <= v <= hs.MAX_V
    assert max(b * A + W, 10 * K * v, hs.ELL * (10 * v + 58 * W)) < hs.old.budget
    level = (hs.MAX_V + d - 2) // (d - 1)
    assert W <= level * (w - 3) and level < K - 2600

    def support(g, j):
        return b - (alpha + j) * g, v - d * j, W - w * j, c - 4 * j, B - eta * j

    z, p, u, _ = data(*support(0, 0), tilt)
    y, r, t, _ = data(*support(0, 1), tilt)
    slope = y - alpha * (z - y)
    # Lift to H=L(0)+e. Widths attain the displayed lower bounds at e=0.
    assert L >= D * v and L - (d * D - w) >= D * (v - d)
    assert slope == z - (alpha + 1) * (z - y)
    den = (b - alpha) * (z - y)
    assert slope > 0 and den > 0
    cost, g = max(
        (N * (data(*support(i, 0), tilt)[3] - data(*support(i, 1), tilt)[3]), i)
        for i in range(d + w + 1)
    )
    if check:
        for j in (0, 1):
            m, vj, wj, cj, x = support(g, j)
            if tilt:
                cone_check(m, vj, wj, cj, x)
            else:
                assert (
                    data(m, vj, wj, cj, x, False)[3]
                    == tc.rank(m, wj, vj, cj, ((0, 1, x),))[2]
                )
    margin = L * (z - y) - D * (p - r) + u - t + (d * D - w) * y - cost
    return Fraction(margin, den), g, Fraction(D * slope, den)


def terminal():
    results = {}
    for w, lo, hi, X, alpha in ROWS:
        first = dual.PROFILES[w][0]
        for mu in range(lo, hi + 1):
            for d in (first, first + 1):
                key = d, w, mu
                assert key not in results
                result = compare(
                    d,
                    w,
                    mu,
                    X * (36 if w == 28 else 4),
                    alpha,
                    check=d == first and mu == lo,
                )
                if key == (53, 28, 21):
                    assert result[0] < 0
                    print("rectangular control", result)
                    continue
                assert result[0] > 0
                results[key] = result
        print("checked", w, lo, hi, flush=True)
    assert 21 + 3 * 2 <= 28 < 21 + 3 * 3 and 14 * 20 + 4 < 14 * 21
    assert len(results) == 81
    print("minimum rectangular", min((val, key) for key, val in results.items()))
    cases = []
    for tau, (B, alpha) in enumerate(TILTS):
        result = compare(53, 28, 21, B, alpha, tau, True)
        assert result[0] > 0 and result[1] == 18
        cases.append(result)
        print("tilted", tau, result, flush=True)
    assert min(cases) == cases[0] and cases[0][0] < 1
    results[53, 28, 21] = min(cases)
    assert set(results) == {
        (d, w, mu) for d, w, q in dual.SHIFTS for mu in range(8, w + 1) if q == 4
    }


def direct(m, W, c, h, B):
    """Sparse elimination over a small field, with v=W+m."""
    prime = 1000003
    groups = {}
    loss = 0
    for r, a, j in product(range(c + 1), range(W // 3 + 1), range(W // 2 + 1)):
        for i in range(W - 4 * r - 3 * a - 2 * j + 1):
            x = i + j + a + r
            p = i + 2 * j + 3 * a + 4 * r
            if h * x + r > B:
                loss += sum(max(m - 4 * l - min(l, c - r), 0) for l in range(m))
                continue
            terms = []
            for u, l, z, q in product(*(range(min(t + 1, m)) for t in (i, j, a, r))):
                if u + l + z + q < m:
                    terms.append(
                        (
                            u + l + z + q,
                            (u + j - l, l + a - z, z + r - q, q),
                            comb(i, u) * comb(j, l) * comb(a, z) * comb(r, q),
                        )
                    )
            for b in range(m):
                for s in range(m - b):
                    row = {e: k % prime for t, e, k in terms if t + b + s < m}
                    group = groups.setdefault((b + x, p - s), {})
                    while row:
                        key = min(row)
                        if key not in group:
                            inv = pow(row[key], -1, prime)
                            group[key] = {y: k * inv % prime for y, k in row.items()}
                            break
                        factor = row[key]
                        for y, k in group[key].items():
                            val = (row.get(y, 0) - factor * k) % prime
                            if val:
                                row[y] = val
                            else:
                                row.pop(y, None)
    return sum(map(len, groups.values())), loss


def small_tests():
    for m, W, c, h, B in [
        (4, 12, 2, 2, 17),
        (4, 12, 3, 3, 26),
        (5, 15, 3, 4, 44),
        (6, 16, 3, 4, 44),
        (5, 16, 3, 14, 154),
        (6, 18, 4, 14, 182),
    ]:
        actual, loss = direct(m, W, c, h, B)
        assert loss == omitted(m, m + W, W, c, h, B)[3]
        assert actual + loss == tc.rank(m, W, m + W, c)[2]
    assert direct(6, 5, 1, 2, 5) == (175, 49) and tc.rank(6, 5, 11, 1)[2] == 240


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    small_tests()
    assert (N, K, D) == (2**30, 2**26, K - 1)
    assert 10000 < K < A < N and 6 * A >= N and 8 * (A - K) >= N and 0 < A - D < N // 4
    assert 8**3 + 8**2 + 8 - 3 <= 600 and 4096 * 10**44 < 2**250
    for m, W, v, c, *_ in (hs.PRIMARY, hs.old.EARLY, dual.MIDDLE, hs.LATE):
        assert 0 < 4 * c <= W <= v < K - 2600
        assert max(m * A + W, 10 * K * v, hs.ELL * (10 * v + 58 * W)) < hs.old.budget
    assert 2 * hs.PRIMARY[2] < K - 2600
    with patch.multiple(hs, A=A, GAMMA=GAMMA):
        hs.primary()
        cells = hs.deletions()
    with (
        patch.multiple(dual, A=A, LATE=hs.LATE, V=hs.MAX_V),
        patch.multiple(hs.old, PRIMARY=hs.PRIMARY, ELL=hs.ELL),
    ):
        dual.population(cells)
    terminal()
    print("agreements, safe errors, first failure floor", A, N - A, N - A + 1)


if __name__ == "__main__":
    replay()
