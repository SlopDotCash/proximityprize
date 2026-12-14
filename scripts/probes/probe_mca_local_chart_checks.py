"""Independent low-rank sums and rational comparison. Python 3.10+, -B, assertions on."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: probe_mca_local_chart_checks.py")


from fractions import Fraction as Q
from functools import cache
from itertools import accumulate

import probe_mca_separant_checks as fast

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
n = 2**30
D = n // 2 - 1
A = 731270000
m = 4000


def tri(x):
    return x * (x + 1) // 2


def sq(x):
    return x * (x + 1) * (2 * x + 1) // 6


@cache
def moments(p, strip=False):
    h, v, w, l, X = p
    assert h >= v > w
    N = T = 0
    for x in range(w + 1):
        last = min(w - 1 if strip else v, v + 2 * (X - x))
        count = 1 + min(x, w - x, (3 * l - x) // 2, l)
        if last < x:
            continue
        t = tri(last) - tri(x - 1)
        N += count * ((h + 1) * (last - x + 1) - t)
        T += count * ((h + 1) * t - sq(last) + sq(x - 1))
    if not strip:
        assert (N, T) == fast.moments(p)[:2]
    return N, T


# For t>=w without the moving clip, histogram the exact individual order minus t.
@cache
def table(w, l):
    hist = [0] * (2 * w + 1)
    for j in range(l + 1):
        M = min(w - j, 3 * l - 2 * j)
        for x in range(j, M + 1):
            u = M - x
            d = min(u, l - j, w - 2 * j - u, (3 * l - 3 * j - u) // 2)
            z = u + d - x
            hist[w + z] += 1
    count = sum(hist)
    assert sum(i * b for i, b in enumerate(hist)) == w * count
    # two successive partial sums give sum_z (q-t-z)_+ hist[z]
    return [0] + list(accumulate(accumulate(hist))), count


# Positive-part row sum for the changed rows. Skip every third input by recurrence.
psi = [0] * 5001
for i in range(1, len(psi)):
    psi[i] = i + (psi[i - 3] if i >= 3 else 0)
cum = list(accumulate(psi))


@cache
def rank(p, q):
    h, v, w, l, X = p
    Y = w - X
    assert 2 * w < q and 0 < Y < 3 * l - w <= l and v - 2 * Y > w
    N, T = moments(p, True)
    total = q * N - T
    row, cnt = table(w, l)
    # q-t >=w through t=q-w. Sum that stretch as signed using mean z=0.
    end = q - w
    assert w <= end < v and q - v >= -w
    t1 = tri(end) - tri(w - 1)
    total += cnt * (
        (end - w + 1) * (h + 1) * q - (q + h + 1) * t1 + sq(end) - sq(w - 1)
    )
    total += sum((h + 1 - t) * row[q - t + w] for t in range(end + 1, v + 1))
    for t in range(v - 2 * Y + 1, v + 1):
        a = w - (v + 2 * X - t) // 2
        Z = q - t + w
        # j<a. Both old and new positive ranges lie in u<=l-j.
        assert 1 <= a <= Y and w - a >= l and Z + 2 * (a - 1) <= 3 * l
        new = a * psi[max(0, Z - a)]
        old = cum[max(0, Z)] - cum[max(0, Z - a)]
        total += (h + 1 - t) * (new - old)
    assert total == fast.rank(p, q), (p, q, total, fast.rank(p, q))
    return total


@cache
def spaces(s, a):
    def make(i, inner):
        return (
            30_000_000_000 - 750 * i - a * inner,
            5448 - (13 - s) * i - s * inner,
            1829 - 3 * i,
            864 - 2 * i,
            1448 - 3 * i,
        )

    def layer(inner):
        rows = [make(i, inner) for i in range(inner, 25)]
        pairs = [moments(p) for p in rows]
        return (
            rows,
            sum(z for z, t in pairs),
            sum(t + i * z for i, (z, t) in enumerate(pairs)),
        )

    out, N, T = layer(0)
    inn, R, U = layer(1)
    assert N > R > 0
    return out, inn, N - R, R, T - U


@cache
def test(s, a, b, o, free):
    out, inn, B, R, M = spaces(s, a)
    _, _, B0, R0, _ = spaces(s, 749)
    th = Q(R0, B0)
    assert 0 < th * B <= R
    q = m + (o - b) * th
    v = round(q - Q(7 * s + 5 * b, 10) - (1 - free))

    def outside(t):
        return sum(
            rank(p, t) + (0 if free else rank(p, t - 4 * i) - rank(p, t - 3 * i))
            for i, p in enumerate(out)
        )

    def inside(t):
        return sum(rank(p, t if free else t - i) for i, p in enumerate(inn))

    diff = inside(v + 1) - inside(v)
    assert 0 <= diff <= R
    k = q // 1
    assert k > 0
    # Average the two whole loss bounds for shift zero. Add diff times the shift later.
    loss = sum(
        weight * (outside(t) - inside(v) - (t - v) * diff)
        for weight, t in ((k + 1 - q, k), (q - k, k + 1))
    )
    base = (m + o * th) * A * B - D * M + R * D - n * loss
    return base, R, diff, m * B


def single_chart():
    """Control at s=r=a=7, b=c=0, e=6. Keep the same supports and lines."""
    margins = []
    for tight in (False, True):
        row = []
        for free in (False, True):
            val, R, t, den = test(7, 7, 0, 1, free)
            h = 7 * D + Q(A, 10) * (30 + int(tight) - Q(42 * D, n))
            shift = 6 + int(tight and not free)
            row.append((val + R * h - n * t * shift) // den)
        margins.append(row)
    assert margins == [[3087247, -335018], [-597515, 64636]]
    print("single-chart controls", margins)


def compare():
    # Check both choices for degree zero, including the unused original chart.
    for a in [0, 749]:
        for free in (0, 1):
            val, R, t, den = test(0, a, 0, 0, free)
            res = (val + 3 * D * (R - t)) / den
            assert res > 0
            print("s=0 a,free,floor", a, free, res // 1)
    minima = [[], []]
    for s in range(1, 13):
        local = [[], []]
        for r in range(1, s + 1):
            j = [1, 1, 2, 2, 3, 4, 5, 5, 6, 7, 7, 8][r - 1]
            C = min(Q(A, 2 * j), Q(n, 2 * max(1, r - 1)))
            assert 0 < C and 2 * (r - 1) * C <= n
            o = 1 if r >= 5 else (s - 1) // 2
            for b in range(s - r + 1):
                for a in [s, 749]:
                    for f in [0, 1]:
                        val, R, t, den = test(s, a, b, o, f)
                        for e in range(r + 1):
                            for c in range(3):
                                if f and c == 0 and e in (0, r):
                                    continue
                                price = R * (
                                    r * D
                                    + n * c
                                    + C
                                    * (
                                        e * (e - 1)
                                        + (f if c == 0 else 0)
                                        - Q(D * r * (r - 1), n)
                                    )
                                )
                                result = (val + price - n * t * (e + c + b)) / den
                                assert result > 0
                                if c < 2:
                                    local[f].append((result, s, r, a, b, c, e))
        for i in [0, 1]:
            minima[i] += local[i]
        print(
            s, *(min(v)[0] // 1 for v in local), rank.cache_info().currsize, flush=True
        )
    for v in minima:
        print("count, floor, exact", len(v), min(v)[0] // 1, min(v))
    print(rank.cache_info(), moments.cache_info())
    assert list(map(len, minima)) == [6916, 5460]
    assert [min(row)[0] // 1 for row in minima] == [1737809, 54065]
    assert rank.cache_info().currsize == 29431


def sylvester():
    # Integral dual certificate for every entry of the Sylvester assignment.
    tests = entries = 0
    for r in range(1, 13):
        for e in range(r + 1):
            for gain in range(1 + int(0 < e < r)):
                tests += 1
                offsets = []
                for der in (0, 1):
                    for shift in range(r - 1 + der):
                        a = shift + 1 - der
                        offsets.append(a)
                        for i in range(der, r + 1):
                            j = i + shift - der
                            v = max(0, e - i, gain * int(i == e))
                            assert v + max(0, e - a) >= max(
                                0, 2 * e - 1 - j
                            ) + gain * int(j == 2 * e - 1)
                            entries += 1
                assert sum(max(0, e - a) for a in offsets) == e * e
                assert sum(max(0, 2 * e - 1 - j) for j in range(2 * r - 1)) == e * (
                    2 * e - 1
                )
    print("discriminant cases, entries", tests, entries)

    assert tests == 156


if __name__ == "__main__":
    sylvester()
    single_chart()
    compare()
