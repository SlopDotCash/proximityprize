"""Exact arithmetic for retained-sixteenth.md. Run with assertions enabled."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: retained_sixteenth.py")


from fractions import Fraction as F
from itertools import product
from math import ceil, factorial, prod
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import graph_sixteenth as previous
else:
    import graph_sixteenth as previous

f, dc, pc = previous.f, previous.dc, previous.pc
K, D, N, ELL = f.K, f.D, f.N, f.ELL
A = 204307547
LATE = (3000000, 4386600, 9135000, 643374, 3729966)
RETAIN = previous.T, previous.U
CUTS = [t for t in f.CUTS if t not in RETAIN] + [(53, 28, 4), (59, 27, 4), (58, 27, 5)]


def mixed(row):
    """Fifth difference for a last-degree truncation."""

    def polar(pairs):
        weights = [b for _, b in pairs]
        terms = sum(
            t * prod(weights[:i] + weights[i + 1 :]) for i, (t, _) in enumerate(pairs)
        )
        return (terms - F(25, 12) * prod(weights)) / 24

    assert len(row) == 5
    return polar([(t, b) for t, b, _ in row]) - polar(
        [(t - r, b - 4 * r) for t, b, r in row]
    )


def cross_check(diagonal, rows):
    """Count covered monomials by the fourth exponent and take actual differences."""
    size = 19 * 12 * diagonal[1]
    counts = [1] + [0] * size
    lengths = [0] * (size + 1)
    for step, mark in ((1, 1), (2, 1), (3, 1), (1, 0)):
        for j in range(step, size + 1):
            counts[j] += counts[j - step]
            lengths[j] += lengths[j - step] + mark * counts[j - step]

    def lattice(t, b, r):
        assert t > b > 4 * r > 0
        return sum(
            (t - i + 1) * counts[b - 4 * i] - lengths[b - 4 * i] for i in range(r + 1)
        )

    for row in rows:
        for level in (13, 19):
            delta = 0
            for flags in product(range(2), repeat=5):
                caps = [
                    12 * (level * e - sum(a * b for a, b in zip(flags, col)))
                    for e, col in zip(diagonal, zip(*row))
                ]
                delta += (-1) ** sum(flags) * lattice(*caps)
            assert delta == 12**5 * mixed(row)


def quartic(d, w, q):
    assert q == 4 and 700 * (d - 1) >= 8**4
    E = (d - 1, w - 3, q)
    P = [(d - i, w - 4 * i, q - i) for i in range(q + 1)]
    R = (d, w + 1, q + 1)
    Z = (d, w + 2, q + 2)
    assert all(t >= b >= 4 * r >= 0 for t, b, r in [*P, E, R, Z])
    assert E[0] > E[1] > 4 * E[2] > 0
    double = tuple(2 * a for a in E)
    assert double == tuple(a + b for a, b in zip(P[2], Z))
    rows = [P[: j + 1] + [E] * (4 - j) for j in range(4)]
    base = [P[0], P[1], R, E, double]
    cross_check(E, [*rows, base])
    ladder = sum(mixed(row) / factorial(j) for j, row in enumerate(rows))
    points = mixed(base)
    assert ladder > 0 and points > 0
    bound = ladder * (K + 1300) ** 4 - points * (K + 600) ** 4 / 6
    split = max(
        F(f.scaled(i, j, b) + f.partitions(d - i, w - j, q - b), f.SCALE)
        for b in (1, 2)
        for j in range(4 * b, w - 4 * (q - b) + 1)
        for i in range((j + 3) // 4, d - (w - j + 3) // 4 + 1)
    )
    assert 0 < split < bound
    print("quartic", (d, w, q), ladder, points, ceil(split), ceil(bound))
    return bound


def late_tests():
    m, W, v, c, x = LATE
    assert m + W <= v and W <= 2 * x and c <= x < W and 4 * c <= W
    assert W < (m * A + W) // D + 1 <= v
    moments = dc.count_clip(LATE[:4], x)
    assert moments == f.clipped(SimpleNamespace(m=m, W=W, v=v, c=c), ((0, 1, x),))
    print("late moments", moments)
    assert len(CUTS) == 26
    margins = [(previous.integral(LATE, A, t, (t[1] + 3) // 4)[0], t) for t in CUTS]
    margin, t = min(margins)
    assert margin > 0
    d, w, q = t
    mu = (w + 3) // 4
    end = min(v // d, W // w, c // q, x // mu)
    num = previous.cone_check(LATE, A, t, mu, end)
    assert previous.surplus(LATE, A) - F((A - D + 4) * num, 2 * D) == margin
    print("minimum late margin", t, margin)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (
        K > 10000
        and K < A < N
        and 6 * A >= N
        and 8 * (A - K) >= N
        and 0 < A - D < N // 4
    )
    assert ELL**3 <= 54 * (ELL - 3) ** 2 and 8**3 + 8**2 + 8 - 3 <= 600
    budget = previous.budget
    minimum, first = pc.primary(f.PRIMARY, ELL, D)
    margin = f.PRIMARY[0] * A - first["cutoff"] - (ELL - 1) * (A - D + 4)
    assert minimum <= A and margin > 0 and 4096 * 10**44 < 2**250
    print("primary", minimum, first["cutoff"], margin)
    for m, W, v, c in (f.PRIMARY, f.EARLY, f.MIDDLE, LATE[:4]):
        assert (
            max(
                m * A + W,
                v + 2 * W + 1,
                ELL * (10 * v + 58 * W),
                10 * K * v,
                c,
                first["cutoff"] + 4,
            )
            < budget
        )
        assert max(2 * f.PRIMARY[1], 2 * f.PRIMARY[2], W, v) < K - 2600
    previous.early_phase(A)
    cells, middle = pc.auxiliary(f.MIDDLE, A, D, f.CAPS)
    assert len(cells) == 9798 and tuple(map(max, zip(*cells))) == (139, 35, 7)
    assert pc.guards(f.PRIMARY[2], f.PRIMARY[1], ELL, 139, range(36)) == 238396
    print("middle", middle["weakest"], len(cells))
    late_tests()
    cells = [
        t for t in cells if not any(all(i >= j for i, j in zip(t, r)) for r in CUTS)
    ]
    assert len(cells) == 9496 and set(RETAIN) <= set(cells)
    with patch.object(previous, "LATE", LATE[:4]):
        outside = previous.costs(A)
    sharp = {t: quartic(*t) for t in RETAIN}
    results = []
    for t in cells:
        d, w, q = t
        term = sharp[t] if t in sharp else F(f.partitions(*t), f.SCALE) if q else 0
        parts = (*outside(d, w), term)
        assert min(parts) >= 0 and max(parts) < 10**44
        results.append((sum(parts), t))
    for j in range(8):
        total, t = max(pair for pair in results if pair[1][2] == j)
        print("maximum", j, t, ceil(total))
    worst, t = max(results)
    assert ceil(worst) <= budget
    print(
        "agreements, first failure floor, worst, ceiling, slack",
        A,
        N - A + 1,
        t,
        ceil(worst),
        budget - ceil(worst),
    )


if __name__ == "__main__":
    main()
