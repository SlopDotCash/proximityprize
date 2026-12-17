"""Exact arithmetic for the weighted discriminant quarter-rate comparison."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: weighted_quarter.py")


from fractions import Fraction as F
from itertools import product
from math import ceil, comb, prod

if __package__:
    from . import tilted_quarter as tq
    from . import triangular_count as tc
else:
    import tilted_quarter as tq
    import triangular_count as tc

A = 474369421
N, D = tq.N, tq.D
E = 116000000
GAMMA = A - D + 4
FINAL = (151800000, 148198740, 268410960, 24913510, 732430460)
STAGES = (*tq.STAGES[:-1], (FINAL, (tq.SPECIAL,)))


def weight(alpha):
    return sum(i * x for i, x in enumerate(alpha, 1))


def minor(ell, length, b):
    """Certify independence of top columns modulo the lower columns."""
    indices = sorted(
        (
            x
            for x in product(range(13), range(7), range(5), range(3))
            if weight(x) <= 12
        ),
        key=lambda x: (weight(x), sum(x)),
    )
    rows = [x for x in indices if weight(x) < 12 - b]
    lower = [x for x in indices if 12 - ell <= weight(x) < 12]
    top = [x for x in reversed(indices) if weight(x) == 12 and sum(x) >= length]
    pivots = {}
    det = F(1)
    for x in lower + top:
        column = [
            F(prod(comb(sum(x[j:]), v) for j, v in enumerate(beta))) for beta in rows
        ]
        for i in range(len(column)):
            if not column[i]:
                continue
            if i not in pivots:
                det *= column[i]
                pivots[i] = [a / column[i] for a in column]
                break
            column = [a - column[i] * v for a, v in zip(column, pivots[i], strict=True)]
        else:
            assert x in lower
    assert abs(det) < 10**50 and det.denominator == 1
    print(
        "rank", ell, length, b, len(lower), len(pivots) - len(top), len(top), abs(det)
    )


def parameters(r):
    if r == 4:
        return F(2), F(0), F(3, 4)
    if r == 6:
        return F(3), F(0), F(7, 8)
    return F(15, 7), r - F(29 if r == 5 else 36 if r < 10 else 43, 7), F(3, 4)


def local_checks():
    cuts = [
        (3, 6, 1),
        *((4 - b, 7, b) for b in range(2, 5)),
        *((5 - b, 10, b) for b in range(1, 6)),
    ]
    for row in cuts:
        minor(*row)
    for r in range(4, 13):
        lam, phi, _ = parameters(r)
        for b, ell in product(range(13), repeat=2):
            if b + ell < 4 or (b == 0 and ell < r):
                continue
            if any(r >= length and b == bi and ell <= li for li, length, bi in cuts):
                continue
            assert ell + (lam - 1) * b >= r - phi
    slopes = (
        1,
        F(1, 2),
        F(1, 3),
        F(1, 3),
        F(2, 7),
        F(3, 14),
        F(1, 6),
        F(1, 6),
        F(1, 7),
        F(1, 7),
        F(3, 22),
    )
    for u, alpha in enumerate(slopes, 2):
        alpha = F(alpha)
        lam = F(15, 7)
        for i, j in product(range(u + 1), repeat=2):
            M = lam * i + j
            if M > u:
                continue
            s = int(M)
            cost = ceil(s * (s - 1 + 2 * (M - s)) / lam)
            assert M + alpha * (F(u * (u - 1), 4) - cost) <= F(3 * u, 4), (u, M, alpha)
        assert alpha * (u - 1) / 2 <= F(3, 4)


def adaptive(length, data):
    m, W, v, c, C = FINAL
    z, p, u, R = data
    assert length % 7 == 0
    assert 0 < E < D and 17 * D + E < 18 * D
    v0 = min(v, (m * A - E) // D)
    assert D * v0 + E <= m * A
    assert min(v0 - 18 * length, W - 12 * length, c - 2 * length, C - 65 * length) > 0
    y, i, j, a, f, step = (tc.LinearForm(e + (0,)) for e in tc.I)
    x = i + j + a + f
    t = y + x
    box = [(0, v0), (0, W), (0, W), (0, W), (0, c), (1, length)]
    cuts = [
        t + 17 * step - v0,
        i + 2 * j + 3 * a + 4 * f + 12 * step - W,
        f + 2 * step - c,
        t + 4 * x + 65 * step - C,
    ]
    lower = F(tc.count(box, cuts, k=100003), length)
    print("lower", lower)
    r29 = tq.counts((m + 29 * length, W, v, c, C))[-1]
    assert N == 4 * (D + 1) and length * (18 * D + GAMMA) + m * A + W < tq.BUDGET
    margins = []
    for r in range(4, 13):
        lam, phi, rate = parameters(r)
        cost = ceil(phi * A)
        assert cost + E <= r * D - 12
        bound = 17 - r
        ru = tq.counts((m + bound * length, W, v, c, C))[-1]
        rho = F(ru - R, bound * length)
        sigma = F(r29 - ru, (29 - bound) * length)
        assert 0 < rho <= sigma <= z
        price = rho * rate * N / D
        assert price >= max(lower, lam * sigma)
        for e in (0, E):
            offset = length * (17 * D + GAMMA + e - cost)
            gain = (17 * D - 12 + GAMMA + e - cost) * lower - price * (bound * D + e)
            margin = (
                m * A * z
                - D * p
                + u
                - N * R
                - tq.loss(FINAL, A, min(5 * r, 25), offset=offset, excess=e)
                + length * gain
            )
            print("adaptive", r, e, int(margin / (m * z)), margin)
            margins.append((margin, r, e))
    return min(margins)


def adjacent():
    """The Late test on the cubic fails at one fewer agreement."""
    m, W, v, c, C = tq.LATE
    board = tq.ct.Board(*tq.LATE)
    z, p, u, R = tq.counts(tq.LATE)
    a = A - 1
    refund = sum(
        (D * t - m * a - W) * (board.prefix(t, W, c, C) - board.prefix(t - 1, W, c, C))
        for t in range((m * a + W) // D + 1, v + 1)
    )
    previous = (
        m * a * z
        - D * p
        + u
        - N * R
        + refund
        - board.graded_loss(a, D, 15, 12, 3, a - D + 4, 0, 15)
    )
    assert previous == -19094346388686998446122619
    print("adjacent", previous)


def verify():
    local_checks()
    adjacent()
    cells, report = tq.initial_stages(A, STAGES)
    assert len(cells) == 601 and tq.SPECIAL in cells
    print("primary", report["primary"])
    for row in report["auxiliary"]:
        print("ordinary", row["tests"], row["weakest"])
    m, W, v, _, _ = FINAL
    data = tq.counts(FINAL)
    z, p, u, R = data
    assert 0 < R <= m * z and 0 < p <= v * z and 0 < u <= W * z
    first = m * A * z - D * p + u - N * R - tq.loss(FINAL, A, 20, excess=E)
    print("excess", first, int(first / (m * z)))
    weak = adaptive(42000, data)
    print("weakest", weak)
    cells.remove(tq.SPECIAL)
    costs = tq.charges(cells, report["limits"], A, exceptions=13, stages=STAGES)
    assert costs["cells"] == 600 and costs["maxima"][2]["cell"] == (16, 12, 2)
    print("maxima", [(m["cell"], m["ceiling"]) for m in costs["maxima"]])
    print("agreements", A, "first failure floor", N + 1 - A, "slack", costs["slack"])
    assert first > 0 and weak[0] > 0
    assert costs["ceiling"] == 152950485083786684965354151724679748302


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify()
