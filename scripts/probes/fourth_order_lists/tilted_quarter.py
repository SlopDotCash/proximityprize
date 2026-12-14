"""Quarter-rate finite graph certificate. See tilted-quarter.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: tilted_quarter.py")


import json
from fractions import Fraction
from functools import cache
from itertools import product
from math import ceil, prod
from types import SimpleNamespace

if __package__:
    from . import decreasing_cap as dc
    from . import finite_taylor_graph as finite
    from . import quarter_cuts as old
    from .eighth_cuts import ev
    from .triangular_profiles import clipped
else:
    import decreasing_cap as dc
    import finite_taylor_graph as finite
    import quarter_cuts as old
    from eighth_cuts import ev
    from triangular_profiles import clipped

N, K, D, pc, ct = old.N, old.K, old.D, old.pc, old.iq.ct
BUDGET = old.iq.BUDGET
A = 474382395
ELL = 31
L, h = K + 1000, K + 396
PRIMARY = old.iq.PRIMARY
EARLY = (500, 487, 884, 80, 2415)
MIDDLE = (2800, 2727, 4950, 451, 13524)
LATE = (60000, 58440, 106080, 9660, 289800)
FINAL = (151800000, 147898740, 268260960, 24963510, 731630460)
SPECIAL = (17, 12, 2)
MU = 33
STAGES = (
    (EARLY, ((65, 4, 1), (6, 24, 1))),
    (MIDDLE, ((48, 4, 1), (4, 16, 1))),
    (
        LATE,
        (
            (31, 11, 1),
            (22, 12, 1),
            (17, 13, 1),
            (14, 14, 1),
            (12, 15, 1),
            (34, 10, 2),
            (23, 11, 2),
            (18, 12, 2),
            (12, 13, 2),
            (10, 14, 2),
            (9, 15, 2),
            (15, 12, 3),
            (9, 13, 3),
            (8, 14, 3),
            (8, 15, 3),
        ),
    ),
    (FINAL, (SPECIAL,)),
)


def counts(support):
    m, W, v, c, C = support
    return clipped(SimpleNamespace(m=m, W=W, v=v, c=c), ((1, 4, C),))


def ordinary(support, tests, agreements=A):
    m, W, v, c, C = support
    board = ct.Board(*support)
    z, p, u, r = counts(support)
    audit = ct.audit(board)
    assert (z, p, u, r) == tuple(
        audit[key] for key in ("jets", "moment", "weight_moment", "rank")
    )
    refund = sum(
        (D * t - m * agreements - W)
        * (board.prefix(t, W, c, C) - board.prefix(t - 1, W, c, C))
        for t in range((m * agreements + W) // D + 1, v + 1)
    )
    surplus = m * agreements * z - D * p + u - N * r + refund
    weakest = min(
        (
            surplus
            - board.graded_loss(agreements, D, d, w, q, agreements - D + 4, 0, d),
            d,
            w,
            q,
        )
        for d, w, q in tests
    )
    assert weakest[0] > 0
    return dict(
        audit, refund=refund, surplus=surplus, tests=len(tests), weakest=weakest
    )


def sum_positive(last, intercept, slope, value):
    """Sum by residues over 0 <= i <= last where intercept + slope*i > 0."""
    start = 0
    if slope < 0:
        last = min(last, (intercept - 1) // (-slope))
    elif slope > 0:
        start = max(start, (-intercept) // slope + 1)
    elif intercept <= 0:
        return 0
    answer = 0
    for first in range(start, min(start + 12, last + 1)):
        n = (last - first) // 12 + 1
        row = [
            value(i, intercept + slope * i)
            for i in range(first, first + 12 * min(7, n), 12)
        ]
        answer += dc.series(row, n) if n >= 7 else sum(row)
    return answer


def loss(support, a, mu, offset=0, excess=0, *, cell=SPECIAL):
    """Upper envelope of the final quotient loss by positive degree."""
    m, W, v, c, C = support
    d, w, q = cell
    g = a - D + 4
    assert 0 < g < D and mu >= d and min(offset, excess) >= 0
    J = min(v // d, W // w, c // q)

    def top(j):
        return m * a + W + g + offset - j * (D * d + g + excess)

    for j in (1, J):
        assert top(j) >= D * (W - w * j)
        assert 2 * (C - j * mu) >= 5 * (W - j * w)
        assert 2 * (C - j * mu - v + j * (d + 1)) >= 4 * (W - j * w)

    def block(r, dr):
        # Include all last degrees, then shift by c+1-q*j to remove the excess.
        def full(i, height):
            j = i + 1
            return (top(j) + D * (1 - r - dr * j)) * ev(height) - D * ev(height, 2)

        slope = -w - 4 * dr
        result = sum_positive(J - 1, W + 1 - 4 * r + slope, slope, full)
        # For x > floor((a0+a1*j)/p), replace x by x0 + l.
        for p, a0, a1, sign in ((4, C - v, d + 1 - mu, -1), (5, C, -mu, 1)):
            for j0 in range(1, p + 1):
                x0 = (a0 + a1 * j0) // p + 1
                height = W + 1 - w * j0 - x0 - 3 * (r + dr * j0)
                slope = -p * (w + 3 * dr) - a1

                def tail(i, height, j0=j0, p=p, x0=x0, a1=a1):
                    j = j0 + p * i
                    x = x0 + a1 * i
                    z, y = (dc.eval6(height, tab) for tab in dc.TAB)
                    coeff = D * (p * x - C + mu * j)
                    if p == 4:
                        coeff += top(j)
                    return coeff * z + D * p * y

                result += sign * sum_positive((J - j0) // p, height, slope, tail)
        return result

    return Fraction(g * (block(0, 0) - block(c + 1, -q)), D)


def final():
    m, W, v, _, _ = FINAL
    z, p, u, r = counts(FINAL)
    assert 0 < r <= m * z and 0 < p <= v * z and 0 < u <= W * z

    def margin(a):
        return m * a * z - D * p + u - N * r - loss(FINAL, a, MU)

    gap, previous = margin(A), margin(A - 1)
    assert gap > 0 >= previous
    return {
        "support": FINAL,
        "jets": z,
        "moment": p,
        "weight_moment": u,
        "rank": r,
        "margin": str(gap),
        "previous": str(previous),
    }


def controls():
    """Compare the envelope with direct sums and the exact quotient loss."""
    d, w, q = SPECIAL
    for m, W, _, c, C in (EARLY, MIDDLE):
        v = m * A // D
        s = (m, W, v, c, C)
        board = ct.Board(*s)
        for mu in (20, MU, 37):
            g = A - D + 4
            total = 0
            for j in range(1, min(v // d, W // w, c // q) + 1):
                top = m * A + W + g - j * (D * d + g)
                cap = C - mu * j
                prev = 0
                for x in range(W - w * j + 1):
                    count = ct.cr._unbounded(
                        x, W - w * j + 1, board.F
                    ) - ct.cr._unbounded(
                        x - c + q * j - 1, W - w * j + 1 - 4 * (c - q * j + 1), board.F
                    )
                    term = top + D * (1 - x + max(0, 5 * x - cap))
                    if 4 * x > cap - v + (d + 1) * j:
                        term -= top + D * (4 * x - cap)
                    total += (count - prev) * term
                    prev = count
            assert (
                Fraction(total * g, D)
                == loss(s, A, mu)
                >= board.graded_loss(A, D, d, w, q, g, 0, mu)
            )


def tilted():
    """Compute three normalized mixed degrees in the (t+x,w) chamber."""
    assert max(t + x for t in range(18) for x in range(t + 1) if t + 4 * x < MU) == 20
    H, S, R, E = (20, 12), (18, 8), (21, 13), (19, 9)

    def mixed(*dirs):
        ws = prod(b for _, b in dirs)
        val = ws * (sum(Fraction(a, b) for a, b in dirs) - Fraction(25, 6)) / 24
        # Independent fivefold differences of the twelfth-power cover count.
        for level in (30, 56):
            count = 0
            for bits in product((0, 1), repeat=5):
                t, w = (
                    12
                    * (
                        level * E[j]
                        - sum(b * r[j] for b, r in zip(bits, dirs, strict=True))
                    )
                    for j in range(2)
                )
                assert t >= 2 * w >= 0
                count += (-1) ** sum(bits) * ((t + 1) * ev(w + 1) - 2 * ev(w + 1, 2))
            assert count == 12**5 * val
        return val

    degree = mixed(H, E, E, E, E) + mixed(H, S, E, E, E)
    base = mixed(H, S, R, E, (38, 18))
    assert (degree, base) == (Fraction(148959, 4), 47070)
    assert (L - h) * E[0] >= 7**4 and h + 4 == K + 400
    return degree * L**4 - base * h**4 / 6


@cache
def graph(d, w, q):
    value = old.ladder.graph(d, w, q) * old.L4**4
    if q == 1:
        return value
    e = max(d, w)
    corrected = old.ladder.ladder(e, w, q) * L**4 - finite.base(e, w) * h**4 / 6
    assert 0 < corrected < 10**44 and (L - h) * (e - 1) >= 7**4
    return min(value, corrected)


@cache
def partition(d, w, q):
    value = graph(d, w, q) if q else 0
    for j in range(1, q // 2 + 1):
        for u in range(4 * j, w - 4 * (q - j) + 1):
            for i in range((u + 3) // 4, d - (w - u + 3) // 4 + 1):
                value = max(value, graph(i, u, j) + partition(d - i, w - u, q - j))
    return value


def charges(cells, limits, agreements=A, exceptions=0, stages=STAGES):
    _, W, v, _, _ = PRIMARY
    dm, wm, qm = map(max, zip(*cells, strict=True))
    checks = pc.guards(v, W, ELL, dm, range(wm + 1))
    B = Fraction(K * N, agreements)
    K2 = 1 + 2 * B + 4 * B**2

    def threefolds(s, t):
        assert s > t >= 4 and 24 * s >= 25 * (t + 1)
        return (pc.vol(3, s, t + 1) + pc.ci.second(4, s, t + 1, s, t, s, t)) * (
            4 * old.L3**3 + K2
        ) + pc.vol(2, s, t + 1) * K2

    def deletion(s, t, support):
        if t < 4 or s <= 0:
            return 0
        s = max(s, t + 1)
        return 4 * old.L3**3 * pc.ci.second(4, s, t + 1, s, t, support[2], support[1])

    small = pc.vol(4, v, W) * K2
    singular = threefolds(v // ELL, W // ELL)
    reduced = tilted()
    split = max(
        graph(i, u, 1) + graph(17 - i, 12 - u, 1)
        for u in range(4, 9)
        for i in range((u + 3) // 4, 18 - (12 - u + 3) // 4)
    )

    def price(d, w, q):
        outside = threefolds(2 * v // ELL - 2 * d, 2 * W // ELL - 2 * w)
        deleted = [
            deletion(i - d, j - w, s) if q < r else 0
            for (i, j, r), (s, _) in zip(limits, stages, strict=True)
        ]
        terminal = max(reduced, split) if (d, w, q) == SPECIAL else partition(d, w, q)
        parts = small, singular, outside, *deleted, terminal
        if exceptions:
            parts = (*parts, exceptions)
        assert min(parts) >= 0 and sum(parts) < 10**44
        return sum(parts), (d, w, q), parts

    cases = [price(*cell) for cell in cells]
    maxima = []
    for j in range(qm + 1):
        total, cell, parts = max(row for row in cases if row[1][2] == j)
        maxima.append(
            {"cell": cell, "ceiling": ceil(total), "parts": list(map(ceil, parts))}
        )
    worst = ceil(max(cases)[0])
    assert worst <= BUDGET and checks == 84660
    return {
        "guards": checks,
        "cells": len(cases),
        "maxima": maxima,
        "tilted": ceil(reduced),
        "split": ceil(split),
        "ceiling": worst,
        "slack": BUDGET - worst,
    }


def initial_stages(
    agreements,
    stages=STAGES,
    *,
    test=ordinary,
    final_cells=(SPECIAL,),
    primary=PRIMARY,
    ell=ELL,
):
    assert (
        10000 < K < agreements < N
        and 6 * (agreements - K) >= N
        and 6 * agreements >= N
        and 0 < agreements - D + 4 < D
    )
    assert 7**4 * 10**44 < BUDGET * 2**128 and 7**3 + 7**2 + 7 - 3 <= 400
    m, W, v, c, _ = primary
    assert 4 <= ell < m and ell**3 <= 54 * (ell - 3) ** 2
    cutoff = m * agreements - (ell - 1) * (agreements - D + 4)
    for m1, W1, v1, c1, C1 in (primary, *(s for s, _ in stages)):
        assert 0 < 4 * c1 <= W1 and C1 >= v1
        assert max(2 * v, 2 * W, v1, W1) < K - 2600
        assert (
            max(
                m1 * agreements + W1,
                2 * W1 + v1 + 1,
                ell * (10 * v1 + 51 * W1),
                3 * (K + 1) * (v1 + 1),
                C1,
                K + 1300,
                cutoff + 4,
            )
            < BUDGET
        )
    z, p, u, r = counts(primary)
    data = ct.audit(ct.Board(*primary))
    assert (z, p, u, r) == tuple(
        data[key] for key in ("jets", "moment", "weight_moment", "rank")
    )
    margin = cutoff * (z - 1) - D * p + u - N * r
    assert margin > 0 and cutoff > D * v
    d0, w0, q0 = v // ell, W // ell, c // ell
    cells = [(0, 0, 0)] + [
        (d, w, q)
        for q in range(1, q0 + 1)
        for w in range(4 * q, w0 + 1)
        for d in range((w + 3) // 4, d0 + 1)
    ]
    limits = []
    checks = []
    for s, tests in stages:

        def removes(cell, tests=tests):
            return any(
                all(i >= j for i, j in zip(cell, test, strict=True)) for test in tests
            )

        removed = [cell for cell in cells if removes(cell)]
        limits.append(tuple(map(max, zip(*removed, strict=True))))
        if s == stages[-1][0]:
            assert sorted(removed) == sorted(final_cells)
        else:
            cells = [cell for cell in cells if not removes(cell)]
            checks.append(test(s, tests, agreements))
    return cells, {
        "agreements": agreements,
        "first_failure_floor": N + 1 - agreements,
        "gain": old.A - agreements,
        "primary": dict(data, cutoff=cutoff, margin=margin),
        "auxiliary": checks,
        "limits": limits,
    }


def verify():
    cells, report = initial_stages(A)
    report["auxiliary"].append(final())
    costs = charges(cells, report["limits"])
    assert costs["cells"] == 601 and costs["maxima"][2]["cell"] == SPECIAL
    assert costs["ceiling"] == 153523661315023557558066416067598204348
    return dict(report, charges=costs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    controls()
    print(json.dumps(verify(), sort_keys=True))
