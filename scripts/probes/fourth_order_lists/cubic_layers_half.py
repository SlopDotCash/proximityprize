"""Exact moment duals and cubic leading-coefficient exclusions at 722000000."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import json
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil
from pathlib import Path

if __package__:
    from . import active_products as ap
    from . import third_moment_orders as third
else:
    import active_products as ap
    import third_moment_orders as third

N, D, A = ap.N, ap.D, ap.A
PROFILES = (
    (F(23, 50), 1800, 1040, 2420, 1944),
    (F(4591, 10000), 3300, 1914, 4438, 3562),
)


def partitions(total, minimum=1):
    if total == 0:
        yield ()
    for part in range(minimum, total + 1):
        for rest in partitions(total - part, part):
            yield (part, *rest)


def profile(parts):
    return tuple(sorted(Counter(parts).items()))


def key(groups):
    return " ".join(f"{mult}x{d}" for mult, d in groups)


def gain(x, y, h):
    return h + min(y + h, (x + h) // 4, 3)


def dual(groups, row, moment, excess):
    """Return gap and whether all cross-resultant multipliers vanish."""
    pairs = [
        (i, j)
        for i, (_, d) in enumerate(groups)
        for j in range(i, len(groups))
        if i != j or d > 1
    ]
    assert all(type(v) is int for v in row)
    scale, z, q, *weights = row
    assert scale > 0 and q > 0 and all(v >= 0 for v in weights)
    pair = weights[: len(pairs)]
    paid = weights[len(pairs) :]
    assert len(pair) == len(pairs) and len(paid) == len(groups)
    constant = sum(v * d * D for v, (_, d) in zip(paid, groups))
    for v, (i, j) in zip(pair, pairs):
        d, e = groups[i][1], groups[j][1]
        delta = int(i == j)
        paid[i] += v * (e - delta)
        paid[j] += v * (d - delta)
        constant += v * d * (e - delta) * D
    assert all(v <= mult * scale for v, (mult, _) in zip(paid, groups))
    diagonal = all(i == j or v == 0 for v, (i, j) in zip(pair, pairs))
    options = [
        [(a, b) for a in range(d + 1) for b in range(min(a, d - a) + 1)]
        for _, d in groups
    ]
    worst = None
    for state in product(*options):
        x = sum(mult * a for (mult, _), (a, _) in zip(groups, state))
        y = sum(mult * b for (mult, _), (_, b) in zip(groups, state))
        linear = sum(v * a for v, (a, _) in zip(paid, state))
        cost = constant
        for v, (i, j) in zip(pair, pairs):
            a, b = state[i]
            u, t = state[j]
            cost += N * v * (a * u + b * t - (i == j) * a)
        for h in range(13):
            slope = scale * gain(x, y, h) + linear - z
            # 4q times the maximum of slope*p-q*p^2 for p in [0,1].
            best = (
                0 if slope <= 0 else slope**2 if slope <= 2 * q else 4 * q * (slope - q)
            )
            val = N * best - 4 * q * (cost + N * scale * h)
            if worst is None or val > worst:
                worst = val
    gap = 3 * (D - 4) + excess - (z * A + q * moment * N + F(worst, 4 * q)) / scale
    assert gap > 0, groups
    return gap, diagonal


def coverage():
    data = json.loads(Path(__file__).with_suffix(".json").read_text())
    used = {}
    for m in range(18):
        moment = PROFILES[int(m == 17)][0]
        excess = 145613431 if m == 17 else 139525071
        margins = []
        for parts in partitions(m):
            ordinary = profile(parts)
            binary = profile(b for a in parts for b in (1, 2, 4, 8, 16) if a & b)
            for groups in (ordinary, binary):
                name = key(groups)
                if name not in data:
                    continue
                if name not in used:
                    used[name] = dual(groups, data[name], moment, excess)
                gap, diagonal = used[name]
                if groups == ordinary or diagonal:
                    margins.append(gap)
                    break
            else:
                raise AssertionError(parts)
        print(
            "M",
            m,
            "partitions",
            len(margins),
            "minimum gap floor",
            int(min(margins)),
            flush=True,
        )
    assert set(used) == set(data) and len(data) == 528


def interpolate(index):
    moment, m, w, v, l = PROFILES[index]
    assert m * N >= A * l and w <= v < m + w - 1
    # The rank uses all b>=0. At m it is enough to include b<m.
    # Remove the extra top total degrees only from the support moments.
    cap = m + w - 1
    groups, size, total, rank = third.statistics(m, w, cap)
    size -= groups * (cap - v)
    total -= groups * (cap * (cap + 1) - v * (v + 1)) // 2
    assert 2 * size > groups * l
    variance = moment - F(A, N) ** 2
    margin = (
        (m - 1) * A * size
        - D * total
        - N * rank
        + N * (variance * (l * size - F(groups * l * l, 2)) - F(groups * (l + 1), 2))
    )
    assert int(margin) == (15063905733171019216, 64269073072086045980)[index] > 0
    cost = ceil(ap.ep.phi(40, 12, v, w) * ap.ep.GRAPH)
    assert max(v, w) < D + 1 - 2600
    assert (
        cost
        == (6037857170339841045896002765455360, 11104848805207532841610639435969878)[
            index
        ]
    )
    assert cost < 145 * 10**36 < ap.ep.BUDGET - 6400834021241597300262484532899480650
    print(
        "interpolation",
        moment,
        "margin floor",
        int(margin),
        "population",
        cost,
        flush=True,
    )


def obstruction():
    # Numeric constraints alone. One primitive sextic with multiplicity three.
    sites = (869730878, 150323855, 53687091)
    hits = (561905096, 111239652, 48855252)
    states = ((4, 1, 0), (5, 1, 0), (6, 0, 3))
    assert sum(sites) == N and sum(hits) == A
    assert all(0 <= t <= s for t, s in zip(hits, sites))
    assert all(0 <= b <= min(a, 6 - a) for a, b, _ in states)
    g = tuple(3 * a + gain(3 * a, 3 * b, h) for a, b, h in states)
    assert g == (15, 18, 24)
    assert (
        sum(s * (a * (a - 1) + b * b) for s, (a, b, _) in zip(sites, states)) <= 30 * D
    )
    assert sum(t * a for t, (a, _, _) in zip(hits, states)) <= 6 * D
    height = 21 * D - 12 + sum(s * h for s, (_, _, h) in zip(sites, states))
    excess = sum(t * u for t, u in zip(hits, g)) - height
    moment = sum(F(t * t, s) for t, s in zip(hits, sites)) / N
    assert height == 11435350392 and 147123905 <= excess == 168065832 <= ap.GAMMA
    assert (
        F(45616, 100000) < moment < F(45617, 100000) < min(row[0] for row in PROFILES)
    )
    print("M=18 relaxation", height, excess, moment)


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert (N, D, A) == (2**30, 2**29 - 1, 722000000)
    assert ap.DEGREES[12 - 4] == 40
    for d, expected in ((20, 145613431), (21, 147123905)):
        assert ceil(ap.layer(ap.Q, d, 12, 3)) == expected
    assert ceil(ap.layer(ap.Q, 3, 12, 3, (114, 7))) == 139525071
    for i in range(2):
        interpolate(i)
    obstruction()
    coverage()


if __name__ == "__main__":
    verify()
