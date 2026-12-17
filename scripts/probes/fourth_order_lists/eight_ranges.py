"""Weight-eight Newton ranges and signed sections at 722 million hits."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: eight_ranges.py")


import json
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import pairwise, product
from math import lcm
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import linear_last_half as prior
else:
    import linear_last_half as prior

ep, nw, hp, wc = prior.ep, prior.ranges.nw, prior.ranges.prices, prior.ranges.wc
N, D, A = ep.N, ep.D, ep.A
gamma = A - D + 4
alpha = F(A, N)
sp = wc.RETAINED
M = nw.M
boards = (
    (50000, 39154, 67225, 7706),
    (50000, 40466, 66434, 8022),
    (50000, 42013, 67994, 8482),
    (100000, 87614, 139318, 18260),
    (100000, 94000, 140000, 20000),
)
COUNTS = {18: 9, 19: 61, 20: 19}


def cost(d):
    """Regular population ceiling including all excluded coefficient roots."""
    return COUNTS[d] * prior.charge(d, 8, sp[2], sp[1]) + d - 3


@cache
def source(sp):
    m, W, v, c, C = sp
    Z, degree, weight_sum = ep.hl.dimensions(
        SimpleNamespace(v=v, W=W, c=c), ((3, 2, C),)
    )
    R = ep.hl.rank(m, W, v, c, ((3, 2, C),), k=100003)[2]
    S = m * A * Z - D * degree + weight_sum - N * R
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    P = wc.h.tc.count(box, [wc.weight - W])
    return S, Z, P


@cache
def rank(t, p):
    return ep.hl.rank(t, *p, k=100003)[2]


@cache
def dim(p):
    return ep.hl.dimensions(SimpleNamespace(W=p[0], v=p[1], c=p[2]))


@cache
def ceilings(r, part):
    groups = Counter(part)
    lam = list(groups)
    ds = list(groups.values())
    ids = range(len(ds))
    pairs = [(i, j) for i in ids for j in ids if i <= j]
    rows = {}
    count = 0
    loss = nw.LOSS[r] + (0,) * 25
    for state in product(*(nw.polygons(d) for d in ds)):
        points = sorted({0, nw.SCALE} | {a for group in state for a, _ in group})
        c = [0] * len(pairs)
        faces = []
        for a, b in pairwise(points):
            u = [nw.quotient(sum(t * q for q, t in group if q < b)) for group in state]
            z = [sum(t for q, t in group if q >= b) for group in state]
            faces.append(
                (sum(x * y for x, y in zip(u, lam)), sum(x * y for x, y in zip(z, lam)))
            )
            for k, (i, j) in enumerate(pairs):
                c[k] += (b - a) * z[i] * (z[j] - (i == j))
        costs = tuple(map(nw.quotient, c))
        for h in range(r + 1):
            g = min(r + h + u + j - loss[h + u] for u, j in faces)
            rows[g, costs] = min(h, rows.get((g, costs), r + 1))
            count += 1
    return lam, ds, pairs, [(g, c, h) for (g, c), h in rows.items()], count


def direct(d, r, part, j, prices):
    """Pay the unweighted contact order with the multiplier rank slope."""
    lam, ds, pairs, ss, count = ceilings(r, part)
    m, W, v, c = boards[j]
    p = (W, v, c)
    q = (W - 8, v - d, c - 1)
    Z, t, w = dim(p)
    y, u, b = dim(q)
    d0 = r + sum(part)
    left = m * A * (Z - y) - D * (t - u) + w - b + (d0 * D - 8) * y
    assert 0 < y < Z and m > d + 8
    assert len(prices) == len(pairs) and (d == d0 or (d == d0 + 1 and 1 in lam))
    bill = 0
    used = [0] * len(lam)
    for (i, k), x in zip(pairs, prices):
        assert type(x) == int and x >= 0
        bill += x * ds[i] * (ds[k] - (i == k)) * D
        used[i] += x * (ds[k] - (i == k))
        used[k] += x * (ds[i] - (i == k))
    assert all(x <= M * t for x, t in zip(used, lam))
    # The removed linear mass is zero on all nine signed rows.
    slope = rank(m, q) - rank(m - 1, q)
    assert 0 <= slope <= y
    base = rank(m, p) - rank(m, q)
    worst = max(
        M * slope * g
        - y * (M * h + sum(x * a for x, a in zip(prices, cs, strict=True)))
        for g, cs, h in ss
    )
    gap = (M * left - y * bill - N * (M * base + worst)) // (M * y)
    return gap, count


def intervals(d, curves):
    """Cover the integer deficits down to zero using the worst remaining Newton line."""
    m, W, v, c, C = sp
    S, Z, P = source(sp)
    X = (v + 3 * ((C - 3 * v) // 2) - m - m * (N - A) // N - 1) // 4
    assert C >= 3 * v + 2 * X and v + 3 * ((C - 3 * v) // 2) - 4 * X > m * (2 - alpha)
    _, i, j, a, r, _ = (ep.hl.LinearForm(e + (0,)) for e in ep.hl.I)
    U = wc.h.tc.count(
        [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)],
        [wc.weight - W, i + j + a + r - X],
    )
    J = F(9 * P - 2 * U, 7)
    K = 3 * P - 2 * U
    ell = round(Z / J)
    assert 0 < ell <= m and m + ell < ep.BUDGET
    L = ep.mass(sp, 1, d, 8, 1)[2]
    lo = gamma - (S - 1) // L
    assert lo > 0 and S > (gamma - lo) * L
    assert (P, X, U, ell) == (5209216725962606562, 82726, 1778858162341403409, 275784)
    sched = [(lo, 0)]
    hi = lo
    while hi and len(sched) < 300:
        j = min((b - hi) * 10**7 * M // (z * N) for b, z in curves if z)
        j = min(j - 1, 10**7 // 144)
        if j <= 0:
            break
        V = F(j, 10**7)
        assert min(b - z * N * V / M for b, z in curves) > hi and 144 * V <= 1
        gain = (
            S + (int(N * ell * V) - A) * Z - N * (J * ell**2 * V / 2 + F(K * ell, 12))
        )
        lo = max(0, gamma - int((gain - 1) // L))
        if lo >= hi:
            break
        assert gain > (gamma - lo) * L
        sched.append((lo, j))
        hi = lo
    print("schedule", d, len(sched), sched, "remaining", hi, flush=True)
    assert len(sched) == COUNTS[d] and hi == 0


def verify_rows():
    hp.bands()
    data = json.loads(Path(__file__).with_suffix(".json").read_text())
    signed = {(d, r, tuple(part)): (j, x) for d, r, part, j, x in data["signed"]}
    old = {**nw.ROWS, **hp.EXTRA}
    new = {(r, tuple(part)): row for r, part, row in data["weighted"]}
    curves = {}
    for d in COUNTS:
        chosen = []
        gaps = []
        for r in range(3, 9):
            for mass in range(d - r + 1):
                for part in nw.parts(mass):
                    if 1 in Counter(part).values():
                        continue
                    if (d, r, part) in signed:
                        gap, _ = direct(d, r, part, *signed.pop((d, r, part)))
                        assert gap > 0
                        gaps.append(gap)
                        continue
                    if (r, part) not in curves:
                        row = (
                            old[r, "".join(map(str, part))]
                            if r + mass <= 17
                            else new[r, part]
                        )
                        assert all(type(x) is int for x in row)
                        b, _ = nw.check_row(r, part, row)
                        curves[r, part] = b, row[2]
                    chosen.append(curves[r, part])
        print(
            "degree, weighted, signed, least signed floor",
            d,
            len(chosen),
            len(gaps),
            min(gaps),
            flush=True,
        )
        assert (len(chosen), len(gaps), min(gaps)) == {
            18: (387, 1, 9895288),
            19: (496, 1, 41614868),
            20: (620, 7, 9910416),
        }[d]
        intervals(d, set(chosen))
        print("regular ceiling", cost(d), flush=True)
    assert not signed


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, D, A, M) == (2**30, 2**29 - 1, 722000000, 10**8)
    assert sp == (320000, 234300, 431090, 43450, 1509700)
    assert all(
        w <= sp[1] and v <= sp[2] and 4 * c <= w <= v and m < ep.BUDGET
        for m, w, v, c in boards
    )
    k = D + 1
    assert (
        6 * A >= N
        and 10 * (A - k) >= N
        and N * N - 19 >= N * (A - D)
        and 150 * A + 300 * k * N < N * N * A
    )
    assert [cost(d) for d in COUNTS] == [
        165961410707206169800635770880000009,
        1191659135893973402112824238272426642,
        391982057315276780917393499160746671,
    ]
    numerator, denominator = (alpha**2).as_integer_ratio()
    nw.polygons.cache_clear()
    try:
        with patch.multiple(
            nw,
            SCALE=lcm(*range(1, 18)),
            LO=A,
            HI=A,
            GAP=0,
            Q=numerator,
            DEN=denominator,
        ):
            verify_rows()
    finally:
        nw.polygons.cache_clear()
        ceilings.cache_clear()


if __name__ == "__main__":
    replay()
