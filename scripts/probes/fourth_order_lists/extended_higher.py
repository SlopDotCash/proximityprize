"""Weight eleven and twelve comparisons for extended-higher.md."""
if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: extended_higher.py")

import json
from fractions import Fraction
from math import ceil
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import higher_7224 as base
else:
    import higher_7224 as base

nr, ep, signed = base.nr, base.ep, base.signed
N, D = base.N, base.pr.D
CAPS = {22: 22, 23: 22, 24: 22, 25: 18, 26: 14, 27: 6}


def cost(d, w):
    assert w == 11 and d in CAPS or (w, d) == (12, 22)
    return ceil(ep.GRAPH * ep.phi(d, w, 4 * nr.v, 4 * nr.W)) + 2 * d


def grades(d, r, p, cap26):
    assert cap26 == CAPS[26]
    t = r + sum(p)
    if t > d:
        return range(0)
    return range(max(3 * d, 3 * t + 2 * r), 3 * d + CAPS[d] + 1)


def certificates():
    data = json.loads(Path(base.__file__).with_suffix(".json").read_text())
    extra = json.loads(Path(__file__).with_suffix(".json").read_text())
    skip = {(r, tuple(p)) for r, p in data["skip"]}
    skip.update((6, (1,) * (20 - 2 * t) + (2,) * t) for t in (3, 4, 5))
    skip.update([(7, (1,) * 10 + (3,) * 3), (9, (1,) * 16)])
    skip.update((r, tuple(p)) for d, r, p, _ in extra if d == 24 and r == 11)
    rows = {}
    for d, r, p, row in data["signed"] + data["additional_signed"] + extra:
        assert (d, r, tuple(p)) not in rows
        rows[d, r, tuple(p)] = row
    assert (len(skip), len(rows)) == (23, 54)
    for key in [(25, 8, (1,) * 9 + (2,) * 3), (26, 6, (1,) * 13 + (2,) * 3)]:
        row = rows[key]
        assert row[0] == [50000, 42013, 67994, 8482]
        row[0] = [2 * x for x in row[0]]
    return skip, rows, {(r, tuple(p)): co for r, p, co in data["moment"]}


def moments(choices, skip, prices):
    bank = json.loads(Path(signed.__file__).with_suffix(".json").read_text())
    bank = {(r, tuple(p)): co for r, p, co in bank["moment"]}
    # Weight twelve with retained degree 22 uses a subset of these same rows.
    assert all(
        3 * r + q < 12 or 2 * r > 13 or r in (4, 5, 6)
        for q in (1, 2)
        for r in range(13)
    )
    assert all(r + sum(p) > 22 for r, p in skip)
    count = checks = 0
    minimum = 10**10
    # Degree 27 with q=1 requires r>=4, hence d0<=26 at grade 87.
    # With q=2 the separate primary comparison gives grade at most 86.
    assert all(
        3 * 27 + 2 * r > (87 if q == 1 else 86)
        for q in (1, 2)
        for r in range(12)
        if 3 * r + q >= 11
    )
    for d0 in range(22, 27):
        U, v = choices[22 if d0 < 24 else 24]
        for r in range(3, 12):
            if not any(grades(d, r, (d0 - r,), CAPS[26]) for d in CAPS):
                continue
            for p in nr.parts(d0 - r):
                if (r, p) in skip:
                    skip.remove((r, p))
                    continue
                states = nr.data(r, p)
                co = prices.pop((r, p), None) or bank.get((r, p))
                B, Q, n = nr.row(r, p, co or nr.default(p, states), states)
                gap = (B - 3 - N * Q * v - U) // 1
                assert gap > 0, (d0, r, p, gap)
                count += 1
                checks += n
                minimum = min(minimum, gap)
    assert not skip and not prices and (count, checks) == (1607, 817303)
    print("moment partitions, states, minimum", count, checks, minimum, flush=True)


def quadratic_margin(A):
    """Exclude weight 11, degree 27, last degree two and grade at least 87 at R."""
    spec = (26000000, 19214000, 34983000, 3595800, 122605600)
    m, W, v, c, h = spec
    gamma = A - D + 4
    assert 3 * gamma > D and m * N + 5 < base.pr.B and W < v < D + 1 - 2600
    charge = ceil(ep.GRAPH * ep.phi(27, 11, v, W))
    assert charge == 56150301429112978194354952270512128000 < base.pr.REMAINING
    Z, P, U, rank, bill = base.pr.pr.prior.source(spec)
    assert bill == D * P - U + N * rank
    surplus = m * A * Z - bill
    b, i, j, a, r, l = (ep.hl.LinearForm(e + (0,)) for e in ep.hl.I)
    x = i + j + a + r
    t = b + x
    box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, min(v // 27, W // 11, c // 2))]
    cuts = [
        t + 27 * l - v,
        i + 2 * j + 3 * a + 4 * r + 11 * l - W,
        r + 2 * l - c,
        3 * t + 2 * x + 87 * l - h,
        3 * t + 82 * l - (3 * (m * A + W + gamma) // D),
    ]
    mass = ep.hl.count(box, cuts)
    assert mass == ep.hl.count(box, cuts, k=100003) > 0
    margin = (surplus + mass - 1) // mass - gamma
    assert margin > 0
    print(
        "quadratic surplus, mass, margin, charge",
        surplus,
        mass,
        margin,
        charge,
        flush=True,
    )
    return margin


def verify(A=722382500):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, D, nr.A) == (2**30, 2**29 - 1, 722000000)
    assert 722382500 <= A <= 722385000
    assert 6 * A >= N and 10 * (A - D - 1) >= N
    assert max(4 * nr.v, 4 * nr.W) < D + 1 - 2600
    quadratic_margin(A)
    for w in (11, 12):
        base.hh.bands(w)
    skip, rows, prices = certificates()
    counter = signed.dp.cached_counter()
    G = A - D + 4
    caches = (signed.local_prices, signed.profile, signed.states)
    for f in caches:
        f.cache_clear()
    try:
        with (
            patch.object(signed.dp.h.tc, "count", counter),
            patch.object(ep.hl, "count", counter),
        ):
            Z, S, J, K, ell = nr.setup(nr.SPEC)
            source = Z, S + nr.m * (A - nr.A) * Z, J, K, ell
            choices = base.intervals(source, A, (3120, 1990))
            with (
                patch.multiple(signed, A=A, G=G),
                patch.object(signed.tr, "BANDS", base.hh.BANDS),
                patch.multiple(nr, A=A, G=G, alpha=Fraction(A, N), BANDS=base.hh.BANDS),
                patch.multiple(base, DEGREES=tuple(CAPS), grades=grades),
            ):
                base.compare(skip, rows, CAPS[26])
                moments(choices, skip, prices)
    finally:
        for f in caches:
            f.cache_clear()
    maximum = max(cost(22, 12), *(cost(d, 11) for d in CAPS))
    assert maximum == 2843267528633303010229784037129453612 < base.pr.REMAINING
    print("maximum charge", maximum)
    return maximum


if __name__ == "__main__":
    verify()
