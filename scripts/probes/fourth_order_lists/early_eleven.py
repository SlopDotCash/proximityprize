"""All grades at weight 11, degrees 22 through 25. See early-eleven.md."""

import argparse
import json
from collections import Counter
from fractions import Fraction as F
from math import ceil
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import extended_higher as ex
else:
    import extended_higher as ex

nr, ep, sig, hh = ex.nr, ex.ep, ex.signed, ex.base.hh
A, N, D = 722349000, 2**30, 2**29 - 1
G, M = A - D + 4, 10**9
DEGREES = range(22, 26)
# Degree shift, grade shift, deficit cutoff, variance times 10**7.
TESTS = [(22, 66, 16470000, 3816), (24, 78, 11240000, 2526), (24, 88, 8300000, 1856)]
SP = (100000, 80000, 134800, 16000, 474000)
ALT = (100000, 84026, 135988, 16964, 480000)


def mass(d, mu):
    _, W, v, c, h = nr.SPEC
    b, i, j, a, s, l = (ep.hl.LinearForm(e + (0,)) for e in ep.hl.I)
    x = i + j + a + s
    t = b + x
    box = [
        (0, v),
        (0, W),
        (0, W),
        (0, W),
        (0, c),
        (1, min(v // d, W // 11, c, h // mu)),
    ]
    cuts = [
        t + d * l - v,
        i + 2 * j + 3 * a + 4 * s + 11 * l - W,
        s + l - c,
        3 * t + 2 * x + mu * l - h,
    ]
    L = ep.hl.count(box, cuts, k=100003)
    assert L == ep.hl.count(box, cuts, k=100019) > 0
    return L


def intervals():
    assert nr.SPEC == (320000, 235968, 429120, 43904, 1510720)
    Z, S, J, K, ell = nr.setup(nr.SPEC)
    S += nr.m * (A - nr.A) * Z
    print("updated gamma, surplus", G, S, flush=True)
    for d, mu, U, x in TESTS:
        L = mass(d, mu)
        v = F(x, 10**7)
        T = S + (int(N * ell * v) - A) * Z - N * (J * ell**2 * v / 2 + F(K * ell, 12))
        assert 0 < U < G and 0 < v < F(1, 144)
        floors = (S - (G - U) * L) // (nr.m * Z), (T - G * L) // (nr.m * Z)
        assert min(floors) > 0
        print("test", d, mu, U, x, "mass", L, "floors", floors, flush=True)


def partitions(n, low=1):
    if n == 0:
        yield ()
    for i in range(low, n + 1):
        for rest in partitions(n - i, i):
            yield (i,) + rest


def stripped(p):
    C = Counter(p)
    return tuple(x for x in p if C[x] > 1)


def prices(module):
    entries = json.loads(Path(module.__file__).with_suffix(".json").read_text())
    if isinstance(entries, dict):
        entries = entries["moment"]
    return {(r, tuple(p)): co for r, p, co in entries}


def moments(skip, over):
    short = prices(nr) | prices(hh)
    long = prices(sig) | over
    new = set()
    for lo, hi in [(3, 21), *((d, d) for d in DEGREES)]:
        bank = short if hi <= 21 else long
        gaps = []
        checks = 0
        for d0 in range(lo, hi + 1):
            for r in range(3, min(11, d0) + 1):
                a, mu, U, x = TESTS[0 if d0 < 24 else 1 if r < 8 else 2]
                assert a <= max(22, d0) and mu <= max(3 * 22, 3 * d0 + 2 * r)
                for p in nr.parts(d0 - r):
                    if (r, p) in skip:
                        continue
                    states = nr.data(r, p)
                    co = bank.get((r, p)) or nr.default(p, states)
                    B, Q, n = nr.row(r, p, co, states)
                    gap = (B - 2 - Q * N * F(x, 10**7) - U) // 1
                    if gap <= 0:
                        assert d0 == 25 and r >= 10, (d0, r, p, gap)
                        new.add((r, p))
                        continue
                    gaps.append(gap)
                    checks += n
        print(
            "retained degrees, rows, states, minimum",
            lo,
            hi,
            len(gaps),
            checks,
            min(gaps),
            flush=True,
        )
    assert Counter(r for r, p in new) == {10: 10, 11: 12} and not new & skip
    return new


def change(d, r, p, rows, new):
    if (r, p) in new:
        lam, ds, pairs = nr.params(p)
        co = [
            M * lam[i] // ((2 if ds[i] >= 11 else 3) * (ds[i] - 1)) if i == j else 0
            for i, j in pairs
        ]
        return SP, -1, [co + [0] * len(ds) + [M]]
    if d == 25 and r == 11:
        return rows[24, r, p]
    sp, j, co = rows[d, r, p]
    if (d, r, p) == (24, 6, (1,) * 12 + (2,) * 3):
        return (
            sp,
            1,
            [
                [32258062, 64435325, 116064388, 0, 0, 103419728, M],
                [37368451, 0, 289999372, 47104421, 840002500, 0, M],
            ],
        )
    if (d, r, p) == (25, 8, (1,) * 9 + (2,) * 3):
        return (
            sp,
            1,
            [
                [62499998, 0, 124999998, 0, 0, 275962991, M],
                [62499998, 0, 198074011, 0, 1207703942, 0, M],
            ],
        )
    if d == 25 and (r, p) in [
        (8, (1,) * 11 + (2,) * 3),
        (8, (1,) * 8 + (2,) * 4),
        (9, (1,) * 15),
    ]:
        return ALT, j, co
    return sp, j, co


def signed(sk, rows, new):
    visited = set()
    allvals = []
    # Enumerate ordinary full partitions directly, independently of nr.parts.
    for d in DEGREES:
        expected = {
            (r, p)
            for r in range(3, 12)
            for d0 in range(r, d + 1)
            for p in nr.parts(d0 - r)
        }
        actual = set()
        vals = []
        full = 0
        for r in range(3, 12):
            for t in range(r, d + 1):
                for p in partitions(t - r):
                    old = stripped(p)
                    actual.add((r, old))
                    if (r, old) not in sk | new:
                        continue
                    visited.add((r, old))
                    row = change(d, r, p, rows, new)
                    sp, j, _ = row
                    assert sp[1] <= nr.W and sp[2] <= nr.v
                    low = max(3 * d, 3 * t + 2 * r)
                    floors = [
                        v
                        for q in (1, 2)
                        for mu in range(low, 3 * d + 23)
                        for v in sig.signed(d, 11, q, r, p, mu, row)
                    ]
                    assert len(floors) == 2 * (3 * d + 23 - low) * (1 + (j >= 0))
                    assert min(floors) > 0, (d, r, p, row, floors)
                    vals += floors
                    full += 1
        assert actual == expected
        print(
            "degree, full signed patterns, branches, min",
            d,
            full,
            len(vals),
            min(vals, default=None),
            flush=True,
        )
        allvals += vals
    assert visited == sk | new
    print(
        "signed retained, branches, minimum",
        len(visited),
        len(allvals),
        min(allvals),
        flush=True,
    )


def replay():
    assert hh.bands(11) == (63, 170)
    skip, rows, over = ex.certificates()
    skip = {(r, p) for r, p in skip if r + sum(p) <= 25}
    assert len(skip) == 19 and all(r + sum(p) >= 22 for r, p in skip)
    counter = sig.dp.cached_counter()
    caches = (sig.local_prices, sig.profile, sig.states)
    for f in caches:
        f.cache_clear()
    try:
        with (
            patch.object(sig.dp.h.tc, "count", counter),
            patch.object(ep.hl, "count", counter),
        ):
            intervals()
            with (
                patch.multiple(nr, A=A, G=G, alpha=F(A, N), BANDS=hh.BANDS),
                patch.multiple(sig, A=A, G=G),
                patch.object(sig.tr, "BANDS", hh.BANDS),
            ):
                new = moments(skip, over)
                signed(skip, rows, new)
    finally:
        for f in caches:
            f.cache_clear()


def verify(full=False):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (ex.N, ex.D, nr.A, sig.M) == (N, D, 722000000, M)
    assert 722000000 <= A <= 722350000 and 6 * A >= N and 10 * (A - D - 1) >= N
    assert max(2 * nr.v, 2 * nr.W) < D + 1 - 2600
    assert ep.GRAPH == F(8, 3) * (D + 1 + 80) ** 3
    cover = {
        (q, 11, d): ceil(ep.GRAPH * ep.phi(d, 11, 2 * nr.v, 2 * nr.W)) + 2 * d
        for d in DEGREES
        for q in (1, 2)
    }
    rs = ex.base.pr.rs
    assert set(cover) == {t for t in rs.TERMINAL if t[1] == 11 and t[2] in DEGREES}
    assert max(cover.values()) == 1273675679083042455075476075697930290 < rs.REMAINING
    if full:
        replay()
    print("agreements, cases, maximum charge", A, len(cover), max(cover.values()))
    return cover


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--full", action="count", help="replay the moment and signed comparisons"
    )
    full = parser.parse_args().full
    if full and full > 1:
        parser.error("--full may be given at most once")
    verify(bool(full))
