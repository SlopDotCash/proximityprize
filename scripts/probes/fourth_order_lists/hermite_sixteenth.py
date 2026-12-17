"""Exact checks for hermite-sixteenth.md, including all terminal positive degrees."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: hermite_sixteenth.py")


from fractions import Fraction as F
from functools import cache
from math import ceil
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import dual_sixteenth as dual
else:
    import dual_sixteenth as dual

K, D, N = dual.K, dual.D, dual.N
old, pc, dc, stopped = dual.old, dual.pc, dual.dc, dual.stopped
A = 204297460
GAMMA = A - D + 4
ELL = 18
PRIMARY = (1950, 2800, 5906, 400)
LATE = tuple(2 * x for x in dual.LATE)
MAX_V = 36 * 62000000

# w, inclusive positive-degree interval, scale, J,W,c,X,h,slope before scaling
ROWS = (
    (27, 8, 27, 1, 60000, 29740000, 4346000, 25400000, 20, 178500),
    (28, 8, 18, 1, 60000, 28820000, 4250000, 25200000, 18, 174465),
    (28, 19, 19, 1, 20000, 28785000, 4252000, 25200000, 18, 196982),
    (28, 20, 20, 12, 7000, 28770000, 4253000, 25065000, 18, 204556),
    (28, 21, 21, 36, 7000, 28770000, 4253000, 24955000, 18, 204538),
    (28, 22, 22, 1, 20000, 28785000, 4252000, 24800000, 18, 196982),
    (28, 23, 28, 1, 60000, 28820000, 4250000, 24500000, 18, 174465),
)


def primary():
    m, W, v, c = PRIMARY
    assert 4 * c <= W and ELL**3 <= 54 * (ELL - 3) ** 2
    z, p, u, r = dc.old.inputs(PRIMARY)
    assert (z, p, u) == stopped.dimensions(SimpleNamespace(W=W, v=v, c=c))
    assert r == stopped.tc.rank(*PRIMARY)[2] and z > 1
    cost = D * p - u + N * r
    cutoff = 1 + cost // (z - 1)
    six = 6 * m * A - 5 * (ELL - 1) * GAMMA
    margin = six - 6 * cutoff
    assert 0 < margin and D * v < cutoff and cutoff + 4 < 2**50
    assert m * A - cutoff - (ELL - 1) * GAMMA < 0
    assert (v // ELL, W // ELL, c // ELL, 2 * v // ELL, 2 * W // ELL) == (
        328,
        155,
        22,
        656,
        311,
    )
    count = z - 6 * cost // six
    surviving = 1 + (m * A - cutoff - 4 * v) // GAMMA
    assert count >= 2 and surviving == 15
    print("primary", z, p, u, r, "cutoff", cutoff, "sixfold margin", margin)
    print("equations at Hermite cutoff", count, "conditional cofactor order", surviving)


def deletions():
    old.early_phase(A)
    cells, mid = pc.auxiliary(dual.MIDDLE, A, D, dual.f.CAPS)
    assert len(cells) == 9798 and mid["tests"] == 145
    assert tuple(map(max, zip(*cells, strict=True))) == (139, 35, 7)
    guards = pc.guards(PRIMARY[2], PRIMARY[1], ELL, 139, range(36))
    assert guards == 253812
    print("middle", mid["weakest"], "cofactor checks", guards)
    counts = dc.count_clip(LATE[:4], LATE[4])
    assert counts == stopped.inputs(LATE)[:4] and len(dual.CUTS) == 28
    z = counts[0]
    margin, t = min(
        (old.integral(LATE, A, t, (t[1] + 3) // 4)[0], t) for t in dual.CUTS
    )
    assert margin > 0
    print("late", t, margin, "floor", margin // (LATE[0] * z))
    with patch.object(stopped, "D", D):
        surplus = old.surplus(LATE, A)
        cutoff = LATE[0] * A
        assert surplus - stopped.loss(LATE, t, (t[1] + 3) // 4, cutoff, GAMMA) == margin
        for cell in sorted(dual.SHIFTS):
            d, w, q = cell
            mu = (w - q + 2) // 3
            excess = (dual.PROFILES[w][0] + 2 - d) * D
            full = surplus - stopped.loss(LATE, cell, mu, cutoff, GAMMA, excess)
            assert full > 0
            print("large excess", cell, full // (LATE[0] * z))
    cells = [t for t in cells if not any(dual.above(t, r) for r in dual.CUTS)]
    assert len(cells) == 9516 and dual.SHIFTS <= set(cells)
    return cells


def check_ranks(d, w, mu, g, profile, J, v, anchor):
    """Direct triangular counts at the actual starting and terminal caps."""
    _, W, c, x, h, alpha = profile
    y = anchor + (h - g) * alpha
    for j in (0, J):
        caps = (W - j * w, c - 4 * j, x - j * mu)
        value = dual.local(y - j * g, caps)
        assert (
            value
            == stopped.tc.rank(
                y - j * g, caps[0], v - j * d, caps[1], ((0, 1, caps[2]),)
            )[2]
        )


def shifted():
    results = {}
    for w, lo, hi, s, j0, W0, c0, x0, h, slope in ROWS:
        J, W, c, x, v, anchor = (u * s for u in (j0, W0, c0, x0, 62000000, 19957000))
        alpha = slope * s - (38 if (w, lo) == (28, 21) else 0)
        first = dual.PROFILES[w][0]
        profile = (first, W, c, x, h, alpha)
        assert 8 == (w - 4 + 2) // 3 <= lo <= hi <= w and 0 < v <= MAX_V
        assert 0 < alpha and anchor + h * alpha < 24500000 * s
        assert (
            max(24500000 * s * A + W, 10 * K * v, ELL * (10 * v + 58 * W)) < old.budget
        )
        # Four caches in the dual calculation depend on implicit support
        # parameters. Give each row private caches and restore all on exit.
        fresh = {
            name: cache(getattr(dual, name).__wrapped__)
            for name in ("moments", "local", "contact_cost", "loss_coefficients")
        }
        with patch.multiple(
            dual,
            M=20000000 * s,
            V=v,
            ANCHOR=anchor,
            J=J,
            PROFILES={w: profile},
            **fresh,
        ):
            for d in (first, first + 1):
                cell = (d, w, 4)
                level = max(ceil(F(v, d - 1)), ceil(F(W, w - 3)))
                # The common population calculation uses the uniform total
                # cap even for smaller shifts and the full Late comparison.
                assert LATE[2] <= v and LATE[1] <= W
                assert level <= ceil(F(MAX_V, d - 1)) < K - 2600
                for mu in range(lo, hi + 1):
                    result = dual.shifted(cell, mu, A)
                    assert (cell, mu) not in results and result[0] > 0
                    results[cell, mu] = result
                    if d == first and mu in (lo, hi):
                        check_ranks(d, w, mu, result[2], profile, J, v, anchor)
                    if d == 53 and mu == 21:
                        previous = dual.shifted(cell, mu, A - 1)
                        assert previous[0] < 0
                        print("adjacent", previous, flush=True)
        print("checked weight and positive degrees", w, lo, hi, flush=True)
    assert len(results) == 82
    assert set(results) == {(t, mu) for t in dual.SHIFTS for mu in range(8, t[1] + 1)}
    for t in sorted(dual.SHIFTS):
        low = min(results[t, i] for i in range(8, t[1] + 1))
        print("minimum", t, low, flush=True)


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    assert (N, K, D) == (2**30, 2**26, K - 1)
    assert 10000 < K < A < N and 6 * A >= N and 8 * (A - K) >= N and 0 < A - D < N // 4
    assert 8**3 + 8**2 + 8 - 3 <= 600 and 4096 * 10**44 < 2**250
    for m, W, v, c, *_ in (PRIMARY, old.EARLY, dual.MIDDLE, LATE):
        assert 0 < 4 * c <= W <= v < K - 2600
        assert max(m * A + W, 10 * K * v, ELL * (10 * v + 58 * W)) < old.budget
    assert 2 * PRIMARY[2] < K - 2600
    primary()
    cells = deletions()
    shifted()
    with (
        patch.multiple(dual, A=A, LATE=LATE, V=MAX_V),
        patch.multiple(old, PRIMARY=PRIMARY, ELL=ELL),
    ):
        dual.population(cells)
    print(
        "agreements, safe errors, first failure floor, gain",
        A,
        N - A,
        N - A + 1,
        dual.A - A,
    )


if __name__ == "__main__":
    replay()
