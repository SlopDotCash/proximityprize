"""Exact moment and signed comparisons for signed-7224.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: signed_7224.py")


import json
from fractions import Fraction
from functools import cache
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import primary_7224 as pr
    from . import signed_7225 as old
else:
    import primary_7224 as pr
    import signed_7225 as old

A, N, D, G = pr.A, pr.N, pr.D, pr.G
TOP = {9: 24, 10: 25}
LOW = {9: 24, 10: 22}
nr, tr = old.nr, old.tr


def cost(d, w, q):
    assert LOW[w] <= d <= TOP[w] and 1 <= q <= w - 8
    return old.cost(d, w, q)


def verify(A=A):
    G = A - D + 4
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, D) == (2**30, 2**29 - 1) and nr.A <= A <= pr.A
    assert (old.N, old.D, nr.A) == (N, D, 722000000)
    assert 6 * A >= N and 10 * (A - pr.K) >= N and nr.v < pr.K - 2600
    assert all((w, d) not in pr.CAPS for w in TOP for d in range(LOW[w], TOP[w] + 1))
    nr.nm.bands(2)
    tr.bands()
    base = json.loads(Path(old.__file__).with_suffix(".json").read_text())
    more = json.loads(Path(__file__).with_suffix(".json").read_text())
    un = {
        (r, tuple(p))
        for data in (base, more)
        for r, p in data["signed_patterns"]
        if r + sum(p) <= TOP[10]
    }
    moment = {
        (r, tuple(p)): co
        for r, p, co in base["moment"]
        if r + sum(p) <= TOP[10] and (r, tuple(p)) not in un
    }
    extra = {}
    for w, d, q, r, p, lo, hi, *row in more["signed"]:
        if d > TOP[w]:
            continue
        for mu in range(lo, hi + 1):
            key = (w, d, q, r, tuple(p), mu)
            assert key not in extra
            extra[key] = row
    counter = old.dp.cached_counter()
    # The original memoization keys omit A. Isolate both A-dependent caches.
    with (
        patch.object(old.dp.h.tc, "count", counter),
        patch.object(old.ep.hl, "count", counter),
        patch.multiple(
            old,
            A=A,
            G=G,
            TOP=TOP,
            LOW=LOW,
            CAPS={},
            profile=cache(old.profile.__wrapped__),
            local_prices=cache(old.local_prices.__wrapped__),
        ),
    ):
        Z, S, J, L, ell = nr.setup(nr.SPEC)
        src = Z, S + nr.m * (A - nr.A) * Z, J, L, ell
        old.comparisons(un, extra)
        with patch.multiple(nr, A=A, G=G, alpha=Fraction(A, N), BANDS=tr.BANDS):
            old.moments(src, moment, un)
    charge = max(
        cost(d, w, q)
        for w in TOP
        for d in range(LOW[w], TOP[w] + 1)
        for q in range(1, w - 7)
    )
    assert charge < pr.REMAINING
    print("maximum population charge", charge)
    return charge


if __name__ == "__main__":
    verify()
