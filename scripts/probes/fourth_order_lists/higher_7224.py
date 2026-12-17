"""Weight eleven and twelve terminal calculations for higher-7224.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: higher_7224.py")


import json
from fractions import Fraction as F
from itertools import combinations
from math import ceil
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import higher_weights as hh
    from . import primary_7224 as pr
    from . import signed_7225 as signed
else:
    import higher_weights as hh
    import primary_7224 as pr
    import signed_7225 as signed

A, N, G = pr.A, pr.N, pr.G
nr, ep = signed.nr, signed.ep
DEGREES = range(22, 27)


def cost(d, w):
    assert w == 11 and d in DEGREES or (d, w) == (22, 12)
    return ceil(ep.GRAPH * ep.phi(d, w, 4 * nr.v, 4 * nr.W)) + 2 * d


def grades(d, r, p, cap26):
    if d < r + sum(p):
        return range(0)
    low = max(3 * d, 3 * (r + sum(p)) + 2 * r)
    cap = cap26 if d == 26 else pr.CAPS.get((11, d), 22)
    return range(low, 3 * d + cap + 1)


def compare(skip, rows, cap26):
    for d in DEGREES:
        floors = []
        for r, p in sorted(skip):
            slack = d - r - sum(p)
            missing = [i for i in range(1, slack + 1) if i not in p]
            for t in range(len(missing) + 1):
                for extra in combinations(missing, t):
                    full = tuple(sorted(p + extra))
                    choices = grades(d, r, full, cap26)
                    if not choices:
                        continue
                    row = rows.pop((d, r, full))
                    for q in (1, 2):
                        for mu in choices:
                            vals = list(signed.signed(d, 11, q, r, full, mu, row))
                            assert min(vals) > 0, (d, q, r, full, mu, vals)
                            floors.extend(vals)
        print(
            "signed degree, branches, minimum",
            d,
            len(floors),
            min(floors, default=None),
            flush=True,
        )
    assert not rows


def intervals(source, A, variance):
    G = A - pr.D + 4
    Z, S, J, K, ell = source
    V = {}
    for d, x in zip((22, 24), variance, strict=True):
        L = ep.mass(nr.SPEC, 1, d, 11, 1)[2]
        U = G - S // L + 10000
        v = F(x, 10**7)
        T = S + (int(N * ell * v) - A) * Z - N * (J * ell**2 * v / 2 + F(K * ell, 12))
        assert 0 < v < F(1, 144) and 0 < U < G and S > (G - U) * L and T > G * L
        V[d] = U, v
        print(
            "degree, mass, cutoff, variance, floors",
            d,
            L,
            U,
            v,
            (S - (G - U) * L) // (nr.m * Z),
            (T - G * L) // (nr.m * Z),
            flush=True,
        )
    return V


def moments(choices, skip, extra, cap26):
    prices = json.loads(Path(signed.__file__).with_suffix(".json").read_text())
    bank = {(r, tuple(p)): co for r, p, co in prices["moment"]}
    used = count = checks = 0
    low = 10**10
    for d in DEGREES:
        U, v = choices[22 if d < 24 else 24]
        for r in range(3, 12):
            if not any(grades(t, r, (d - r,), cap26) for t in DEGREES):
                continue
            for p in nr.parts(d - r):
                if (r, p) in skip:
                    skip.remove((r, p))
                    continue
                ss = nr.data(r, p)
                co = extra.pop((r, p), None)
                if co is None:
                    co = bank.get((r, p))
                    used += int(co is not None)
                B, Q, c = nr.row(r, p, co or nr.default(p, ss), ss)
                gap = (B - (3 if cap26 == 13 else 2) - N * Q * v - U) // 1
                assert gap > 0, (r, p, gap)
                low = min(low, gap)
                checks += c
                count += 1
        print(
            "retained, cumulative rows, states, minimum",
            d,
            count,
            checks,
            low,
            flush=True,
        )
    assert not skip and not extra
    if cap26 == 11:
        assert (count, checks) == (1459, 722544)
    print("reused prices", used)


def verify(A=A):
    G = A - pr.D + 4
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert N == 2**30 and A in (722400000, 722394512, 722389251)
    assert (nr.A, nr.D) == (722000000, 2**29 - 1)
    assert (pr.TOP[11], pr.TOP[12]) == (26, 22)
    if A == pr.A:
        assert pr.CAPS[12, 22] == 4
    assert max(4 * nr.v, 4 * nr.W) < pr.K - 2600
    assert 6 * A >= N and 10 * (A - pr.K) >= N
    for w in (11, 12):
        hh.bands(w)
    data = json.loads(Path(__file__).with_suffix(".json").read_text())
    skip = {(r, tuple(p)) for r, p in data["skip"]}
    rows = {(d, r, tuple(p)): row for d, r, p, row in data["signed"]}
    extra = {(r, tuple(p)): co for r, p, co in data["moment"]}
    assert (len(skip), len(rows), len(extra)) == (14, 33, 7)
    cap26 = 13 if A == 722389251 else pr.CAPS[11, 26]
    variance = (2800, 1615)
    if A == 722389251:
        # At weight twelve and retained degree 22, only lengths 4,5 remain.
        assert all(
            3 * r + q < 12 or 2 * r > 10 or r in (4, 5)
            for q in (1, 2)
            for r in range(13)
        )
        assert all(r > 5 for r, _ in skip)
        variance = (2965, 1838)
        for d, r, p, row in data["additional_signed"]:
            assert (d, r, tuple(p)) not in rows
            rows[d, r, tuple(p)] = row
        assert len(rows) == 42
        # These additional retained partitions already have full degree 26.
        skip.update((6, (1,) * (20 - 2 * t) + (2,) * t) for t in (3, 4, 5))
    elif A == 722394512:
        assert all(3 * r + q < 12 or 2 * r > 7 for q in (1, 2) for r in range(13))
        variance = (2853, 1725)
    if A < pr.A:
        for key in [(25, 8, (1,) * 9 + (2,) * 3), (26, 6, (1,) * 13 + (2,) * 3)]:
            row = rows[key]
            assert row[0] == [50000, 42013, 67994, 8482]
            row[0] = [2 * a for a in row[0]]
    counter = signed.dp.cached_counter()
    for f in (signed.local_prices, signed.profile, signed.states):
        f.cache_clear()
    try:
        with (
            patch.object(signed.dp.h.tc, "count", counter),
            patch.object(ep.hl, "count", counter),
        ):
            Z, S, J, K, ell = nr.setup(nr.SPEC)
            source = Z, S + nr.m * (A - nr.A) * Z, J, K, ell
            choices = intervals(source, A, variance)
            with (
                patch.multiple(signed, A=A, G=G),
                patch.object(signed.tr, "BANDS", hh.BANDS),
                patch.multiple(nr, A=A, G=G, alpha=F(A, N), BANDS=hh.BANDS),
            ):
                compare(skip, rows, cap26)
                moments(choices, skip, extra, cap26)
    finally:
        for f in (signed.local_prices, signed.profile, signed.states):
            f.cache_clear()
    maximum = max(cost(d, w) for _, w, d in pr.TERMINAL if w >= 11)
    assert maximum < pr.REMAINING
    print("maximum charge", maximum)
    return maximum


if __name__ == "__main__":
    verify()
