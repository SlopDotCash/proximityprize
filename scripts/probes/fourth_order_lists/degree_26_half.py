"""Both last degrees at weight 11 and degree 26. See degree-26-half.md."""

import argparse
import json
from collections import Counter
from fractions import Fraction as F
from math import ceil
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import extended_higher as e
    from . import retained_722389 as base
else:
    import extended_higher as e
    import retained_722389 as base

h, nr, ep, signed = e.base, e.nr, e.ep, e.signed
hh, tc = h.hh, ep.hl
N, D, A = 2**30, 2**29 - 1, 722350000
G = A - D + 4
SPEC = (20000000, 14798000, 26910000, 2772000, 94032000)
MAXIMUM = 41585717430359245963748439981424640000
DATA = Path(__file__).with_suffix(".json")


def mass(spec, grade, height=None):
    """Count shifted supports, optionally imposing 3e >= height * D."""
    m, W, v, c, H = spec
    b, i, j, a, r, l = (tc.LinearForm(entry + (0,)) for entry in tc.I)
    x = i + j + a + r
    t = x + b
    box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, min(v // 26, W // 11, c))]
    cuts = [
        t + 26 * l - v,
        i + 2 * j + 3 * a + 4 * r + 11 * l - W,
        r + l - c,
        3 * t + 2 * x + grade * l - H,
    ]
    if height is not None:
        assert 3 * G >= D
        cuts.append(3 * t + (79 + height) * l - (3 * (m * A + W + G) // D))
    L = tc.count(box, cuts, k=100003)
    assert L == tc.count(box, cuts, k=100019) > 0
    return L


def primary():
    S = base.prior.surplus(SPEC, A)
    assert S == 62798539504580617918507135751075167587315476905
    for grade, height, margin in [(98, 0, 113011), (96, 5, 506895)]:
        L = mass(SPEC, grade, height)
        assert S > G * L and (S + L - 1) // L - G == margin
        print("grade, height, mass, margin", grade, height, L, margin, flush=True)


def intervals():
    assert nr.A == 722000000 and nr.SPEC == (320000, 235968, 429120, 43904, 1510720)
    m = nr.m
    Z, S, J, K, ell = nr.setup(nr.SPEC)
    S += m * (A - nr.A) * Z
    assert S == 1037730983552911646371057620097078892
    choices = {78: (6800000, F(152, 1000000)), 92: (4100000, F(93, 1000000))}
    for grade, (U, V) in choices.items():
        L = mass(nr.SPEC, grade)
        T = S + (int(N * ell * V) - A) * Z - N * (J * ell**2 * V / 2 + F(K * ell, 12))
        assert 0 < V < F(1, 144) and G > U > 0 and S > (G - U) * L and T > G * L
        floors = (S - (G - U) * L) // (m * Z), (T - G * L) // (m * Z)
        assert floors == {78: (295, 594), 92: (205, 554)}[grade]
        print("grade, mass, floors", grade, L, floors, flush=True)
    return choices


def exceptions_set():
    # Only the retained multiset is used to decide the branch.
    return {
        (r, tuple(x for x in p if p.count(x) >= 2))
        for r, p, _ in json.loads(DATA.read_text())
    }


def ordinary(n, low=1):
    if n == 0:
        yield ()
    for t in range(low, n + 1):
        for p in ordinary(n - t, t):
            yield (t,) + p


def enumerate_cases():
    skip = exceptions_set()
    full = set()
    retained = set()
    for r in range(3, 12):
        for t in range(r, 27):
            if 3 * t + 2 * r > 97:
                continue
            for p in ordinary(t - r):
                counts = Counter(p)
                pp = tuple(x for x in p if counts[x] >= 2)
                if r + sum(pp) < 22:
                    continue
                retained.add((r, pp))
                if (r, pp) in skip:
                    full.add((r, p))
    assert retained == {
        (r, p)
        for d0 in range(22, 27)
        for r in range(3, 12)
        if 3 * d0 + 2 * r <= 97
        for p in nr.parts(d0 - r)
    }
    assert skip <= retained
    print(
        "retained, signed retained, moment, signed full",
        len(retained),
        len(skip),
        len(retained - skip),
        len(full),
        flush=True,
    )
    return full


def verify_signed():
    full = enumerate_cases()
    records = json.loads(DATA.read_text())
    M = 10**9
    assert M == signed.M
    vals = []
    extra = []
    counts = Counter()
    for r, p, row in records:
        sp, j, vec = row
        p = tuple(p)
        full.remove((r, p))
        t = r + sum(p)
        assert t <= 26
        low = max(78, 3 * t + 2 * r)
        assert low <= 97
        for q in (1, 2):
            for mu in range(low, 98):
                if max(co[-1] for co in vec) <= M:
                    floors = list(signed.signed(26, 11, q, r, p, mu, row))
                    assert min(floors) > 0, (r, p, q, mu, floors)
                    vals.extend(floors)
                    counts[r] += len(floors)
                    continue
                assert (
                    low == 96
                    and t == 26
                    and j == -1
                    and r == 9
                    and p in ((1,) * 17, (1,) * 15 + (2,))
                )
                assert sp == [100000, 84026, 135988, 16964, 480000] and len(vec) == 1
                F0, Y, z = signed.profile(26, 11, q, tuple(sp), mu)
                co = tuple(vec[0])
                H = co[-1]
                assert 0 < z < Y and M * z <= H * Y and H > M
                bill, best = signed.local_prices(r, p, -1, False, co)
                b = max(0, max(-(-M * z * g // Y) - cost for g, cost in best.items()))
                gap = (3 * M * F0 - Y * (3 * bill + 3 * N * b + (H - M) * 5 * D)) // (
                    3 * M * Y
                )
                print("height priced", len(p), q, mu, b, gap, flush=True)
                assert gap > 0
                extra.append(gap)
    assert not full and len(extra) == 8 and min(extra) == 73040480
    assert len(records) == 57 and len(vals) == 578 and min(vals) == 1026648
    print("ordinary signed", len(records) - 2, len(vals), min(vals), counts, flush=True)
    print("height priced", len(extra), min(extra), flush=True)


def check(U, V, stronger):
    _, _, prices = e.certificates()
    bank = {
        (r, tuple(p)): co
        for r, p, co in json.loads(
            Path(signed.__file__).with_suffix(".json").read_text()
        )["moment"]
    }
    bank.update(prices)
    exceptions = exceptions_set()
    seen = set()
    nstates = nrows = used = 0
    mingap = 10**10
    for d0 in reversed(range(22, 27)):
        gap = 10**10
        for r in reversed(range(3, min(11, (97 - 3 * d0) // 2) + 1)):
            for p in nr.parts(d0 - r):
                if (r, p) in exceptions:
                    seen.add((r, p))
                    continue
                ss = nr.data(r, p)
                co = bank.get((r, p))
                B, Q, k = nr.row(r, p, co or nr.default(p, ss), ss)
                margin = (B - 2 - Q * N * V - U) // 1
                if (r, p) == (10, (1,) * 14):
                    assert 3 * d0 + 2 * r == 92
                    margin = (B - 2 - Q * N * stronger[1] - stronger[0]) // 1
                    print("degree 24 grade 92 row", margin, flush=True)
                assert margin > 0, (d0, r, p, margin)
                gap = min(gap, margin)
                nstates += k
                used += int(bool(co))
                nrows += 1
        mingap = min(mingap, gap)
        print(
            "retained",
            d0,
            "min",
            gap,
            "cumulative",
            nrows,
            nstates,
            used,
            len(seen),
            flush=True,
        )
    assert seen == exceptions
    print(
        "moment rows, states, min, signed patterns",
        nrows,
        nstates,
        mingap,
        len(seen),
        flush=True,
    )
    assert (nrows, nstates, mingap, len(seen)) == (1698, 871635, 220947, 53)


def replay():
    primary()
    hh.verify()
    counter = signed.dp.cached_counter()
    caches = signed.local_prices, signed.profile, signed.states
    for f in caches:
        f.cache_clear()
    try:
        with (
            patch.object(signed.dp.h.tc, "count", counter),
            patch.object(tc, "count", counter),
            patch.multiple(signed, A=A, G=G),
            patch.object(signed.tr, "BANDS", hh.BANDS),
        ):
            verify_signed()
            choices = intervals()
            with patch.multiple(nr, A=A, G=G, alpha=F(A, N), BANDS=hh.BANDS):
                check(*choices[78], choices[92])
    finally:
        for f in caches:
            f.cache_clear()


def verify(full=False):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, D, G) == (e.N, e.D, 185479093)
    assert 6 * A >= N and 10 * (A - D - 1) >= N and 4 * nr.v < D + 1 - 2600
    assert h.pr.rs.ap.A == 722000000 and len(h.pr.rs.TERMINAL) == 268
    assert {q for q, w, d in h.pr.rs.TERMINAL if w == 11 and d == 26} == {1, 2}
    m, W, v, _, _ = SPEC
    assert max(v, W) < D + 1 - 2600 and m * N + 5 < h.pr.B
    assert ceil(ep.GRAPH * ep.phi(26, 11, v, W)) == MAXIMUM < h.pr.REMAINING
    assert e.cost(26, 11) == 2652512529845211356183108136625766452 < MAXIMUM
    if full:
        replay()
    print("agreements, cofactor bound, remaining bound", A, MAXIMUM, e.cost(26, 11))
    return {(q, 11, 26): MAXIMUM for q in (1, 2)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--full",
        action="count",
        help="replay both cuts and all terminal comparisons",
    )
    full = parser.parse_args().full
    if full and full > 1:
        parser.error("--full may be given at most once")
    verify(bool(full))
