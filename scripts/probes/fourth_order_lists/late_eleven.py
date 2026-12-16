"""Weight eleven, actual degrees 27 and 28. See late-eleven.md."""

import argparse

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--full", action="store_true", help="recompute geometric certificate arithmetic"
    )
    parser.add_argument(
        "--part", choices=("primary", "moments", "signed", "all"), default="all"
    )
    args = parser.parse_args()
    if args.part != "all" and not args.full:
        parser.error("--part only applies with --full")
import json
from fractions import Fraction as F
from itertools import combinations
from math import ceil
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import extended_higher as eh
    from . import retained_722389 as base
else:
    import extended_higher as eh
    import retained_722389 as base

nr, ep, signed, hh, pr = eh.nr, eh.ep, eh.signed, eh.base.hh, eh.base.pr
N, D = 2**30, 2**29 - 1
PARAM = {
    27: (
        722346876,
        96,
        4550000,
        F(51, 500000),
        5725269486250647643312153477,
        (244, 318),
    ),
    28: (
        722350000,
        92,
        2000000,
        F(1, 20000),
        5644188963585489400114765272,
        (3833, 5082),
    ),
}
TESTS = {
    27: [
        (97, 1, 3, (20000000, 14825864, 26905030, 2775888, 93866784), 91),
        (96, 6, 7, (20000000, 14821504, 26909072, 2774990, 93902034), 18363),
    ],
    28: [(93, 1, 3, base.DEGREE[11][0], 26630)],
}


def primary(d, A, G):
    for grade, a, b, sp, expected in TESTS[d]:
        m, W, v, c, H = sp
        assert 4 * c <= W <= v < pr.K - 2600 and H >= 3 * v and m * N + 5 < pr.B
        extra = F(8 * D, 15) if grade == 96 else 0
        assert a * D <= b * (G + extra)
        S = base.prior.surplus(sp, A)
        y, i, j, s, r, l = (ep.hl.LinearForm(e + (0,)) for e in ep.hl.I)
        x = i + j + s + r
        t = y + x
        box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, min(v // d, W // 11, c))]
        cuts = [
            t + d * l - v,
            i + 2 * j + 3 * s + 4 * r + 11 * l - W,
            r + l - c,
            3 * t + 2 * x + grade * l - H,
            b * t + (d * b + a) * l - b * (m * A + W + G) // D,
        ]
        M = ep.hl.count(box, cuts, 101)
        assert M == ep.hl.count(box, cuts, 100003) > 0
        assert (S + M - 1) // M - G == expected > 0
        print(
            "degree, grade, surplus, mass, margin", d, grade, S, M, expected, flush=True
        )


def intervals(d):
    A, _, U, V, mass, floors = PARAM[d]
    G = A - D + 4
    assert nr.A == 722000000 and nr.SPEC == (320000, 235968, 429120, 43904, 1510720)
    Z, S, J, K, ell = nr.setup(nr.SPEC)
    S += nr.m * (A - nr.A) * Z
    L = ep.mass(nr.SPEC, 1, d, 11, 1)[2]
    T = S + (int(N * ell * V) - A) * Z - N * (J * ell**2 * V / 2 + F(K * ell, 12))
    assert L == mass and 0 < V < F(1, 144) and 0 < U < G
    assert ((S - (G - U) * L) // (nr.m * Z), (T - G * L) // (nr.m * Z)) == floors
    assert min(floors) > 0
    print("degree, surplus, mass, two floors", d, S, L, floors, flush=True)


def load_rows(rows):
    result = {(r, tuple(p)): row for r, p, row in rows}
    assert len(result) == len(rows)
    return result


def split(d, cap, rows):
    cases = {
        (r, p)
        for d0 in range(22, d + 1)
        for r in range(3, min(11, (cap - 3 * d0) // 2) + 1)
        for p in nr.parts(d0 - r)
    }
    skip = cases & rows.keys()
    restored = set()
    for r, p in skip:
        slack = min(d, (cap - 2 * r) // 3) - r - sum(p)
        missing = [t for t in range(1, slack + 1) if t not in p]
        for n in range(len(missing) + 1):
            for extra in combinations(missing, n):
                if sum(extra) <= slack:
                    restored.add((r, tuple(sorted(p + extra))))
    assert set(rows) == restored
    assert len(rows) == (55 if d == 27 else 19)
    print(
        "degree, partitions, moment, signed, restored",
        d,
        len(cases),
        len(cases - skip),
        len(skip),
        len(restored),
        flush=True,
    )
    return cases - skip


def moments(d, cases, data):
    _, _, U, V, _, _ = PARAM[d]
    bank = {}
    for mod in ((nr, hh) if d == 28 else ()) + (signed, eh.base):
        record = json.loads(Path(mod.__file__).with_suffix(".json").read_text())
        bank.update(load_rows(record["moment"] if isinstance(record, dict) else record))
    extra = load_rows(data["moment"]) if d == 28 else {}
    minimum = 10**12
    states = 0
    for r, p in sorted(cases, key=lambda k: (sum(k[1]) + k[0], k)):
        ss = nr.data(r, p)
        co = extra.pop((r, p), None) or bank.get((r, p))
        B, Q, n = nr.row(r, p, co or nr.default(p, ss), ss)
        margin = (B - 2 - Q * N * V - U) // 1
        assert Q >= 0 and margin > 0, (d, r, p, margin)
        minimum = min(minimum, margin)
        states += n
    assert not extra
    print(
        "degree, moments, states, minimum", d, len(cases), states, minimum, flush=True
    )


def reserve(d, q, r, p, mu):
    assert d == 27 and r == 9 and p in ((1,) * 17, (1,) * 15 + (2,)) and mu == 96
    assert hh.BANDS[9] == (9, 5, 3, 2, 2, 1, 1, 1, 1)
    assert all(9 - loss <= 4 * j for j, loss in enumerate(hh.BANDS[9]))
    f, y, z = signed.profile(27, 11, q, (50000, 42013, 67994, 8482), 0)
    assert 5 * z >= y
    result = (
        15 * f + 8 * D * y - z * (240 * N + 15 * (N - signed.A + D) + 115 * D)
    ) // (15 * y)
    assert result == (34189135 if q == 1 else 34340813)
    return [result]


def signs(d, cap, rows):
    floors = []
    for (r, p), row in rows.items():
        low = max(3 * d, 3 * (r + sum(p)) + 2 * r)
        assert low <= cap and r + sum(p) <= d
        for q in (1, 2):
            for mu in range(low, cap + 1):
                vals = (
                    reserve(d, q, r, p, mu)
                    if row is None
                    else list(signed.signed(d, 11, q, r, p, mu, row))
                )
                assert min(vals) > 0, (d, q, r, p, mu, vals)
                floors.extend(vals)
    assert (len(floors), min(floors)) == ((520, 166503) if d == 27 else (152, 3754717))
    print("degree, signed, minimum", d, len(floors), min(floors), flush=True)


def verify(full=False, part="all"):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert part in ("all", "primary", "signed", "moments")
    assert (D, N, pr.K) == (pr.D, pr.N, D + 1)
    assert 4 * max(nr.v, nr.W) < pr.K - 2600 and ep.GRAPH == F(8, 3) * (pr.K + 80) ** 3
    data = json.loads(Path(__file__).with_suffix(".json").read_text())
    charges = {}
    if full:
        assert hh.bands(11) == (63, 170)
    for d, (A, cap, *_) in PARAM.items():
        G = A - D + 4
        assert 722000000 <= A <= 722350000 and 6 * A >= N and 10 * (A - pr.K) >= N
        assert TESTS[d][0][0] == cap + 1
        first = max(
            ceil(ep.GRAPH * ep.phi(d, 11, sp[2], sp[1])) for _, _, _, sp, _ in TESTS[d]
        )
        terminal = ceil(ep.GRAPH * ep.phi(d, 11, 4 * nr.v, 4 * nr.W)) + 2 * d
        assert terminal < first < pr.REMAINING
        for q in (1, 2):
            charges[q, 11, d] = first
        rows = load_rows(data[str(d)])
        cases = split(d, cap, rows)
        print("degree, cofactor, population", d, first, terminal, flush=True)
        if not full:
            continue
        counter = signed.dp.cached_counter()
        for cache in (signed.local_prices, signed.profile, signed.states):
            cache.cache_clear()
        try:
            with (
                patch.object(signed.dp.h.tc, "count", counter),
                patch.object(ep.hl, "count", counter),
            ):
                if part in ("all", "primary"):
                    primary(d, A, G)
                    intervals(d)
                with (
                    patch.multiple(signed, A=A, G=G),
                    patch.object(signed.tr, "BANDS", hh.BANDS),
                    patch.multiple(nr, A=A, G=G, alpha=F(A, N), BANDS=hh.BANDS),
                ):
                    if part in ("all", "signed"):
                        signs(d, cap, rows)
                    if part in ("all", "moments"):
                        moments(d, cases, data)
        finally:
            for cache in (signed.local_prices, signed.profile, signed.states):
                cache.cache_clear()
    return charges


if __name__ == "__main__":
    verify(args.full, args.part)
