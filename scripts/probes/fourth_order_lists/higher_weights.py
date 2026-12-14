"""Simultaneous shortest-coefficient estimates in higher-weights.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: higher_weights.py")


import json
from itertools import product
from math import ceil, gcd
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import nine_ranges as nr
    from . import ten_ranges as ten
else:
    import nine_ranges as nr
    import ten_ranges as ten

lm = ten.lm
BANDS = {
    **ten.BANDS,
    11: (11, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1),
    12: (12, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1),
    13: (13, 7, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1),
    14: (14, 7, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1),
    15: (15, 8, 5, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1),
}


def independent(basis, row):
    """Eliminate over the integers, checking all scalars used as units."""
    while row:
        i = min(row)
        if i not in basis:
            assert 0 < abs(row[i]) < 2**200
            basis[i] = row
            return True
        other = basis[i]
        a, b = other[i], row[i]
        g = gcd(a, b)
        assert 0 < abs(a // g) < 2**200
        if a != g:
            row = {k: (a // g) * v for k, v in row.items()}
        for k, v in other.items():
            value = row.get(k, 0) - v * (b // g)
            if value:
                row[k] = value
            else:
                row.pop(k, None)
        if row:
            h = gcd(*row.values())
            assert 0 < h < 2**200
            if h > 1:
                row = {k: v // h for k, v in row.items()}
    return False


def bands(w):
    terms = sorted(
        (
            e
            for e in product(*(range(w // j + 1) for j in range(1, 5)))
            if lm.weight(e) <= w
        ),
        key=lambda e: (lm.weight(e), sum(e), e),
    )
    cols = {e: lm.expand(e) for e in terms}
    tests = targets = 0
    for r in range((w + 3) // 4, w + 1):
        band = BANDS[r]
        assert len(band) == band[0] == r and tuple(sorted(band, reverse=True)) == band
        for u, loss in enumerate(band):
            keys = [e for e in terms if lm.weight(e) > w - loss]

            def row(e, keys=keys):
                return {i: cols[f][e] for i, f in enumerate(keys) if cols[f][e]}

            basis = {}
            for e in terms:
                if lm.weight(e) < w - u or (lm.weight(e) == w and sum(e) < r):
                    independent(basis, row(e))
            for e in terms:
                if lm.weight(e) == w and sum(e) == r:
                    assert not independent(basis, row(e)), (w, r, u, loss, e)
                    targets += 1
            tests += 1
    print("weight, columns, bands, targets", w, len(terms), tests, targets, flush=True)
    return tests, targets


def cost(d, w):
    assert 3 <= d <= 21 and 11 <= w <= 15
    t = 2 if d <= 11 else 3 if d <= 14 else 4
    return ceil(nr.ep.GRAPH * nr.ep.phi(max(d, w + 1), w, t * nr.v, t * nr.W)) + d - 3


def prices():
    source = nr.setup(nr.SPEC)
    saved = json.loads(Path(nr.__file__).with_suffix(".json").read_text())["moment"]
    bank = {(r, tuple(p)): co for r, p, co in saved}
    extra = {
        (r, tuple(p)): co
        for r, p, co in json.loads(Path(__file__).with_suffix(".json").read_text())
    }
    assert len(extra) == 7 and not extra.keys() & bank.keys()
    largest = total = checks = used = 0
    floor = gap = 10**10
    with patch.object(nr, "BANDS", BANDS):
        for d in range(3, 22):
            mass = nr.ep.mass(nr.SPEC, 1, d, 11, 1)[2]
            for r in range(3, min(d, 15) + 1):
                for part in nr.parts(d - r):
                    states = nr.data(r, part)
                    co = extra.pop((r, part), None)
                    if co is None:
                        co = bank.get((r, part))
                        used += int(co is not None)
                    if co is None:
                        co = nr.default(part, states)
                    b, q, count = nr.row(r, part, co, states)
                    sc = nr.schedule(source, b - 6, q, mass)
                    assert sc, (r, part)
                    total += 1
                    checks += count
                    largest = max(largest, len(sc))
                    floor = min(floor, *(x[3] for x in sc))
                    gap = min([gap] + [x[2] for x in sc if x[2] is not None])
            assert largest == (2 if d <= 11 else 3 if d <= 14 else 4)
            print(
                "degree, partitions, local tests, sections",
                d,
                total,
                checks,
                largest,
                flush=True,
            )
    print("earlier rows, floors", used, floor, gap)
    assert not extra and (total, checks) == (981, 190959) and min(floor, gap) > 0


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert (nr.N, nr.A, nr.D, nr.G) == (2**30, 722000000, 2**29 - 1, 185129093)
    assert (
        6 * nr.A >= nr.N
        and 10 * (nr.A - nr.k) >= nr.N
        and 10000 < nr.k
        and nr.k + 1300 < nr.ep.BUDGET
    )
    assert 4 * max(nr.v, nr.W) < nr.k - 2600
    for w in range(11, 16):
        bands(w)
    prices()
    maximum = max(cost(d, w) for d in range(3, 22) for w in range(11, 16))
    print("maximum charge", maximum)
    assert maximum < nr.ep.BUDGET
    return maximum


if __name__ == "__main__":
    verify()
