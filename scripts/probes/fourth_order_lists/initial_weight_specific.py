"""Degree 22 at weights 13 through 15. See initial-degree-bridge.md."""

from contextlib import contextmanager
from functools import cache
from itertools import product

if __package__:
    from . import twelve_weight_specific as t
else:
    import twelve_weight_specific as t
c = t.c
A, N, D, M, G, F = t.A, t.N, t.D, t.M, t.G, t.F
BANDS = {
    13: {
        4: (4, 3, 2, 1),
        5: (5, 3, 2, 1, 1),
        6: (6, 4, 2, 2, 1, 1),
        7: (7, 4, 3, 2, 1, 1, 1),
        8: (8, 5, 3, 2, 2, 1, 1, 1),
        9: (9, 5, 4, 3, 2, 1, 1, 1, 1),
        10: (10, 6, 4, 3, 2, 2, 1, 1, 1, 1),
        11: (11, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1),
        12: (12, 8, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1),
        13: (13, 9, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1),
    },
    14: {
        4: (4, 3, 2, 1),
        5: (5, 3, 2, 1, 1),
        6: (6, 4, 2, 2, 1, 1),
        7: (7, 4, 3, 2, 1, 1, 1),
        8: (8, 5, 3, 2, 2, 1, 1, 1),
        9: (9, 5, 4, 3, 2, 1, 1, 1, 1),
        10: (10, 6, 4, 3, 2, 2, 1, 1, 1, 1),
        11: (11, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1),
        12: (12, 8, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1),
        13: (13, 9, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1),
        14: (14, 10, 6, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1),
    },
    15: {
        4: (4, 3, 2, 1),
        5: (5, 3, 2, 1, 1),
        6: (6, 4, 3, 2, 1, 1),
        7: (7, 4, 3, 2, 1, 1, 1),
        8: (8, 5, 3, 2, 2, 1, 1, 1),
        9: (9, 5, 4, 3, 2, 1, 1, 1, 1),
        10: (10, 6, 4, 3, 2, 2, 1, 1, 1, 1),
        11: (11, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1),
        12: (12, 8, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1),
        13: (13, 9, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1),
        14: (14, 10, 6, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1),
        15: (15, 11, 7, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1),
    },
}


@contextmanager
def parameters(w):
    old = c.BANDS.copy()
    c.BANDS.update(BANDS[w])
    c.states.cache_clear()
    c.local_prices.cache_clear()
    try:
        with c.marking(A):
            yield
    finally:
        c.BANDS.clear()
        c.BANDS.update(old)
        c.states.cache_clear()
        c.local_prices.cache_clear()


def bands(w):
    terms = sorted(
        (
            e
            for e in product(*(range(w // j + 1) for j in range(1, 5)))
            if c.weight(e) <= w
        ),
        key=lambda e: (c.weight(e), sum(e), e),
    )
    cols = {e: c.expand(e) for e in terms}
    tests = targets = 0
    for r, band in BANDS[w].items():
        c.require(
            len(band) == band[0] == r and tuple(sorted(band, reverse=True)) == band,
            "band shape",
        )
        for u, loss in enumerate(band):
            keys = [e for e in terms if c.weight(e) > w - loss]

            def row(e):
                return {i: cols[f][e] for i, f in enumerate(keys) if cols[f][e]}

            basis = {}
            for e in terms:
                if c.weight(e) < w - u or (c.weight(e) == w and sum(e) < r):
                    c.independent(basis, row(e))
            for e in terms:
                if c.weight(e) == w and sum(e) == r:
                    c.require(
                        not c.independent(basis, row(e)), ("band", w, r, u, loss, e)
                    )
                    targets += 1
            tests += 1
    return {"columns": len(terms), "bands": tests, "targets": targets}


@cache
def mass(w, d, grade):
    ans = c.mass(c.SPEC, d, w, grade)
    c.require(ans == c.mass(c.SPEC, d, w, grade, 100003) > 0, "mass specializations")
    return ans


@cache
def price_bank():
    return c.moment_bank(True)


@cache
def options(w, r, part):
    prices = price_bank()
    states = c.data(r, part)
    out = []
    for rr in [r] + list(range(3, r)):
        if rr not in c.BANDS:
            continue
        if any(
            (c.BANDS[rr] + (0,) * 40)[h] > (c.BANDS[r] + (0,) * 40)[h]
            for h in range(r + 1)
        ):
            continue
        co = prices.get((rr, part)) or c.default(part, c.data(rr, part))
        co = co.copy()
        co[1] += (r - rr) * M
        B, Q, n = c.row(r, part, co, states)
        out.append((B, Q, n))
    return out


def moments(weights=(13, 14, 15), degrees=(22,)):
    c.require(degrees == (22,) and weights == (13, 14, 15), "boundary scope")
    source = t.source_check()
    results = []
    for w in weights:
        bcheck = bands(w)
        with parameters(w):
            for d in degrees:
                count = checks = sections = 0
                least = 10**20
                for r in range((w + 3) // 4, w + 1):
                    for d0 in range(r, d + 1):
                        for part in c.parts(d0 - r):
                            L = mass(w, d, max(3 * d, 3 * d0 + 2 * r))
                            best = None
                            for B, Q, n in options(w, r, part):
                                seq = t.schedule(B - (w - 9), Q, L, source)
                                if seq and (best is None or len(seq) < len(best[0])):
                                    best = (seq, B, Q, n)
                            c.require(best is not None, ("moment", w, d, d0, r, part))
                            seq, B, Q, n = best
                            c.require(seq[-1][1] == 0, "range coverage")
                            previous = seq[0][1]
                            for pr, end in seq[1:]:
                                least = min(
                                    least,
                                    (B - (w - 9) - N * Q * F(pr, 10**7) - previous)
                                    // 1,
                                )
                                previous = end
                            count += 1
                            checks += n
                            sections = max(sections, len(seq))
                cost = (
                    c.charge(d, w, sections * c.SPEC[2], sections * c.SPEC[1]) + 2 * d
                )
                c.require(cost < c.REMAINING < c.BUDGET < c.P_BLS, "regular charge")
                c.require(sections * max(c.SPEC[1:3]) < D + 1 - 2600, "combined degree")
                rec = {
                    "w": w,
                    "d": d,
                    "q": list(range(1, 3 if w == 13 else 4)),
                    "patterns": count,
                    "states": checks,
                    "sections": sections,
                    "moment_floor": int(least),
                    "charge": cost,
                    "bands": bcheck,
                }
                results.append(rec)
                print("PASS initial subcases", rec, flush=True)
    return results
