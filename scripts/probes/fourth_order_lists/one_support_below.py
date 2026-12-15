"""One small support for common-cofactor survivors at 723000000 agreements."""
from collections import Counter
from fractions import Fraction as F
from math import ceil, lcm
from unittest.mock import patch

if __package__:
    from . import eight_linear as el
    from . import primary_below_half as pn
    from . import terminal_below_half as tb
else:
    import eight_linear as el
    import primary_below_half as pn
    import terminal_below_half as tb

N, D, A, G = pn.N, pn.D, pn.A, pn.G
M, nw, wc = el.nw.M, el.nw, el.wc
ALPHA = F(A, N)
V1, V2 = F(185, 100000), F(1, 400)
SPEC = (2500, 1830, 3368, 339, 11795)
GAP = 18414621
# Last degree, weight, first and last degree, minimum excess, variance, root bound for variance.
ROWS = (
    (1, 8, 3, 13, 134412084, F(4, 1000), F(1, 10)),
    (1, 8, 14, 16, 159893731, V2, F(1, 20)),
    (1, 8, 17, 18, 169415095, V1, F(1, 20)),
    (1, 9, 3, 10, 150317748, F(4, 1000), F(1, 10)),
    (1, 9, 11, 17, 167714474, V1, F(1, 20)),
    (1, 10, 3, 7, 166753469, F(4, 1000), F(1, 10)),
    (1, 10, 8, 11, 176841000, V1, F(1, 20)),
    (2, 8, 12, 20, 160067680, V2, F(1, 20)),
    (2, 9, 11, 16, 171726172, V1, F(1, 20)),
)


def newton():
    """Reuse length-eight and length-nine rows, checking all local states again."""
    prices = el.ranges.prices
    prices.bands()
    tb.nine.nine.bands(last=2)
    tb.ten()
    loss = {**prices.LOSS, 10: tb.BANDS[10]}
    for r in loss:
        assert len(loss[r]) == r and all(x <= y for x, y in zip(loss[r], tb.BANDS[r], strict=True))
    assert not nw.ROWS.keys() & prices.EXTRA.keys()
    rows = {**nw.ROWS, **prices.EXTRA}
    moment = ALPHA**2 + V1
    margins, count, inherited = [], 0, 0
    results = [[] for _ in ROWS]
    nw.polygons.cache_clear()
    try:
        with patch.multiple(
            nw, LO=A, HI=A, GAP=GAP, Q=moment.numerator, DEN=moment.denominator,
            SCALE=lcm(*range(1, 16)), LOSS=loss
        ):
            for r in range(3, 11):
                limit = 18 if r <= 8 else 17 if r == 9 else 11
                for total in range(limit - r + 1):
                    for part in nw.parts(total):
                        if 1 in Counter(part).values():
                            continue
                        assert sum(part) == total and all(1 <= i <= 7 for i in part)
                        key = "".join(map(str, part))
                        if (r, key) in rows:
                            row = rows[r, key]
                        else:
                            assert r in (9, 10)
                            c, s, *rest = rows[r - 1, key]
                            row = (c, s + M, *rest)
                            inherited += 1
                        margin, tests = nw.check_row(r, part, row)
                        margins.append((margin, r, part))
                        count += tests
                        for i, (q, w, _, hi, low, variance, _) in enumerate(ROWS):
                            if (q, w) == (2, 8) or r > w or r + total > hi:
                                continue
                            # Transfer the floored reference margin at fixed polygon prices.
                            change = GAP - (G - low + w - 8) - row[2] * N * (variance - V1) / M
                            results[i].append(margin + change // 1)
    finally:
        nw.polygons.cache_clear()
    assert len(margins) == len(rows) + inherited == 407
    assert (inherited, count, min(margins)[0]) == (14, 392320, 1191787)
    print("Newton rows, inherited, states, minimum", len(margins), inherited, count, min(margins))
    for i, values in enumerate(results):
        if ROWS[i][:2] != (2, 8):
            assert min(values) > 0
            print("Newton row, count, minimum", i + 1, len(values), min(values))


def layers():
    """Two nonlinear layers, each of degree at most eighteen."""
    prices = {0: 0, 2: 6720, 3: 6900, 4: 9700, 5: 8965, 6: 8646, 7: 8910}
    peak, tests = (F(-100),), 0
    for u in (0, *range(2, 19)):
        s = F(prices.get(u, 9400), 10000)
        assert 0 <= s <= 1
        h = F(3 * (u + 1), 4)
        for b in range(u + 1):
            for y in range(min(b, u - b) + 1):
                cost = F(b * (b - 1) + y * y, 2 * (u - 1)) if u else F(0)
                for lo, hi, slope, offset in (
                    (F(0), F(4, 5), F(y - 1, 4), 0),
                    (F(4, 5), F(1), 1 - y, y - 1),
                ):
                    p = min(hi, max(lo, ALPHA + (b + 1 + slope - h) / 22))
                    beta = min(p / 4, 1 - p)
                    assert beta * (y - 1) == slope * p + offset
                    value = (
                        p * (b + 1) + beta * (y - 1) - s * (cost - F(u, 4))
                        - F(u, 2) - h * (p - ALPHA) - 11 * (p - ALPHA) ** 2
                    )
                    peak = max(peak, (value, u, b, y, p))
                    tests += 1
    assert tests == 1426 and peak[0] == F(312045059681, 576716800000)
    assert peak[0] + F(18, N) < F(542, 1000)
    bound = 10 + 2 * N * (F(42, 1000) + 11 * V2)
    assert ceil(bound) == 149250124
    assert bound < pn.EXCESS[2, 8]
    print("layer tests, maximum, ceiling", tests, peak, ceil(bound))


def replay():
    assert (N, D, A, G) == (2**30, 2**29 - 1, 723000000, 186129093)
    assert (nw.N, nw.D, M, tb.A) == (N, D, 10**8, A)
    assert wc.h.A == wc.p.A == A and wc.h.gamma == G and 0 < V1 < V2 == F(1, 20)**2
    assert pn.LOW == {(1, 8): 17, (1, 9): 11, (1, 10): 8, (2, 8): 12, (2, 9): 11}
    triples = set()
    for q, w, d, hi, low, variance, root in ROWS:
        assert 0 < variance <= root**2 and hi <= pn.TOP[q, w]
        if hi < pn.LOW[q, w]:
            assert q == 1 and w in (8, 9, 10)
            source = pn.T_ROW if w == 10 else pn.L_ROW
            assert low == ceil(pn.threshold(d, w, q, row=source))
        else:
            assert low == pn.EXCESS[q, w] and d == pn.LOW[q, w]
        triples.update((q, w, i) for i in range(d, hi + 1))
    signed = {(1, 8, d) for d in range(19, 22)}
    extra = {(1, w, d) for w in (8, 9, 10) for d in range(3, pn.LOW[1, w])}
    assert triples.isdisjoint(signed) and triples | signed == pn.TERMINAL | extra
    assert len(triples) == 55 and len(extra) == 27
    newton()
    layers()
    wc.support(SPEC)
    m, W, v, c, _ = SPEC
    z, t, u, rank, cost = pn.source(SPEC)
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    tuples = wc.h.tc.count(box, [wc.weight - W])
    scale = round(F(7 * z, 9 * tuples))
    assert 0 < scale * A < m * N and m + scale < pn.B
    print("source, tuples, scale", z, t, u, rank, tuples, scale)
    charges, floors = [], []
    for q, w, d, hi, low, V, root in ROWS:
        mass = pn.ep.mass(SPEC, 1, d, w, q)[2]
        cutoff = (m - 1) * A + int(N * scale * V)
        debit = tuples * N * (9 * scale**2 * V / 14 + 3 * scale * root)
        margin = (cutoff * z - cost - debit - G * mass) // (m * z)
        assert margin > 0
        floors.append(margin)
        exceptions = hi - (2 if (q, w) == (2, 8) else 3)
        charge = ceil(pn.ep.phi(max(hi, w + 1), w, v, W) * pn.GRAPH) + exceptions
        charges.append(charge)
        print("last, weight, d, mass, cutoff, floor, exceptions, charge",
              q, w, d, mass, cutoff, margin, exceptions, charge)
    assert floors == [199998, 169835, 45371, 580165, 22499, 876487, 161768, 105160, 41572]
    assert max(charges) == 1910322867520352479145748591274681
    assert max(charges) + pn.DISCARDED < pn.B
    print("max, including earlier charges", max(charges), max(charges) + pn.DISCARDED)


def isolated():
    """Reprice the remaining isolated and split cases of the primary comparison."""
    graph = pn.isolated_low.graph
    k = pn.K
    low = {
        (d, w): graph(d, w, 1) * (k + 4)**4
        for w in range(4, 8)
        for d in range((w + 3) // 4, pn.TOP[1, w] + 1)
    }
    split = max(
        score + score2
        for (d, w), score in low.items()
        for (i, j), score2 in low.items()
        if w + j <= 11 and d + i <= pn.TOP[2, w + j]
    )
    other = max(score for (d, w), score in low.items() if w <= 6)
    high = graph(4, 11, 1) * (k + 4)**4
    assert pn.TOP[1, 11] == 4 and pn.TOP[1, 7] == 24
    paired = pn.sixteen_base.test(24, 7)[3]
    base = max(ceil(split), ceil(other), ceil(high))
    assert base < paired < ceil(max(low.values()))
    a = pn.DISCARDED + paired
    b = pn.DISCARDED + ceil(max(low.values()))
    assert a == 112254651286743654380893261806939618196
    assert a < 145359582759600281199703239634715861435
    assert b == 152980723141033726323902876210672078952 < pn.B
    assert 179375697895829299416361644045866666 < paired  # Signed bound, eight-linear.md.
    assert 1910322867520352479145748591274681 < paired
    print("split and other isolated, paired, graph only", pn.DISCARDED + base, a, b)


if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with wc.parameters(A):
        replay()
    isolated()
