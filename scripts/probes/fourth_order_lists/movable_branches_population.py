"""Check the separate cofactor charge in movable-branches.md."""
if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: movable_branches_population.py")

from fractions import Fraction
from math import ceil

if __package__:
    from . import movable_branches as branch
    from . import tight_7224 as tight
else:
    import movable_branches as branch
    import tight_7224 as tight


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    hits, split = 722375000, 2600000
    k, n, D = tight.pr.K, tight.N, tight.D
    assert (k, n, D) == (2**29, 2**30, 2**29 - 1)
    assert 6 * hits >= n and 10 * (hits - k) >= n
    assert tight.pr.ep.GRAPH == Fraction(8, 3) * (k + 80) ** 3
    spec = (480000, 355147, 645868, 66492, 2256774)
    m, W, v, c, h = spec
    gap = hits - D + 4 - split
    assert 3 * gap >= D and m * n + 5 < tight.pr.B <= branch.prime // 2**128
    surplus = tight.surplus(spec, hits)
    y, i, j, a, r, step = (tight.pr.hl.LinearForm(t + (0,)) for t in tight.pr.hl.I)
    x = i + j + a + r
    t = y + x
    totals = []
    cubic_totals = []
    assert surplus == 12156041765705604665816970470487405868
    margins = []
    for d, grade, high in zip(
        range(24, 28), (94, 93, 90, 81), branch.accounting(), strict=True
    ):
        assert (1, 11, d) in tight.ref.rs.TERMINAL
        bounds = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, min(v // d, W // 11, c))]
        cuts = [
            t + d * step - v,
            i + 2 * j + 3 * a + 4 * r + 11 * step - W,
            r + step - c,
            3 * t + 2 * x + grade * step - h,
            3 * t + (3 * d + 1) * step - (3 * (m * hits + W + gap) // D),
        ]
        mass = tight.pr.hl.count(bounds, cuts)
        assert mass == tight.pr.hl.count(bounds, cuts, k=100003) > 0
        margin = (surplus - 1) // mass - gap
        assert margin > 0
        margins.append(margin)
        low = ceil(tight.pr.ep.GRAPH * tight.pr.ep.phi(d, 11, v, W))
        totals.append(high + low)
        print(
            "degree, grade, margin, low, high, combined",
            d,
            grade,
            margin,
            low,
            high,
            high + low,
        )
        # For a cubic with B independent of s use a four-coordinate
        # graph, omit the height cut and take the automatic grade 3d.
        threshold = (10, 8, 5, 3)[d - 24] * 10**6
        assert threshold <= branch.MAX_U < hits - D
        full = cuts[:3] + [3 * t + 2 * x + 3 * d * step - h]
        mass = tight.pr.hl.count(bounds, full)
        assert mass == tight.pr.hl.count(bounds, full, k=100003) > 0
        margin = (surplus - 1) // mass - (hits - D + 4 - threshold)
        assert margin == (67095, 525573, 45579, 625448)[d - 24]
        degree = (4 * (d - 1) * 8**3 - Fraction(11, 6) * 8**4) / 6
        cubic_totals.append(low + ceil(degree * (k + 4) ** 3 * (12 * threshold + 70)))
        print(
            "cubic all grades, split, margin, total",
            threshold,
            margin,
            cubic_totals[-1],
            flush=True,
        )
    assert max(cubic_totals) < tight.ref.REMAINING
    assert margins == [1191064, 1127439, 633191, 1009179]
    assert max(totals) == 122230577744353032100161440568650088448
    assert max(totals) < tight.ref.REMAINING == 146759943553630590310599705471681762236


if __name__ == "__main__":
    verify()
