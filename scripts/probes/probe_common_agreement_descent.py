"""Exact common-agreement descent and production budget certificates."""

from argparse import ArgumentParser
from fractions import Fraction
from math import comb, factorial

B = 154095187621958656428822154526901524485
D, E, G = 536870911, 524287869, 12583044


def ball(c, a, radius):
    return sum(comb(c, j) * comb(a, j) for j in range(radius + 1))


def packing(d, c, gap):
    if gap > c:
        return 1
    n = d + c + gap
    return min(comb(n, d + 1) // comb(d + gap, d + 1),
               comb(n, c - gap + 1) // comb(c, gap - 1),
               comb(n, c) // ball(c, d + gap, (gap - 1) // 2))


def independent_packing(d, c, gap):
    if gap > c:
        return 1
    n = d + c + gap
    hits = Fraction(factorial(n) * factorial(gap - 1),
                    factorial(c + gap - 1) * factorial(d + gap))
    errors = Fraction(factorial(n) * factorial(gap - 1),
                      factorial(c) * factorial(d + 2 * gap - 1))
    term = 1
    volume = 1
    for j in range(1, (gap - 1) // 2 + 1):
        numerator = term * (c - j + 1) * (d + gap - j + 1)
        assert numerator % (j * j) == 0
        term = numerator // (j * j)
        volume += term
    sphere = Fraction(factorial(n), factorial(c) * factorial(n - c) * volume)
    return min(hits, errors, sphere).__floor__()


def rank_cap(r, d, c, gap):
    s = 133 - r
    return min(comb(133, r),
               comb(r + c + gap - 1, r) // comb(r + gap - 1, r),
               comb(s + d + 2 * gap - 1, s) // comb(s + gap - 1, s))


def inactive_example():
    """Characteristic-zero counterexample to keeping every palette fibre.

    It has A>D and both ratio fields Q(X^2). The example is a control for
    the descent, not evidence about production list size.
    """
    import sympy as sp
    x, t = sp.symbols("x t")
    F = x*x - 1
    p = [sp.Integer(0), t - 4, sp.Rational(12, 7) * (t - 9)]
    polys = [sp.expand(F * v.subs(t, x*x)) for v in p]
    grid = [i for i in range(-5, 6) if i]
    y = {i: (180 if abs(i) == 4 else 0) for i in grid}
    marks = [{4, 9, 25}, {1, 4, 16}, {1, 9, 16}]
    palette = {1, 4, 9, 16, 25}
    locators = []
    for f, S in zip(polys, marks, strict=True):
        hit = {i for i in grid if i*i in S}
        assert len(hit) == 6
        assert all(f.subs(x, i) == y[i] for i in hit)
        locators.append(sp.prod(x - i for i in grid if i not in hit).expand())
    assert max(sp.degree(f, x) for f in polys if f) == 4
    assert sp.gcd(polys[1], polys[2]) == F
    assert sp.gcd(sp.gcd(locators[0], locators[1]), locators[2]) == 1
    Q = [sp.prod(t - a for a in palette - S) for S in marks]
    assert all(sp.expand(v.subs(t, x*x) - w) == 0
               for v, w in zip(Q, locators, strict=True))
    assert sp.cancel(Q[1]/Q[2] - (t - 9)/(t - 4)) == 0
    assert sp.cancel(p[1]/p[2] - sp.Rational(7, 12)*(t - 4)/(t - 9)) == 0
    assert set.intersection(*marks) == set()  # common marked divisor is 1
    assert set.union(*(palette - S for S in marks)) == palette
    assert [f for f in palette if F.subs(x, sp.sqrt(f)) == 0] == [1]
    # Both marked candidates at the inactive fibre demand different values.
    assert 1 in marks[1] & marks[2]
    assert p[1].subs(t, 1) != p[2].subs(t, 1)
    for f, S in zip(p, marks, strict=True):
        assert len(S - {1}) >= 2  # d + ceil(g/h) = 1+1
        for tau in S - {1}:
            site = int(sp.sqrt(tau))
            assert f.subs(t, tau) == sp.Rational(y[site], F.subs(x, site))
    assert (5 - 1 - 2) * 2 - (6 - 4) == sp.degree(F, x) == 2
    print("inactive-fibre control: Q, n=10, D=4, A=6, h=2; all assertions passed")


def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--full", action="store_true", help="also enumerate all feasible low-degree triples")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    boundaries = [(186, 17, 16068612283150663260179209009122267408),
                  (140, 3, 144749950953333286719520525668158497445),
                  (142, 4, 83645778279028818780219197507736072510),
                  (134, 2, 86218923998960285726185640663701108500)]
    checked = 0
    for total, gap, expected in boundaries:
        vals = []
        for d in range(1, total):
            c = total - d
            value = packing(d, c, gap)
            assert value == independent_packing(d, c, gap)
            vals.append((value, d))
            checked += 1
        assert max(vals)[0] == expected < B
        print("packing boundary", total, gap, max(vals))
    assert checked == 598
    assert packing(67, 68, 2) == 168742751255107987778391896727529312350 > B
    for total, gap, expected in [(186, 10, 62001106927676536445469462627786083020),
                                 (145, 3, 141796436291674124915587402575207279900),
                                 (136, 2, 86218923998960285726185640663701108500)]:
        rows = [(rank_cap(r, d, total-d, gap), r, d)
                for r in range(1, 133)
                for d in range(max(1, r-1), total-(133-r)+1)]
        assert max(rows)[0] == expected < B
        print("rank boundary", total, gap, "cases", len(rows), "maximum", max(rows))
    tight = [(r, d, 137-d) for r in range(1, 133)
             for d in range(max(1, r-1), 137-(133-r)+1)
             if rank_cap(r, d, 137-d, 2) > B]
    assert tight == [(66, 67, 70), (67, 68, 69)]
    for r, d, c in tight:
        assert 61 <= r <= 72  # Neither new exclusion in 0676f5bb03 removes these.
        assert rank_cap(r, d, c, 2) == 161612775849962579844093647570028073800
        low, high = (G+1)//2, min(D//d, E//c)
        assert (low, high) in [(6291522, 7489826), (6291522, 7598374)]
        assert 2**22 < low <= high < 2**23
        print("unexcluded tight profile", r, 133-r, d, c, "height", low, high)
    assert rank_cap(68, 91, 95, 9) > B
    assert 186+16 == 202 and 186+9 == 195
    inactive_example()
    if args.full:
        survivors = []
        for d in range(1, 186):
            for c in range(1, 187-d):
                for gap in range(1, c+1):
                    lo = (G+gap-1)//gap
                    hi = min(D//d, E//c, (G-1)//(gap-1) if gap > 1 else D)
                    if lo <= hi and packing(d, c, gap) > B:
                        survivors.append((d+c+gap, d, c, gap))
        assert len(survivors) == 18258
        assert max(v[0] for v in survivors) == 202
        assert max(v[3] for v in survivors) == 16
        print("full arithmetic search: 18258 unexcluded triples; maximum quotient length 202")


if __name__ == "__main__":
    main()
