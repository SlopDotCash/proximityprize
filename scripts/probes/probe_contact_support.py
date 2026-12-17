#!/usr/bin/env python3
"""Exact checks for contact-support.md. Supply --smt for real interval checks."""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from fractions import Fraction as F

if __package__:
    from . import probe_contact_discriminant as old
else:
    import probe_contact_discriminant as old

N, alt, base = old.N, old.alt, old.base
DROP = 37*38
SAMPLE = 10**6
ERRORS = {8: 714302915, 16: 823352013}
MEAN = F(4717, 1000)
LIMIT = 1245*N//1000


def common(q, smt):
    """Recheck all inherited cases at these hit counts and the smaller budget."""
    d, t = N//q-1, N-ERRORS[q]
    r, cap, divisor, _, price = old.PARAMS[q]
    top = r*t-1
    stock, degree = N//divisor, top//(d-1)
    assert cap == 6 and degree == 37 and degree+cap*stock <= N
    assert alt.raw(top+1, cap, d) == base.primary(top+1, cap, d)
    surplus = alt.raw(top+1, cap, d)-N*alt.rank(r, cap)
    assert surplus > 0
    bands = old.high(q, d, t, top, degree, stock, smt)
    cases, special = old.quadratics(q, d, t, degree, stock, smt)
    dimension = ((10000+price)*N+10000*degree)//20000
    M = dimension+10**6
    start = old.first.CONFIG[q][4]
    assert M <= N-5*stock-degree
    assert M > max(degree, start-1+(2*start-4)*d, F(N-d, t-d))
    segments = 0
    for b in range(start, degree+1):
        lo, hi = b*d-1, min(top, (b+1)*d-2)
        base.linear(q, d, t, top+1, degree, b, M, F(price, 10000))
        segments += alt.check_linear(d, t, lo, hi, b, M, degree, price, smt)
    assert (bands, cases, special, segments) == {
        8: (16, 205, 14, 36), 16: (10, 468, 40, 33)}[q]
    assert 10**6+1 > (12*degree+2)*((M-1)//999999)+5 and 6*d*M*M < 2**157
    assert t*M*(M-2) > N*(M-2)+M*(M-1)*d
    full = N-4*stock-degree
    assert full-M-DROP-SAMPLE >= stock
    gain = ERRORS[q]-old.TARGET[q][0][0]
    assert gain > 0
    print(f"1/{q} | n | {ERRORS[q]:,} | +{gain:,} | primary surplus {surplus:,} | "
          f"U={full:,} | G={full-M:,}", flush=True)
    return d, t, full, full-M


def big_component(d, t, split, smt):
    """A component of weight at least 6d-1 violates the intersection budget."""
    s = F(t, N)
    variance = F(d, N)-s*s+(s-F(d, N))/SAMPLE
    assert variance > 0 and split-DROP >= SAMPLE
    for b in range(6, 11):
        r, h = 160000, 100000
        lo, hi = b*d-1, (b+1)*d-1
        assert split > (r*t-1)//d+h*b and r*t-hi >= h*(d-1)
        delta = alt.rank(r, h-1)-alt.rank(r-1, h-1)
        start = alt.rank(r, h)-alt.rank(r, h-1)
        for o in range(b+2):
            assert alt.rank(r, h)-alt.rank(r-o, h-1) <= start+delta*o
        assert delta > 0

        def gain(w):
            return alt.lower(r*t, h, d, w, 1)-8*d*N*start

        alt.check_range(lo, hi, lambda w:
                        d*gain(w)-(hi-w)*gain(lo)-(w-lo)*gain(hi), False, smt)
        z0, z1 = [F(gain(w), 8*d*N*delta) for w in (lo, hi)]
        assert (z0, z1) == tuple(base.mean_floor(d, t, w, r, h) for w in (lo, hi))
        assert z1 >= z0 > 1 and min(s*z0-lo*F(1, N), s*z1-hi*F(1, N)) > 0

        def gap(w):
            z = z0+(z1-z0)*(w-lo)/d
            cap = ((2*b-1)*w-b*b*d+b)*F(1, N)
            return z*z-z-1+(s*z-w*F(1, N))**2/variance-cap

        assert gap(lo) > 0 and gap(lo+1) > gap(lo-1)
        assert gap(lo+1)+gap(lo-1) >= 2*gap(lo)
        if smt:
            import z3
            w = z3.Real("large_component")
            solver = z3.SolverFor("QF_NRA")
            solver.add(lo <= w, w <= hi, gap(w) <= 0)
            assert solver.check() == z3.unsat


def two_frequencies(d, t, high):
    """A pointwise quadratic bound for one marked population, in either order."""
    u, v, a, b, c, g, k = -35783916, -43831179, 29630622, 35979496, 8358027, 493829, 4258523
    scale = 10**6

    def peak(linear, cost, order):
        top = F(1) if order else F(1, SAMPLE)
        x = min(top, max(0, F(linear, 2*cost)))
        return linear*x-cost*x*x

    def allowance(i, j):
        interaction = max(0, i*(i-1)-1)+max(0, j*(j-1)-1)
        first = peak(scale*max(0, i+j-1)-u-c*j, a, i)
        second = peak(-v-c*i, b, j)
        return first+second+k*(i+j)-g*interaction

    bias = max(allowance(i, j) for i in range(7) for j in range(7))
    assert min(a, b, c, g, k) > 0 and bias <= 25264000
    bound = (N*bias + (u+v)*t + (a+b)*(d+(t-d)*F(1, SAMPLE))
             + c*high + g*(9*high-50*d+10) - k*MEAN*N)
    assert t > d and bound < LIMIT*scale
    print(f"Every sample has mean order charge below {LIMIT:,}")


def eighth(d, t, full, split, smt):
    bottom, top = 11*d-2, 12*d-3
    edge = bottom+d//10000
    assert bottom-(6*d-1) == 5*d-1 and edge-(d-1) < 11*d-1
    big_component(d, t, split, smt)
    two_frequencies(d, t, edge)

    def board(lo, hi, h, a, b, mode):
        def cost(o):
            m = max(0, a-b*max(0, o-1))
            return alt.rank(m, h)-alt.rank(m-o, h-2)
        assert 2*b*b <= (h-1)*(2*b+1) and h >= 2
        if mode == "mean":
            step = cost(5)-cost(4)
            assert step > 0
            assert all(cost(o) <= cost(4)+(o-4)*step for o in range(14))
            price = cost(4)+(MEAN-4)*step
        else:
            price = F(max(cost(o) for o in range(14)))

        def width(D):
            return a*t-b*(LIMIT if mode == "sample" else D-d+1)

        if mode == "full":
            old.population(d, width(lo), h, 11, 37, (full, 0))
        else:
            deleted = DROP+(SAMPLE if mode == "sample" else 0)
            assert split-deleted > (width(lo)-1+h)//d+9*h
        assert width(hi)-hi >= h*(d-1)

        def surplus(D):
            return (price.denominator*alt.lower(width(D), h, d, D, 2)
                    - 8*d*N*price.numerator)
        alt.check_range(lo, hi, surplus, True, smt)
        assert min(base.source(d, width(D), h, D, 2)-8*d*N*price for D in (lo, hi)) > 0

    board(bottom, top, 45000000, 111951620, 9491841, "full")
    board(edge, top, 1435000, 3570016, 302684, "far")
    board(bottom, edge, 1100000, 2694940, 220698, "mean")
    board(bottom, edge, 1000000, 2487814, 210930, "sample")


def sixteenth(d, t, full, split, smt):
    checks = old.secants(d, t, 42000000, 66212149, 37, (full, 0), smt)
    assert len(checks) == 2 and all(before > 0 >= after for _, before, after in checks)
    lo, hi = 12*d-2, 13*d-3
    cut = 827675980
    left, right = cut-d//400, cut+d//400
    # Enumerate equality at the central supporting line.
    _, b, profile, _ = old.SECANT
    seen = set()
    for o, static, hit in base.marks(profile, b+2):
        c, l = static["content"], hit["root00"]
        defect = 2*(static["disc0"]+18*c)+16-7*o
        assert defect >= 0
        if defect == 0:
            assert (o, c, l, static["disc0"]) == (4, 0, 2, 6)
            for i in range(3):
                for j in range(5):
                    if j <= i+1 and 4-j <= 3-i and (i or not j) and (2-i or j == 4):
                        seen.add((i, j))
    assert seen == {(1, 2)}
    r, h = 630598, 400000
    assert split-DROP > (r*t-1+h)//d+10*h and r*t-hi >= h*(d-1)
    assert 4*t > right
    for j, low, high, center in [(3, lo, left, False), (3, left, right, True),
                                 (4, right, hi, False)]:
        step = alt.rank(r-j, h-2)-alt.rank(r-j-1, h-2)
        origin = alt.rank(r, h)-alt.rank(r-4, h-2)
        assert step > 0
        for o in range(15):
            assert alt.rank(r, h)-alt.rank(r-o, h-2) <= origin+(o-4)*step

        def surplus(D):
            excess = 90*d+18*(D-lo)-6*N
            units = 8*excess-4*t+D if center else excess
            return ((28 if center else j)*(alt.lower(r*t, h, d, D, 2)-8*d*N*origin)
                    - 8*d*step*units)

        alt.check_range(low, high, surplus, True, smt)
    print("Single quadratic and split tests pass across band 12")


def stock_limit():
    """The ordinary mixed degree check limits the uniform secant at budget n."""
    d, t = N//16-1, N-823352014
    D = 827675981
    assert 3*t < D+2*(d-1) and 90*d+18*(D-12*d+2) == 6*N+12
    # The upper estimate for the source uses the worst rounding on its
    # positive term. Each of the other monomial sums is at least its parabola.
    def excess(r, h):
        W = r*t
        cost = (N*alt.rank(r, h) - (N-3)*alt.rank(r-4, h-2)
                - 3*alt.rank(r-5, h-2))
        return alt.parabola(W, h, d)-alt.parabola(W-D, h-2, d)+(h+1)*d*d-8*d*cost

    # On each piece the polynomial has total degree at most three before
    # cancellation. Check the quadratic interpolant on a unisolvent triangle.
    def recover(function):
        f = function(0, 0)
        a = (function(2, 0)-2*function(1, 0)+f)//2
        c = (function(0, 2)-2*function(0, 1)+f)//2
        b = function(1, 1)-function(1, 0)-function(0, 1)+f
        u, v = function(1, 0)-f-a, function(0, 1)-f-c
        for x in range(4):
            for y in range(4-x):
                assert function(x, y) == a*x*x+b*x*y+c*y*y+u*x+v*y+f
        return a, b, c, u, v, f

    # For h < floor(r/2), translate the interpolant back and put r = 2h+w.
    a, b, c, u, v, f = recover(lambda x, y: excess(x+50, y+10))
    linear_r = u-100*a-10*b
    linear_h = v-50*b-20*c
    constant = f-50*u-10*v+2500*a+500*b+100*c
    assert max(a, 4*a+b, 4*a+2*b+c) < 0
    assert linear_r < 0 and linear_h < 0 and 4*linear_r+2*linear_h+constant < 0
    for parity in (0, 1):
        coeff = recover(lambda x, y: excess(4+parity+2*x, 2+x+y))
        a, b, c, u, v, f = coeff
        assert c < 0 and 4*a*c < b*b
        x_max = F((N+2)*d, 4*t+12*d)
        for x in (0, x_max):
            assert a*x*x+u*x+f-F((b*x+v)**2, 4*c) < 0
    print("At 823,352,014 errors, the uniform secant fails under the n mixed degree check")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--smt", action="store_true", help="also check intervals with Z3")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert old.first.N == old.second.N == N
    assert old.second.radial_blocks() == 252 and old.branch.local_checks() == 308
    old.obstruction(714302916, 2*N//11)
    stock_limit()
    eighth(*common(8, args.smt), args.smt)
    sixteenth(*common(16, args.smt), args.smt)
