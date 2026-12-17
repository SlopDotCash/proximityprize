#!/usr/bin/env python3
"""Half-rate contact proof and a uniform obstruction for the high-weight test."""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from fractions import Fraction as F

if __package__:
    from . import probe_contact_components as comp
else:
    import probe_contact_components as comp

branch, base, alt, N = comp.previous, comp.base, comp.alt, comp.N
ERRORS = 324049861
D = N//2-1
T = N-ERRORS
MINIMUM = 11*D-2
CUT = MINIMUM+D//100
L, B = N//400, 37
M = ((10000+9587)*N+10000*B)//20000+1000000
U = N-4*L-B
G = U-M


def check_interval(lo, hi, poly, smt):
    """Strict positivity, with optional independent real arithmetic."""
    alt.check_range(lo, hi, poly, True, smt)


def board(v, h, a, b, c, cap, mean=0):
    """Free local orders and a supporting line in the received order."""
    assert h >= v >= 2 and min(a, b, c) >= 0
    assert v*(b+c)**2 <= (h-v+1)*(2*(b+c)+1)
    prices = []
    for o in range(cap+v+1):
        m = max(0, a-b*max(0, o-1)-c*max((o+1)//2, o-v))
        prices.append(alt.rank(m, h)-alt.rank(m-o, h-v))
    rebate = prices[8]-prices[9] if mean else 0
    assert rebate >= 0
    price = max(p+o*rebate for o, p in enumerate(prices))-mean*rebate

    def width(weight):
        return a*T-b*(weight-D+1)-c*(weight-v*(D-1))

    def margin(weight):
        return alt.lower(width(weight), h, D, weight, v)-8*D*N*price
    return width, margin


def higher(smt):
    top = 27*T-1
    assert branch.PARAMS[2] == (27, 6, 400, 12, 9700)
    assert set(branch.BOARDS[2]) == set(range(2, 7))
    count = 0
    for v, entries in branch.BOARDS[2].items():
        lo = 12*D-2 if v == 2 else v*(D-1)
        for h, a, b, c, _ in entries:
            width, margin = board(v, h, a, b, c, B)
            assert lo <= top and margin(lo) > 0
            hi, stop = lo, top+1
            while hi+1 < stop:
                mid = (hi+stop)//2
                if margin(mid) > 0 and width(mid)-mid >= h*(D-1):
                    hi = mid
                else:
                    stop = mid
            assert width(hi)-hi >= h*(D-1)
            assert L-B*(B+1) > v*((width(lo)-1)//D)+h*B
            check_interval(lo, hi, margin, smt)
            count += 1
            lo = hi+1
        assert lo == top+1
    assert count == 28


def linear_floor(h, smt):
    """The linear quotient, with one common cap on the entire active band."""
    r = 150000
    lo, hi = D-1, 11*D-2
    assert r*T-hi >= h*(D-1) and G > (r*T-1)//D+11*h
    delta = alt.rank(r, h-1)-alt.rank(r-1, h-1)
    origin = alt.rank(r, h)-alt.rank(r, h-1)
    assert delta > 0
    for o in range(13):
        assert alt.rank(r, h)-alt.rank(r-o, h-1) <= origin+o*delta

    def value(weight):
        return (alt.lower(r*T, h, D, weight, 1)-8*D*N*origin)*F(1, 8*D*N*delta)

    for w in (lo, hi):
        assert value(w) == base.mean_floor(D, T, w, r, h)
    alt.check_range(lo, hi, lambda w: (value(w)-min(value(lo), value(hi)))*8*D*N*delta,
                    False, smt)
    return value


def split(smt):
    # The upper part of the interval can keep the old price.
    for lo, hi, h, a, b, lower in (
            (CUT, 12*D-3, 810000, 3140573, 143204, 0),
            (MINIMUM, CUT, 440000, 1712126, 82992, F(8158, 1000))):
        width, margin = board(2, h, a, b, 0, 11, lower)
        assert width(hi)-hi >= h*(D-1)
        assert (width(lo)-1+h)//D+9*h+B*(B+1) < G
        check_interval(lo, hi, margin, smt)
    small, large = linear_floor(45500, smt), linear_floor(75500, smt)
    pivot = 5*D-1+D//100
    for total in (MINIMUM, CUT):
        for weight in (D-1, pivot):
            assert D-1 <= total-weight <= 11*D-2
            assert small(weight)+large(total-weight) > F(8158, 1000)
    # If both component weights exceed pivot, both jet degrees are at most 5.
    assert CUT-pivot == 6*D-1
    z = linear_floor(57000, smt)
    low, high = 5*D-1, 6*D-1
    slope = (z(high)-z(low))/D
    s = F(T, N)
    variance = F(D, N)-s*s+(s-F(D, N))/(G-B*(B+1))
    assert variance > 0 and G-B*(B+1) > 0

    def rank(total):
        mean = 2*z(low)+slope*(total-2*low)
        gap = s*mean-total*F(1, N)
        return (4*N+9*total-50*D+10
                + N*(mean-mean**2/2-gap**2/(2*variance)))/2+5

    for total in (MINIMUM, CUT):
        mean = 2*z(low)+slope*(total-2*low)
        assert mean > 1 and s*mean > F(total, N)
    # The upper estimate is a concave quadratic decreasing from the left.
    start = rank(MINIMUM)
    twice_slope = rank(MINIMUM+1)-rank(MINIMUM-1)
    twice_curve = rank(MINIMUM+1)+rank(MINIMUM-1)-2*start
    assert twice_slope < 0 and twice_curve < 0
    assert start < 1051932177 < U-2000000
    if smt:
        import z3
        w = z3.Real("component_weight")
        solver = z3.SolverFor("QF_NRA")
        solver.add(w >= MINIMUM, w <= CUT, rank(w) >= U-2000000)
        assert solver.check() == z3.unsat
    print(f"Balanced split has cofactor rank sum at most {start.numerator//start.denominator:,}")


def verify(smt):
    assert comp.first.N == comp.second.N == N
    assert comp.second.radial_blocks() == 252 and branch.local_checks() == 308
    assert 6*L+B <= N and G >= L and M <= N-5*L-B
    assert (27*T-1)//(D-1) == B
    assert base.primary(27*T, 6, D) == alt.raw(27*T, 6, D)
    surplus = base.primary(27*T, 6, D)-N*alt.rank(27, 6)
    assert surplus > 0
    higher(smt)
    assert branch.quadratics(2, D, T, B, L, U, (), smt, set()) == (191, 8)
    pieces = 0
    for b in range(2, B+1):
        base.linear(2, D, T, 27*T, B, b, M, F(9587, 10000))
        pieces += alt.check_linear(D, T, b*D-1, min(27*T-1, (b+1)*D-2),
                                   b, M, B, 9587, smt)
    assert pieces == 43 and 6*D*M*M < 2**157
    assert G > max(B, F(N-D, T-D))
    assert T*G*(G-2) > N*(G-2)+G*(G-1)*D
    assert 1000001 > (12*B+2)*((M-1)//999999)+5
    # One irreducible quadratic carries U or more, at the smaller budget.
    h, a, b = 48000000, 181954946, 8321784
    width, margin = board(2, h, a, b, 0, 11)
    assert width(12*D-3)-(12*D-3) >= h*(D-1)
    assert 2*((width(MINIMUM)-1)//D)+11*h+B*(B+1) < U
    check_interval(MINIMUM, 12*D-3, margin, smt)
    split(smt)
    print(f"Half rate safe through {ERRORS:,} at budget n, primary surplus {surplus:,}")


def unclipped(m, h):
    return ((m+2*h+1)*(m*(h+1)-h*(h+1))
            - 4*(m*h*(h+1)//2-h*(h+1)*(2*h+1)//3))//2


def lower_local(o, m, h):
    """Twice a lower bound for C(m,h)-C(m-o,h-2)."""
    if o == 8:
        return 2*m*m+12*m*h-4*h*h-12*m-36*h+42
    assert o == 9
    return 2*m*m+14*m*h-5*h*h-14*m-49*h+56


def local_bounds():
    for o in (8, 9):
        for m in range(o, o+4):
            for h in range(2, 6):
                assert lower_local(o, m, h) == 2*(unclipped(m, h)-unclipped(m-o, h-2))
        for m in range(o):
            def diff(h):
                return 2*alt.rank(m, h)-lower_local(o, m, h)
            assert all(diff(h) >= 0 for h in range(2, 5))
            assert diff(5) >= diff(4) and diff(6)+diff(4) > 2*diff(5)
    for m in range(36):
        for h in range(19):
            z = max(0, 2*h-m)
            k = z//2
            correction = k*(k+1)*((2*k+1) if z%2 == 0 else 2*(k+2))//6
            assert unclipped(m, h)-alt.rank(m, h) == correction


def obstruction(errors, cap=None):
    """Positive definiteness in the two local orders and the exact Schur complement."""
    t = N-errors
    x = 8*t-(MINIMUM-D+1)
    y = MINIMUM-D+1-7*t
    assert min(x, y) > 0 and t > D
    mix = F(846328934, 10**9)
    unit = 4*D*N

    def source(w, h):
        return alt.parabola(w, h, D)-alt.parabola(w-MINIMUM, h-2, D)+(h+1)*D*D

    # The positive rounding allowance is for the first monomial count.
    k = source(0, 0)
    j = (source(0, 2)-2*source(0, 1)+k)//2
    b = source(1, 1)-source(1, 0)-source(0, 1)+k
    l = source(1, 0)-8-k
    u = source(0, 1)-j-k
    for w in range(4):
        for h in range(4-w):
            assert source(w, h) == 8*w*w+b*w*h+j*h*h+l*w+u*h+k
    assert b > 0 and 2*b+l > 0
    assert x+y == t and 0 < mix < 1

    # The matrix of the quadratic terms in the two order variables.
    a = 2*mix-F(8*x*x, unit)
    c = 2*(1-mix)-F(8*y*y, unit)
    cross = -F(8*x*y, unit)
    det = a*c-cross*cross
    assert a > 0 and det > 0

    def minimized(h):
        v = mix*(12*h-12)-F(x*(b*h+l), unit)
        w = (1-mix)*(14*h-14)-F(y*(b*h+l), unit)
        z = (mix*lower_local(8, 0, h)+(1-mix)*lower_local(9, 0, h)
             - F(j*h*h+u*h+k, unit))
        return z-(c*v*v-2*cross*v*w+a*w*w)/(4*det)

    curvature = minimized(4)-2*minimized(3)+minimized(2)
    assert minimized(2) > 0
    if cap is not None:
        assert cap >= 2 and curvature < 0 and minimized(cap) > 0
    else:
        assert curvature > 0 and minimized(3) > minimized(2)
    print(f"At {errors:,} errors the high-weight test fails for "
          + (f"2 <= h <= {cap:,}" if cap is not None else "all h >= 2"))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--smt", action="store_true", help="also check intervals in Z3")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    local_bounds()
    obstruction(ERRORS+1, 2*N//11)
    obstruction(ERRORS+2)
    verify(args.smt)
