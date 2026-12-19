#!/usr/bin/env python3
"""Verify contact-components.md and the quarter-rate secant obstruction."""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from fractions import Fraction

if __package__:
    from . import probe_contact_branches as previous
else:
    import probe_contact_branches as previous

N, first, second = previous.N, previous.first, previous.second
base, alt = previous.base, previous.alt
PRICES = {2: 9587, 4: 9250, 8: 8927, 16: 5359}

CASES = {2: ((324048110, (810000, 3140573, 143204, 0)), (324048141, (112000000, 434264489, 19801600, 0))),
 4: ((555064642, (115977005, 51849840)), (555064643, (260000000, 116238132))),
 8: ((713960326,
      [(457, 2500000, 5625334, {'red1': 485575},
        {'content': 1825002895482,
         'disc0': 1816222453530,
         'disc1': 3158059661469,
         'pole1': 670918603970},
        1603070621698602),
       (458, 2500000, 5618391, {'red1': 482719},
        {'content': 1427304432467,
         'disc0': 1427303874629,
         'disc1': 2855166146554,
         'pole1': 713931135963},
        1603012882860545),
       (1000, 2500000, 5594745, {'red1': 472350}, {'disc1': 1744441606281, 'pole1': 872220803140},
        1603019060715978)]),
     (713960360,
      [(457, 95000000, 213762703, {'red1': 18451856},
        {'content': 2635304181075424,
         'disc0': 2622625222897205,
         'disc1': 4560238151161185,
         'pole0': 3,
         'pole1': 968806464131994,
         'res10': 32},
        60916683624546896),
       (458, 95000000, 213498871, {'red1': 18343329},
        {'content': 2061027600481979,
         'disc0': 2061026794963938,
         'disc1': 4122859915624346,
         'pole1': 1030916560330210,
         'res10': 3,
         'top': 1},
        60914489548700720),
       (1000, 95000000, 212584008, {'red1': 17948311},
        {'disc1': 2518700336740654, 'pole1': 1259350168376778}, 60926596226015560)])),
 16: ((822441853,
       [(218, 15200000, 32426247, {'red1': 2838479},
         {'content': 246273889886026, 'disc0': 4, 'disc1': 246201326172678, 'res10': 158106117142168},
         6964267727323019),
        (220, 15200000, 32177079, {'red1': 2682862},
         {'content': 237579200000000, 'disc0': 4, 'disc1': 232619073707797, 'res10': 132343498765891},
         6966299675647664),
        (1000, 15200000, 32084955, {'red1': 2624407},
         {'content': 237579200000000, 'disc0': 1, 'disc1': 227527391648018, 'res10': 122664130863095},
         6967477509024884)]),
      (822441858,
       [(219, 80000000, 170091382, {'red1': 14586316},
         {'content': 6657541965360705,
          'disc0': 17,
          'disc1': 6657541965360624,
          'res10': 4072153060716586},
         36656368960342560),
        (220, 80000000, 169353045, {'red1': 14120326},
         {'content': 6581141274238228,
          'disc0': 123,
          'disc1': 6443741653955595,
          'pole1': 6,
          'res10': 3666024896562070,
          'top': 1},
         36664735134987704),
        (1000, 80000000, 168868184, {'red1': 13812668},
         {'content': 6581141274238228,
          'disc0': 40,
          'disc1': 6302697829584991,
          'pole0': 1,
          'pole1': 8,
          'res10': 3397898361858596},
         36670934258025704)]))}


def quarter_split(d, t, stock, smt):
    """Two linear components. The far end still uses the old quadratic secant."""
    b, r, h = 9, 850000, 380009
    assert previous.prior.SECANT == (4, b, ((1, 7),), -1)
    lo, hi = b*d-2, (b+1)*d-3
    length = d//200
    assert 0 < length < d-1
    assert stock > 2*((r*t-1)//d)+h*b and r*t-hi >= h*(d-1)
    delta = alt.rank(r-5, h-2)-alt.rank(r-6, h-2)
    origin = alt.rank(r, h)-alt.rank(r-5, h-2)-5*delta
    assert delta > 0
    for o in range(b+3):
        assert alt.rank(r, h)-alt.rank(r-o, h-2) <= origin+o*delta

    def units(D):
        return 20*N + 42*d + 12*(D-lo)

    def surplus(D):
        return 6*(alt.lower(r*t, h, d, D, 2)-8*d*N*origin)-8*d*delta*units(D)

    alt.check_range(lo+length, hi, surplus, True, smt)
    # At the bottom, separately optimize the derivative caps for the two terms.
    floors = {}
    r = 150000
    for a, h in enumerate((34000, 38000, 44000, 56000, 78000, 86000, 92000, 95000), 1):
        low, high = a*d-1, a*d-1+length
        assert stock > (r*t-1)//d + a*h and r*t-high >= h*(d-1)
        delta = alt.rank(r, h-1)-alt.rank(r-1, h-1)
        origin = alt.rank(r, h)-alt.rank(r, h-1)
        assert delta > 0
        for o in range(a+2):
            assert alt.rank(r, h)-alt.rank(r-o, h-1) <= origin+o*delta

        def gain(D):
            return alt.lower(r*t, h, d, D, 1)-8*d*N*origin
        minimum = min(gain(low), gain(high))
        alt.check_range(low, high, lambda D: gain(D)-minimum, False, smt)
        floors[a] = Fraction(minimum, 8*d*N*delta)
        assert floors[a] == min(base.mean_floor(d, t, D, r, h) for D in (low, high))
    lower = min(floors[a]+floors[b-a] for a in floors)
    upper = Fraction(units(lo+length), 6*N)
    assert lower > Fraction(5091, 1000) and upper < Fraction(5086, 1000)


def split(q, d, t, degree, stock, left, selected, smt):
    """Price either component if the active quadratic splits into two linears."""
    if q == 4:
        quarter_split(d, t, stock, smt)
        return
    if q == 2:
        h, a, beta, gamma = selected
        assert gamma == 0 and beta >= 0
        width = a*t - beta*(10*d-1)
        assert (width-1+h)//d + 9*h + degree*(degree+1) < left
        return
    _, b, profile, shared = previous.FOCUS[q]
    assert dict(profile)[2] == shared and shared >= 3
    # Every factor in the squarefree shared layer divides both slopes.
    max_degree = b-(1+shared)
    assert max_degree == 6
    lo = b*d-2
    for edge, h, a, penalties, _, _ in selected:
        hi = b*d-3+d*edge//1000
        assert lo <= hi
        for D in (lo, hi):
            for costs in first.resources(profile, shared, b, d, D, t):
                width = a*t-alt.dot(penalties, costs)
                # Do not round at potentially nonintegral vertices.
                assert width-1+h < d*(left-4*degree**2-h*(max_degree-1))
        lo = hi+1
    assert lo == (b+1)*d-2


def upper(q, d, t, top, degree, stock, smt):
    """Recompute the high interval joins for the two lower rates."""
    assert q in (8, 16)
    count = 0
    m, h0, _, cut, _ = previous.PARAMS[q]
    assert top == m*t-1 and set(previous.BOARDS[q]) == set(range(2, h0+1))
    for v, entries in previous.BOARDS[q].items():
        lo = cut*d-2 if v == 2 else v*(d-1)
        for h, a, b, c, _ in entries:
            assert h >= v and min(a, b, c) >= 0
            assert v*(b+c)**2 <= (h-v+1)*(2*(b+c)+1)
            price = max(alt.rank(r, h)-alt.rank(r-o, h-v)
                        for o in range(degree+v+1)
                        for r in [max(0, a-b*max(o-1, 0)-c*max((o+1)//2, o-v))])

            def width(D):
                return a*t-b*(D-d+1)-c*(D-v*(d-1))

            def surplus(D):
                return alt.lower(width(D), h, d, D, v)-8*d*N*price

            hi, stop = lo, top+1
            assert lo <= top and surplus(lo) > 0, (v, lo, surplus(lo))
            while hi+1 < stop:
                mid = (hi+stop)//2
                if surplus(mid) > 0 and width(mid)-mid >= h*(d-1):
                    hi = mid
                else:
                    stop = mid
            assert width(hi)-hi >= h*(d-1)
            assert stock-degree*(degree+1) > v*((width(lo)-1)//d)+h*degree
            alt.check_range(lo, hi, surplus, True, smt)
            for D in (lo, hi):
                assert base.source(d, width(D), h, D, v) == surplus(D)+8*d*N*price
            count += 1
            lo = hi+1
        assert lo == top+1
    return count


def verify(q, budget, smt):
    errors, selected = CASES[q][budget-1]
    r0, h0, divisor, _, _ = previous.PARAMS[q]
    price = PRICES[q]
    d, t, stock = N//q-1, N-errors, N//divisor
    start = first.CONFIG[q][4]
    top = r0*t-1
    degree = top//(d-1)
    assert h0*stock+degree <= N
    assert base.primary(top+1, h0, d) == alt.raw(top+1, h0, d)
    surplus = base.primary(top+1, h0, d)-N*alt.rank(r0, h0)
    assert surplus > 0
    dimension = ((10000+price)*N + 10000*degree)//20000
    M = dimension+1000000
    assert M <= N-(h0-1)*stock-degree
    assert M > max(degree, start-1+(2*start-4)*d, Fraction(N-d, t-d))
    pieces = 0
    for b in range(start, degree+1):
        lo, hi = b*d-1, min(top, (b+1)*d-2)
        base.linear(q, d, t, top+1, degree, b, M, Fraction(price, 10000))
        pieces += alt.check_linear(d, t, lo, hi, b, M, degree, price, smt)
    nullity = M-dimension
    integral = (M-1)//(nullity-1)
    assert nullity+1 > (12*degree+2)*integral+5 and 6*d*M*M < 2**157
    assert t*M*(M-2) > N*(M-2)+M*(M-1)*d

    active = budget*N-(h0-2)*stock-degree
    left = active-M
    assert left >= stock
    if budget == 1:
        split(q, d, t, degree, stock, left, selected, smt)
    else:
        assert left >= M
    # For the active case the old replay covers a single quadratic at active.
    # Every other v = 2 comparison still uses the smaller stock on *each* factor.
    failures = set()
    if q in (8, 16):
        bands = upper(q, d, t, top, degree, stock, smt)
    else:
        bands = previous.high(q, d, t, top, degree, stock, active, selected, smt, failures)
    cases, special = previous.quadratics(
        q, d, t, degree, stock, active, selected, smt, failures)
    assert (bands, cases, special) == {
        2: (29, 191, 8), 4: (15, 120, 2), 8: (14, 200, 9), 16: (7, 454, 17),
    }[q]
    assert errors >= previous.CRITICAL[q][budget-1][0]
    assert pieces == {2: 43, 4: 38, 8: 38, 16: 35}[q]
    assert failures and all(before > 0 >= after for _, _, before, after in failures)
    obstructions = sorted({D for _, D, _, _ in failures})
    assert obstructions == {
        2: [5905580019], 4: [2415919093], 8: [1403514769, 1403648985],
        16: [752827223 if budget == 1 else 752894331, 752961439],
    }[q]
    print(f"1/{q} | {budget}n | {errors:,} | {M:,} | {active:,} | {left:,} | {surplus:,} | "
          f"{pieces} | {obstructions}", flush=True)


def secant_limit():
    """An obstruction at the first successor of the larger quarter-rate row."""
    d, t = N//4-1, N-555064644
    D = 9*d-2
    sixes = (42*d-10*N)//6
    assert 0 < sixes < N and 5*t < D+2*(d-1)
    # The upper estimate for the source uses the worst rounding on its
    # positive term. Each of the other monomial sums is at least its parabola.
    def excess(r, h):
        W = r*t
        cost = (N*alt.rank(r, h) - (N-sixes)*alt.rank(r-5, h-2)
                - sixes*alt.rank(r-6, h-2))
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

    # For h < floor(r/2), take samples based at (50,10) and translate back.
    a, b, c, u, v, f = recover(lambda x, y: excess(x+50, y+10))
    linear_r = u-100*a-10*b
    linear_h = v-50*b-20*c
    constant = f-50*u-10*v+2500*a+500*b+100*c
    assert a < 0 and 4*a*c > b*b
    assert linear_r < 0 and linear_h < 0 and 6*linear_r+2*linear_h+constant < 0
    for parity in (0, 1):
        coeff = recover(lambda x, y: excess(6+parity+2*x, 3+x+y))
        assert all(value < 0 for value in coeff)
    print(f"Quarter-rate secant obstructed at 555,064,644 errors ({sixes:,} order-six sites)")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--smt", action="store_true", help="also check intervals in Z3")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert first.N == second.N == N and second.radial_blocks() == 252
    assert previous.local_checks() == 308
    secant_limit()
    print("rate | budget | errors | M | U | G | primary surplus | linear pieces | successor weights")
    for denominator in (2, 4, 8, 16):
        for multiple in (1, 2):
            verify(denominator, multiple, args.smt)
