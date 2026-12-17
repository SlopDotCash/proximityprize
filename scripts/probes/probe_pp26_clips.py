#!/usr/bin/env python3
"""Exact certificate for pp26-clips.md. Run with Python 3.10+ and assertions.

All calculations use integers and Fraction. No network or third-party packages.
The geometric argument is written, not an end-to-end kernel-checked theorem.
"""
import argparse
import itertools
from math import comb, factorial, ceil
from fractions import Fraction
from functools import cache
from probe_mca_sixteenth_interval_checks import alt, small
from probe_mca_capped_rank import mixed, single, trans
from probe_mca_interval_minor import popz, rankj
from probe_mca_signed_minor import ac, n
from probe_mca_signed_minor import c as capped
from probe_mca_hilbert_cuts import mixed5, UNITS

if not __debug__:
    raise RuntimeError("requires assertions")
A = 213711673
k = n // 16
D = k - 1
P, B, exceptional = ac.P, capped.B, ac.exceptional
g0, g1, g2 = (6063, 238, 88), (2200, 85, 22), (1350, 42, 10)
assert n == 2**30 and k == 2**26 and P // 2**128 == B

# The new direct count uses four grades, including j+2*l.  A two-variable
# truncated polynomial evaluates directional derivatives without limits.
class TwoDirections:
    def __init__(self, value):
        self.coefficients = value if isinstance(value, dict) else {(0, 0): Fraction(value)}

    def __add__(self, other):
        if not isinstance(other, TwoDirections):
            other = TwoDirections(other)
        result = self.coefficients.copy()
        for key, value in other.coefficients.items():
            result[key] = result.get(key, 0) + value
        return TwoDirections(result)

    __radd__ = __add__

    def __neg__(self):
        return TwoDirections({key: -value for key, value in self.coefficients.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, TwoDirections):
            other = TwoDirections(other)
        result = {}
        for (i, j), left in self.coefficients.items():
            for (a, b), right in other.coefficients.items():
                if i + a <= 1 and j + b <= 1:
                    key = i + a, j + b
                    result[key] = result.get(key, 0) + left * right
        return TwoDirections(result)

    __rmul__ = __mul__

    def __truediv__(self, denominator):
        return self * Fraction(1, denominator)

    def __pow__(self, exponent):
        result = TwoDirections(1)
        for _ in range(exponent):
            result = result * self
        return result


def interval_volume(h, d, w, u):
    """120 times Euclidean volume; h>d>w, w/2<u<2w/3."""
    h,d,w,u = [x if isinstance(x, TwoDirections) else Fraction(x) for x in (h,d,w,u)]
    full = (360 * (2*h*d-d*d)*w**3 - 330*h*w**4 + 85*w**5) / 216
    b = w - 3*u/2
    f0 = d*h - d*d/2 - h*w/3 + w*w/18
    return full - (40*f0*b**3 - 10*(h-w/3)*b**4 + 2*b**5) / 3


def graph_derivatives(h, d):
    assert h > d > 7
    body = (h-1, d-1, 5, 3)
    factor = (h, d, 7, 4)
    separant = (h-1, d-1, 4, 2)
    values = [
        TwoDirections({(0, 0): Fraction(x), (1, 0): Fraction(y), (0, 1): Fraction(z)})
        for x, y, z in zip(body, factor, separant)
    ]
    coefficients = interval_volume(*values).coefficients
    return coefficients[1, 0], coefficients[1, 1]


@cache
def interval_graph(h, d):
    """Regular quadratic, actual index 7 and actual interval degree 4."""
    assert d == 20 and 430 <= h <= 456
    assert (k+1)*(h-1) >= n-A+1
    first, second = graph_derivatives(h, d)
    raw = (k+1)**4 * (first/5 + second/20)
    assert raw > 0
    return -(-raw.numerator // raw.denominator)


POPULATION_CASES = set()
COUNT_CASES = set()


@cache
def population(H, V, W, L, U):
    POPULATION_CASES.add((H, V, W, L, U))
    return alt(H, V, W, L, U), alt(H, V, W, L, U, True)


def regressions():
    small()  # Independent small populations, moments and local ranks.
    # Analytic tail integration: integral_0^b 2/3 [F0*x^2/2
    # -(h-w/3)*x^3/6 + x^4/24] dx, multiplied by 120.
    for h, d, w, u in [(20, 10, 5, 3), (453, 20, 5, 3), (100, 30, 8, 5)]:
        h, d, w, u = map(Fraction, (h, d, w, u))
        b = w-3*u/2
        f0 = d*h-d*d/2-h*w/3+w*w/18
        integral = 80*(f0*b**3/6-(h-w/3)*b**4/24+b**5/120)
        full = (360*(2*h*d-d*d)*w**3-330*h*w**4+85*w**5)/216
        assert full-interval_volume(h,d,w,u) == integral
    # Actual lattice sums, independent of the continuous integration and dual
    # arithmetic, recover both leading coefficients on every residue class.
    checks = 0
    for h in range(430, 457):
        d = 20
        body, factor, sep = (h-1,d-1,5,3), (h,d,7,4), (h-1,d-1,4,2)
        first, second = graph_derivatives(h,d)

        def minus(x,y):
            return tuple(a-b for a,b in zip(x,y))

        def monomials(x):
            H,V,W,U = x
            return count(H,V,W,W//3,U)

        def hilbert(r, twice):
            x = tuple(r*b for b in body)
            result = monomials(x)-monomials(minus(x,factor))
            if twice:
                y = minus(x,sep)
                result -= monomials(y)-monomials(minus(y,factor))
            return result

        for residue in range(6):
            for twice, degree, expected in [(False,4,first/120),(True,3,second/120)]:
                values = [hilbert(60+residue+6*j,twice) for j in range(10)]
                for _ in range(degree):
                    values = [b-a for a,b in itertools.pairwise(values)]
                assert len(set(values)) == 1
                assert Fraction(values[0],6**degree*factorial(degree)) == expected
                checks += 1
        assert interval_graph(h,d) < single(k,A,h,d,7,2)
    print("graph lattice coefficient regressions", checks, flush=True)


def independent_counts():
    for H,V,W,L,U in sorted(POPULATION_CASES):
        assert population(H,V,W,L,U) == popz(W,L,V,H,U)
    for caps in sorted(COUNT_CASES):
        assert count(*caps) == alt(*caps)
    print("independent source counts",len(POPULATION_CASES),
          "independent strip/graph counts",len(COUNT_CASES),flush=True)


def total(f, lo, hi, d):
    if lo > hi:
        return 0
    n = hi - lo + 1
    v = [f(j) for j in range(lo, lo + min(d + 1, n))]
    if n <= d + 1:
        return sum(v)
    a = 0
    for i in range(d + 1):
        a += comb(n, i + 1) * v[0]
        v = [y - x for x, y in itertools.pairwise(v)]
    return a


def count(H, V, W, L, U):
    COUNT_CASES.add((H,V,W,L,U))
    V = min(H, V)
    top = min(V, W // 3, L, U // 2)
    if top < 0:
        return 0

    # For each parity of l, all j limits are affine in p = (l-parity)/2.
    # At j<=W-V-2l full i range permitted up to t<=V, else bounded by W.
    # For j in [0,q), subtract sum over i+j+l<= t <= V for i >= W-3l-2j+1.
    # After summing t, cumulate over j via the function F below.
    def part(r):
        stop = (top - r) // 2 + 1
        if stop <= 0:
            return 0
        cuts = {0, stop}
        lines = [
            (0, 0),
            (V - r + 1, -2),
            ((W - 3 * r) // 2 + 1, -3),
            (U - 2 * r + 1, -4),
            (W - V - 2 * r + 1, -4),
        ]
        for a, b in lines:
            for c, d in lines:
                if b > d:
                    t = (c - a) // (b - d) + 1
                    if 0 < t < stop:
                        cuts.add(t)

        # f(q)=sum_{t=q}^V (t-q+1)*(H+1-t)
        # sum_{q>=s}f(q)=(H+1-V)*binom(V-s+3,3)+binom(V-s+3,4)
        def F(s):
            x = V - s + 3
            return 0 if x < 3 else x * (x - 1) * (x - 2) * (4 * (H + 1 - V) + x - 3) // 24

        def layer(p):
            l = 2 * p + r
            q = min(V - l, (W - 3 * l) // 2, U - 2 * l) + 1
            a = max(0, W - V - 2 * l + 1)
            val = F(l) - F(l + q)
            if q > a:
                val -= F(W + 2 - 2 * l - q) - F(W + 2 - 2 * l - a)
            return val

        cuts = sorted(cuts)
        return sum(total(layer, a, b - 1, 4) for a, b in itertools.pairwise(cuts))

    return part(0) + part(1)


# Role, m, W, H, L, U, corners. A corner records x,y,w,t,a,eta;
# omitted entries mean a=1 and eta=A-D. Every strip is checked afresh.
UNIFORM = [
    ('primary',75,88,6063,20,41,[]),
    ('early',141,166,9200,39,79,trans(2200,85,24)),
    ('height',5000,5960,340000,1390,2822,trans(1350,42,12)[:1]),
    ('middle',5000,5770,1750000,1460,2856,trans(1350,42,12)[1:]),
    ('base',12000,13800,50000000,3381,6762,[
        (4,4,10,8,2), (4,4,10,4,1,4*D//3),
        (3,3,9,4,2,4*D//3), (3,3,9,8,3), (2,2,6,28,2)]),
    ('ten',12000,13800,50000000,3381,6822,[(4,4,10,8)]),
    ('quadratic',12000,14280,50000000,3381,6762,
        [(3,3,8,19,2),(3,3,7,24,2)]),
    ('nine',12000,13920,50000000,3381,6822,[(3,3,9,17)]),
    ('eight',12000,14040,50000000,3381,6822,[(3,3,8,23)]),
    ('seven',12000,14280,50000000,3441,6882,[(3,3,7,27)]),
    ('nine2',24000,27840,100000000,6762,13092,[(3,3,9,13,2)]),
    ('short8',6000,7360,170000,1730,3491,[(610,3,8,4),(550,3,9,16)]),
    ('short8d',6000,7330,220000,1730,3491,[(547,3,8,21)]),
    ('short7',6000,7390,170000,1760,3521,[(620,3,7,4)]),
    ('short6',6000,7390,170000,1730,3491,[(665,2,6,4)]),
    ('short6d',6000,7360,200000,1730,3461,[(565,2,6,20,2)]),
]


def check_uniform():
    caps = {}
    for name,m,W,H,L,U,corners in UNIFORM:
        V = (m*A-1)//D
        assert H >= V >= m+W and max(H,m*A) < P
        N,J = population(H,V,W,L,U)
        assert N == count(H,V,W,L,U)
        surplus = m*A*N-D*J-n*rankj(m,W,L,H,U)
        margins = [surplus]
        for x,y,w,t,*opts in corners:
            a,eta = opts+[1,A-D][len(opts):]
            assert 0 < eta <= A-D and t >= max(y,4)
            debit = 0
            for j in range(1,1+min(H//x,V//y,W//w,L//a,U//(2*a))):
                v = min(V-j*y,(m*A-1-j*t*D-(j-1)*eta)//D)
                if v < 0:
                    break
                debit += eta*count(H-j*x,v,W-j*w,L-j*a,U-2*j*a)
            margins.append(surplus-debit)
        assert min(margins) > 0, (name,margins)
        print('uniform',name,(m,W,H,L,V,U),
              'floors',[v//(m*N) for v in margins],flush=True)
        caps[name] = H,V,W
    assert caps['primary'] == g0
    return caps


def minus(x,y):
    return tuple(a-b for a,b in zip(x,y))


def price_vector(base,u):
    """Numerators over 4320 of the three individual-chain unit prices."""
    h,d,w = base
    # Some remaining degree capacities can be zero. Enlarge the embedding
    # only, retaining the smaller capacities in the resource inequalities.
    w = max(w,1)
    d = max(d,w+3)
    h = max(h,d+1,(n-A+k)//k)
    assert h > d > w+2 >= 3 and 7*h < k and k*h >= n-A+1
    v = tuple(4*k**3*mixed5((h,d,w+2),e,u) for e in UNITS)
    assert min(v) > 0
    return v


def pooled_prefix(s,sections,entries=None):
    """Summation by parts with the actual survivor in every tail capacity."""
    entries = [g0,g1,g2][:len(sections)] if entries is None else entries
    def feasible_cap(c):
        h,d,w = c
        d = min(d,h)
        w = min(w,3*d)
        # Every assigned regular order-three factor spends index >=3.
        return (h,d,w) if w >= 3 else (0,0,0)
    capacities = [feasible_cap(minus(g,s)) for g in entries]
    assert all(min(c) >= 0 for c in capacities)
    vectors = [price_vector(c,u) for c,u in zip(capacities,sections)]
    numerator = 0
    for j in range(3):
        last = 0
        for c,v in zip(capacities,vectors):
            next_price = max(last,v[j])
            numerator += (next_price-last)*c[j]
            last = next_price
    return (numerator+4319)//4320


def accounting_regressions():
    # Exhaustive small tail constraints verify the scalar partial-summation
    # formula independently of the geometric degree calculations.
    for prices in itertools.product(range(5),repeat=3):
        for c0 in range(5):
            for c1 in range(c0+1):
                for c2 in range(c1+1):
                    caps = (c0,c1,c2)
                    bound = 0
                    peak = 0
                    for c,v in zip(caps,prices):
                        q = max(peak,v)
                        bound += (q-peak)*c
                        peak = q
                    actual = max(
                        prices[0]*x+prices[1]*y+prices[2]*z
                        for z in range(c2+1)
                        for y in range(c1-z+1)
                        for x in range(c0-y-z+1))
                    assert actual == bound
    print('partial summation: all small capacity and price triples passed',flush=True)

# SIGNED_BODIES and SIGNED_INTERVALS below are finite certificate data.
# Body: w,h_min,h_max,q0,W,L,H,i,z. Local orders are (q0-i*g)_+.
# Interval: body index, actual d,V,delta_lo,delta_hi.

@cache
def local_costs(body):
    w,l,r,q0,W,L,H,i,z = body
    U = SIGNED_INTERVAL_CAP[body]
    assert i > 0 and q0 > i and H-r >= q0+W
    gs = range((q0+i-1)//i+1)
    ranks = [rankj(q0-i*g,W,L,H,U) for g in gs]
    out = []
    for h in (l,r):
        differences = [ranks[g]-rankj(q0-i*g-g,W-w,L-2,H-h,U-z) for g in gs]
        assert differences[-1] == 0 and min(differences) >= 0
        out.append((h,max(differences)))
    return out


def check_signed():
    minima = []
    for idx,d,V,lo,hi in SIGNED_INTERVALS:
        body = SIGNED_BODIES[idx]
        w,l,r,q0,W,L,H,i,z = body
        U = SIGNED_INTERVAL_CAP[body]
        assert d*D <= lo <= hi and H-r >= V
        assert max(H,q0*A) < P and (q0-i)*A+i*D-i*hi > 0
        N,J = population(H,V,W,L,U)
        margin = None
        for h,loss in local_costs(body):
            Np,Jp = population(H-h,V-d,W-w,L-2,U-z)
            size = N-Np
            assert size > 0
            for delta in (lo,hi):
                F = size*((q0-i)*A+i*D-i*delta)+Np*delta-D*(J-Jp)-n*loss
                assert F > 0, (idx,d,V,delta,h,F)
                norm = Fraction(F,(q0-i)*size)
                margin = norm if margin is None else min(margin,norm)
        minima.append(margin)
    print('signed bodies',len(SIGNED_BODIES),'intervals',len(SIGNED_INTERVALS),
          'minimum exact normalized margin',min(minima),flush=True)


def covers(intervals,lo,hi):
    start = lo
    for a,b in sorted(intervals):
        if a <= start:
            start = max(start,b+1)
    return start > hi


def signed_coverage():
    """No interpolation between sampled site degrees: union closed intervals."""
    for z in (4,5):
        for d in range(3,19):
            spans = [(lo,hi) for idx,dd,V,lo,hi in SIGNED_INTERVALS
                     if dd == d and SIGNED_BODIES[idx][:3] == (8,3,1350)
                     and SIGNED_BODIES[idx][-1] == z]
            assert covers(spans,max(4*D+3,d*D),19*D),(8,z,d)
    for d in range(3,13):
        spans = [(lo,hi) for idx,dd,V,lo,hi in SIGNED_INTERVALS
                 if dd == d and SIGNED_BODIES[idx][:3] == (9,3,1350)]
        assert covers(spans,max(8*D,d*D),13*D),(9,d)
    for hl,hr in [(457,469),(470,499),(500,620)]:
        for d in range(3,21):
            spans = [(lo,hi) for idx,dd,V,lo,hi in SIGNED_INTERVALS
                     if dd == d and SIGNED_BODIES[idx][0] == 7
                     and SIGNED_BODIES[idx][1] <= hl
                     and SIGNED_BODIES[idx][2] >= hr]
            assert covers(spans,max(4*D+3,d*D),24*D),(7,hl,hr,d)
    for d in range(21,24):
        spans = [(lo,hi) for idx,dd,V,lo,hi in SIGNED_INTERVALS
                 if dd == d and SIGNED_BODIES[idx][0] == 7
                 and SIGNED_BODIES[idx][1] <= 360
                 and SIGNED_BODIES[idx][2] >= 620]
        assert covers(spans,d*D,24*D),(7,'upper',d)
    print('signed closed-interval coverage passed',flush=True)


def finish(caps):
    early = caps['early']
    middle = tuple(max(caps['height'][j],caps['middle'][j]) for j in range(3))
    initial = [early,middle]
    exceptional_bill = exceptional(k,A,(g0[0],g0[1],g0[2]+2))
    assert 7*g0[0] < k and A-D > 4*D//3
    assert 4*D+3*(4*D//3)+2 == 8*D+2

    high8 = [caps['base']]
    high9 = [caps['base'],caps['nine2']]
    peel_prices = []
    final_signed_prices = []
    for idx,d,V,lo,hi in SIGNED_INTERVALS:
        w,l,r,q0,W,L,H,i,z = SIGNED_BODIES[idx]
        u = H,V,W
        price = mixed(k,A,(r,max(d,w+3),w),u)
        if w == 8:
            high8.append(u)
            peel_prices.append(price)
        elif w == 9:
            high9.append(u)
            peel_prices.append(price)
        else:
            final_signed_prices.append(price)
    high8 += high9
    largest = lambda seq: tuple(max(x[j] for x in seq) for j in range(3))
    max8,max9 = largest(high8),largest(high9)
    print('section envelopes',early,middle,max8,max9,caps['base'],flush=True)

    # Keep the entry shape of the single removal as well as its section.
    # In particular a large index-eight section can only remove index
    # 8-w, not the unused index 10-w of a different entry product.
    case_caps = {g2:caps['base'], (1350,42,9):largest([caps['base'],caps['nine2']]),
                 (1350,42,8):caps['quadratic']}
    for idx,d,V,lo,hi in SIGNED_INTERVALS:
        w,l,r,q0,W,L,H,i,z = SIGNED_BODIES[idx]
        if w>=8:
            product = (r,d,w)
            u = (H,V,W)
            case_caps[product] = largest([case_caps.get(product,u),u])
    preceding = [(product,u,mixed(k,A,(product[0],max(product[1],product[2]+3),product[2]),u))
                 for product,u in case_caps.items()]

    @cache
    def prefix(h,d,w):
        s = (h,d,w)
        early_cost = pooled_prefix(s,initial)
        options = [early_cost]
        for product,u,whole in preceding:
            residual = minus(product,s)
            if min(residual) < 0 or residual[0] == 0 or residual[1] == 0 or residual[2] < 3:
                continue
            shared = pooled_prefix(s,[*initial,u],[g0,g1,product])
            options.append(min(shared,early_cost+whole))
        return exceptional_bill+max(options)

    pre = exceptional_bill+pooled_prefix((0,0,0),initial)
    final_uniform = [mixed(k,A,g2,caps[name]) for name,*_ in UNIFORM[4:]]
    # One Peel, then a singleton cut. A last order-seven signed cut could
    # only follow the uniform index-ten Peel, never a signed index-eight cut.
    uniform_peel = max(mixed(k,A,g2,caps[name]) for name,*_ in UNIFORM[4:11])
    nine_prices = [mixed(k,A,(1350,max(d,12),9),(H,V,W))
                   for idx,d,V,lo,hi in SIGNED_INTERVALS
                   for w,l,r,q0,W,L,H,i,z in [SIGNED_BODIES[idx]] if w==9]
    combined_uniform = pre+max(uniform_peel,*peel_prices)+max(final_uniform)
    combined_signed = pre+mixed(k,A,g2,caps['base'])+max(final_signed_prices)
    pair = pre+max(uniform_peel,*[
        mixed(k,A,(1350,max(d,12),9),(H,V,W))
        for idx,d,V,lo,hi in SIGNED_INTERVALS
        for w,l,r,q0,W,L,H,i,z in [SIGNED_BODIES[idx]] if w==9
    ])+2*max(single(k,A,1350,42,w,1) for w in [3,4])
    print('cut totals',combined_uniform,combined_signed,'pair',pair,flush=True)
    assert max(combined_uniform,combined_signed,pair) <= B

    peaks = {}
    examined = 0
    direct_count = 0
    for w in range(3,11):
        for a in range(1,w//3+1):
            peak = (0,)
            for d in range((w+2)//3,43):
                windows = []
                for name,m,W,H,L,U,corners in UNIFORM[4:]:
                    if name.startswith('short') and (w==10 or (w>=8 and a>=2)):
                        continue
                    for x,y,ww,t,*opts in corners:
                        power,eta = opts+[1,A-D][len(opts):]
                        if w >= ww and a >= power and d >= y:
                            end = P if eta == A-D else 4*D+3*eta+2
                            windows.append((t*D,end,x,1350))
                if a==2:
                    if w==8 and d<=18:
                        windows.append((max(4*D+3,d*D),19*D,3,1350))
                    elif w==9 and d<=12:
                        windows.append((max(8*D,d*D),13*D,3,1350))
                    elif w==7:
                        if d<=20:
                            windows.append((max(4*D+3,d*D),24*D,457,620))
                        elif d<=23:
                            windows.append((d*D,24*D,360,620))
                windows.sort()
                for h in range(d,1351):
                    examined += 1
                    start = max(4*D+3,d*D)
                    for lo,hi,hl,hr in windows:
                        if hl<=h<=hr and lo<=start:
                            start = max(start,hi+1)
                    if start > P:
                        continue
                    assert w<=7 or (w<=9 and a==1),(h,d,w,a,start)
                    direct_count += 1
                    price = (interval_graph(h,d) if (w,a,d)==(7,2,20) and h>=430
                             else single(k,A,h,d,w,a))
                    total = prefix(h,d,w)+price
                    peak = max(peak,(total,h,d,w,a,price))
            peaks[w,a] = peak
            print('direct total peak',w,a,peak,flush=True)
            assert peak[0] <= B
    worst = max(*[x[0] for x in peaks.values()],combined_uniform,combined_signed,pair)
    print('examined shapes',examined,'direct shapes',direct_count,flush=True)
    print('BUDGET',B,'TOTAL',worst,'SPARE',B-worst,flush=True)
    print('PASS agreements',A,'safe errors',n-A,'first failure at least',n-A+1,flush=True)

# BEGIN SIGNED DATA
SIGNED_BODIES = [
    (8, 3, 1350, 59875, 50000, 11250, 300000000, 1975, 4),
    (8, 3, 1350, 59550, 50000, 11250, 300000000, 1910, 4),
    (8, 3, 1350, 58017, 51612, 11700, 10000000000, 1876, 4),
    (8, 3, 1350, 57300, 49500, 10750, 290000000, 1825, 4),
    (8, 3, 1350, 58783, 52456, 11512, 10000000000, 1858, 4),
    (8, 3, 1350, 115222, 102936, 23550, 20000000000, 3664, 4),
    (8, 3, 1350, 346836, 311208, 70650, 23000000000, 10812, 4),
    (8, 3, 1350, 58001, 52268, 11775, 10000000000, 1772, 4),
    (8, 3, 1350, 59585, 54422, 12467, 10000000000, 1836, 4),
    (8, 3, 1350, 60911, 55502, 12335, 10000000000, 1843, 4),
    (8, 3, 1350, 60182, 55645, 12515, 10000000000, 1747, 4),
    (8, 3, 1350, 57200, 49500, 10750, 290000000, 1800, 5),
    (8, 3, 1350, 59225, 52300, 10950, 300000000, 1845, 5),
    (8, 3, 1350, 58850, 52300, 10950, 300000000, 1770, 5),
    (8, 3, 1350, 60800, 55300, 11350, 300000000, 1800, 5),
    (8, 3, 1350, 60320, 55300, 11350, 300000000, 1720, 5),
    (7, 457, 469, 3093380, 3868100, 922400, 9623000, 13340, 4),
    (7, 454, 620, 691743, 673625, 124225, 14300000000, 20249, 4),
    (7, 470, 500, 1029750, 1282700, 292800, 3193000, 4250, 4),
    (7, 500, 620, 1027300, 1282700, 292800, 3193000, 3900, 4),
    (7, 360, 620, 504251, 490625, 90775, 9600000000, 14893, 4),
    (9, 3, 1350, 45600, 38800, 9120, 160000000, 1400, 0),
    (9, 3, 1350, 45400, 38800, 9120, 160000000, 1350, 0),
]
SIGNED_INTERVAL_CAP = {
    (8, 3, 1350, 59875, 50000, 11250, 300000000, 1975, 4): 23500,
    (8, 3, 1350, 59550, 50000, 11250, 300000000, 1910, 4): 23500,
    (8, 3, 1350, 58017, 51612, 11700, 10000000000, 1876, 4): 23294,
    (8, 3, 1350, 57300, 49500, 10750, 290000000, 1825, 4): 23265,
    (8, 3, 1350, 58783, 52456, 11512, 10000000000, 1858, 4): 23278,
    (8, 3, 1350, 115222, 102936, 23550, 20000000000, 3664, 4): 46370,
    (8, 3, 1350, 346836, 311208, 70650, 23000000000, 10812, 4): 140160,
    (8, 3, 1350, 58001, 52268, 11775, 10000000000, 1772, 4): 23535,
    (8, 3, 1350, 59585, 54422, 12467, 10000000000, 1836, 4): 24520,
    (8, 3, 1350, 60911, 55502, 12335, 10000000000, 1843, 4): 25068,
    (8, 3, 1350, 60182, 55645, 12515, 10000000000, 1747, 4): 24921,
    (8, 3, 1350, 57200, 49500, 10750, 290000000, 1800, 5): 23265,
    (8, 3, 1350, 59225, 52300, 10950, 300000000, 1845, 5): 24581,
    (8, 3, 1350, 58850, 52300, 10950, 300000000, 1770, 5): 24581,
    (8, 3, 1350, 60800, 55300, 11350, 300000000, 1800, 5): 25991,
    (8, 3, 1350, 60320, 55300, 11350, 300000000, 1720, 5): 25991,
    (7, 457, 469, 3093380, 3868100, 922400, 9623000, 13340, 4): 1844607,
    (7, 454, 620, 691743, 673625, 124225, 14300000000, 20249, 4): 300355,
    (7, 470, 500, 1029750, 1282700, 292800, 3193000, 4250, 4): 602869,
    (7, 500, 620, 1027300, 1282700, 292800, 3193000, 3900, 4): 602869,
    (7, 360, 620, 504251, 490625, 90775, 9600000000, 14893, 4): 218005,
    (9, 3, 1350, 45600, 38800, 9120, 160000000, 1400, 0): 38800,
    (9, 3, 1350, 45400, 38800, 9120, 160000000, 1350, 0): 38800,
}
SIGNED_INTERVALS = [
    (0, 3, 179872, 268435455, 1275068397),
    (0, 4, 178185, 268435455, 1275068397),
    (0, 5, 176225, 335544315, 1275068397),
    (0, 6, 174225, 402653178, 1275068397),
    (1, 7, 172048, 469762041, 1275068397),
    (1, 8, 170108, 536870904, 1275068397),
    (2, 9, 163715, 603979767, 1275068397),
    (2, 11, 159918, 738197493, 1275068397),
    (3, 10, 160201, 671088630, 1275068397),
    (4, 12, 160809, 805306356, 1275068397),
    (5, 13, 311646, 872415219, 920887664),
    (6, 13, 941568, 920887664, 1275068397),
    (7, 14, 156018, 939524082, 1275068397),
    (7, 15, 154217, 1006632945, 1275068397),
    (8, 16, 156890, 1073741808, 1172948872),
    (9, 16, 160648, 1107057394, 1275068397),
    (10, 17, 158121, 1140850671, 1275068397),
    (10, 18, 156306, 1207959534, 1275068397),
    (11, 3, 172418, 268435455, 1275068397),
    (11, 4, 170832, 268435455, 1275068397),
    (11, 5, 169010, 335544315, 1275068397),
    (11, 6, 167145, 402653178, 1275068397),
    (11, 7, 165302, 469762041, 1275068397),
    (11, 8, 163489, 536870904, 1275068397),
    (12, 9, 167754, 603979767, 1275068397),
    (12, 10, 165900, 671088630, 1275068397),
    (13, 11, 164018, 738197493, 1275068397),
    (13, 12, 162216, 805306356, 1275068397),
    (13, 13, 160424, 872415219, 1275068397),
    (14, 14, 164409, 939524082, 1275068397),
    (14, 15, 162570, 1006632945, 1275068397),
    (15, 16, 160782, 1073741808, 1275068397),
    (15, 17, 159010, 1140850671, 1275068397),
    (15, 18, 157266, 1207959534, 1275068397),
    (16, 3, 9550557, 268435455, 1377208215),
    (16, 4, 9550833, 268435455, 1377207573),
    (16, 5, 9550473, 335544315, 1377206909),
    (16, 6, 9550349, 402653178, 1377206281),
    (16, 7, 9550371, 469762041, 1377205682),
    (16, 8, 9549876, 536870904, 1377205091),
    (16, 9, 9549591, 603979767, 1377204509),
    (16, 10, 9550111, 671088630, 1377204069),
    (16, 11, 9549796, 738197493, 1377203694),
    (16, 12, 9549194, 805306356, 1377203245),
    (16, 13, 9549558, 872415219, 1377202924),
    (16, 14, 9548931, 939524082, 1377202606),
    (16, 15, 9549187, 1006632945, 1377202361),
    (16, 16, 9549208, 1073741808, 1377202057),
    (16, 17, 9548527, 1140850671, 1377201959),
    (16, 18, 9548014, 1207959534, 1377201637),
    (16, 19, 9548514, 1275068397, 1377201728),
    (16, 20, 9548377, 1342177260, 1377201672),
    (17, 3, 2183552, 858541006, 1610612712),
    (17, 4, 2154892, 892208275, 1610612712),
    (17, 5, 2126527, 925867954, 1610612712),
    (17, 6, 2098616, 959494183, 1610612712),
    (17, 7, 2071238, 993051737, 1610612712),
    (17, 8, 2044140, 1026524125, 1610612712),
    (17, 9, 2017608, 1059850292, 1610612712),
    (17, 10, 1991465, 1092997351, 1610612712),
    (17, 11, 1965863, 1125887323, 1610612712),
    (17, 12, 1940578, 1158474089, 1610612712),
    (17, 13, 1915798, 1190631049, 1610612712),
    (17, 14, 1891412, 1222238300, 1610612712),
    (17, 15, 1867558, 1253073777, 1610612712),
    (17, 16, 1844082, 1282871366, 1610612712),
    (17, 17, 1820920, 1311176159, 1610612712),
    (17, 18, 1798263, 1337143186, 1610612712),
    (17, 19, 1775997, 1359278130, 1610612712),
    (17, 20, 1754267, 1374303908, 1610612712),
    (18, 3, 3179717, 268435455, 1432806569),
    (18, 4, 3179575, 268435455, 1432806157),
    (18, 5, 3179596, 335544315, 1432806052),
    (18, 6, 3179625, 402653178, 1432805931),
    (18, 7, 3179673, 469762041, 1432805771),
    (18, 8, 3179491, 536870904, 1432805441),
    (18, 9, 3179503, 603979767, 1432805353),
    (18, 10, 3179521, 671088630, 1432805258),
    (18, 11, 3179546, 738197493, 1432805144),
    (18, 12, 3179601, 805306356, 1432804970),
    (18, 13, 3179360, 872415219, 1432804756),
    (18, 14, 3179357, 939524082, 1432804702),
    (18, 15, 3179353, 1006632945, 1432804649),
    (18, 16, 3179348, 1073741808, 1432804599),
    (18, 17, 3179342, 1140850671, 1432804553),
    (18, 18, 3179332, 1207959534, 1432804511),
    (18, 19, 3179320, 1275068397, 1432804476),
    (18, 20, 3179302, 1342177260, 1432804451),
    (19, 3, 3175503, 268435455, 1515864965),
    (19, 4, 3175587, 268435455, 1515864491),
    (19, 5, 3175449, 335544315, 1515864155),
    (19, 6, 3175525, 402653178, 1515863712),
    (19, 7, 3175377, 469762041, 1515863415),
    (19, 8, 3175433, 536870904, 1515863053),
    (19, 9, 3175287, 603979767, 1515862741),
    (19, 10, 3175320, 671088630, 1515862470),
    (19, 11, 3175380, 738197493, 1515862094),
    (19, 12, 3175197, 805306356, 1515861925),
    (19, 13, 3175216, 872415219, 1515861709),
    (19, 14, 3175246, 939524082, 1515861450),
    (19, 15, 3175154, 1006632945, 1515861308),
    (19, 16, 3175064, 1073741808, 1515861130),
    (19, 17, 3175061, 1140850671, 1515860999),
    (19, 18, 3175057, 1207959534, 1515860873),
    (19, 19, 3175050, 1275068397, 1515860756),
    (19, 20, 3175040, 1342177260, 1515860651),
    (20, 21, 1260173, 1409286123, 1610612712),
    (20, 22, 1244796, 1476394986, 1610612712),
    (20, 23, 1229800, 1543503849, 1610612712),
    (21, 3, 137633, 536870904, 872415219),
    (21, 4, 136273, 536870904, 872415219),
    (21, 5, 134890, 536870904, 872415219),
    (21, 6, 133492, 536870904, 872415219),
    (21, 7, 132079, 536870904, 872415219),
    (21, 8, 130650, 536870904, 872415219),
    (21, 9, 129286, 603979767, 872415219),
    (21, 10, 127931, 671088630, 872415219),
    (22, 11, 126603, 738197493, 872415219),
    (22, 12, 125294, 805306356, 872415219),
]

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--skip-independent',action='store_true',help='skip the independent alternative population counts only')
    args = parser.parse_args()
    regressions()
    accounting_regressions()
    caps = check_uniform()
    check_signed()
    signed_coverage()
    finish(caps)
    if not args.skip_independent:
        independent_counts()
