#!/usr/bin/env python3
"""Exact certificate for pp26-sixteenth.md; run from the checkout root.

No floating point, network, third-party packages, or assertions disabled.
The lattice counters and prior degree prices are imported from the cited
interval proof; new graph, regression, profiles and coverage are here.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()

import itertools
from math import comb, factorial
from fractions import Fraction
from functools import cache

from probe_mca_sixteenth_interval_checks import alt, small

from probe_mca_capped_rank import mixed, single, trans
from probe_mca_interval_minor import popz, rankj
from probe_mca_signed_minor import ac, n
from probe_mca_signed_minor import c as capped
from probe_mca_sixteenth_minor import D, Q, R, g0, g1, g2, k, rows

if not __debug__:
    raise RuntimeError("requires assertions")

A = 213760000
g0 = (5700, 242, 88)
rows = rows.copy()
for key in ("L1", "T"):
    row = list(rows[key])
    row[1] = 454
    rows[key] = tuple(row)
row = list(rows["N"])
row[4], row[5], row[6], row[10], row[12] = 12, 12*D, 13*D, 125000, 1350
rows["N2"] = tuple(row)
P, B, exceptional = ac.P, capped.B, ac.exceptional
assert n == 2**30 and k == n // 16 and D == k - 1 and P // 2**128 == B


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
    assert d == 20 and 430 <= h <= 453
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


def chamber_certificates():
    """All vertices of the four translated graph polytopes, for r>=60.

    Stable rational vertex cones with period dividing two imply an Ehrhart
    quasi-polynomial of degree <=5.  Together with the finite differences
    below this certifies the leading coefficients, not merely samples them.
    """
    normals = [tuple(-int(i==j) for j in range(5)) for i in range(5)]
    normals += [(1,1,1,1,1), (0,1,1,1,1), (0,0,1,2,3), (0,0,0,1,2)]

    def inverse(rows):
        matrix = [[Fraction(x) for x in row] + [Fraction(int(i==j)) for j in range(5)]
                  for i,row in enumerate(rows)]
        for j in range(5):
            pivot = next((i for i in range(j,5) if matrix[i][j]),None)
            if pivot is None:
                return None
            matrix[j],matrix[pivot] = matrix[pivot],matrix[j]
            divisor = matrix[j][j]
            matrix[j] = [x/divisor for x in matrix[j]]
            for i in range(5):
                if i != j:
                    multiple = matrix[i][j]
                    matrix[i] = [a-multiple*b for a,b in zip(matrix[i],matrix[j])]
        return [row[5:] for row in matrix]

    def dot(left,right):
        return sum(a*b for a,b in zip(left,right))

    bases = []
    for indices in itertools.combinations(range(9),5):
        inv = inverse([normals[i] for i in indices])
        if inv is not None:
            bases.append((indices,inv))
    checked = vertices = 0
    for h in range(430,454):
        body,factor,sep = (h-1,19,5,3),(h,20,7,4),(h-1,19,4,2)
        slope = (0,)*5 + body
        for a,b in itertools.product(range(2),repeat=2):
            offset = (0,)*5 + tuple(-a*x-b*y for x,y in zip(factor,sep))
            for indices,inv in bases:
                vs = [dot(row,[slope[i] for i in indices]) for row in inv]
                vo = [dot(row,[offset[i] for i in indices]) for row in inv]
                ss = [slope[i]-dot(normal,vs) for i,normal in enumerate(normals)]
                s60 = [60*ss[i]+offset[i]-dot(normal,vo)
                       for i,normal in enumerate(normals)]
                if all(x>=0 and y>=0 for x,y in zip(s60,ss)):
                    assert all(x != 0 or y == 0 for x,y in zip(s60,ss))
                    assert all(x.denominator in (1,2) for x in vs+vo)
                    vertices += 1
                else:
                    assert any(x<0 and y<=0 for x,y in zip(s60,ss))
                checked += 1
    print("stable vertex bases",checked,"feasible",vertices,"period divides 2",flush=True)


def regressions():
    small()  # Independent small populations, moments and local ranks.
    chamber_certificates()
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
    for h in range(430, 454):
        d = 20
        body, factor, sep = (h-1,d-1,5,3), (h,d,7,4), (h-1,d-1,4,2)
        first, second = graph_derivatives(h,d)
        assert first/5+second/20 == Fraction(129659*h-1503327,8)
        old_raw = (k+1)**4 * Fraction(1175420*h-13626485,72)
        assert -(-old_raw.numerator//old_raw.denominator) == single(k,A,h,d,7,2)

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


profiles = {
    "primary": ((76, 88, 5700, 20), []),
    "early": ((141, 164, 9400, 38), trans(2200, 85, 24)),
    "midH": ((5000, 5750, 410000, 1330), trans(1350, 42, 12)[:1]),
    "mid": ((5000, 5830, 1050000, 1460), trans(1350, 42, 12)[1:]),
    "peel": (
        (12000, 13800, 50000000, 3381),
        [
            (4, 4, 10, 8, 2),
            (4, 4, 10, 8),
            (4, 4, 10, 4, 1, 4 * D // 3),
            (3, 3, 9, 4, 2, 4 * D // 3),
            (3, 3, 9, 8, 3),
            (3, 3, 8, 19, 2),
            (3, 3, 7, 24, 2),
            (3, 3, 9, 16),
            (3, 3, 8, 23),
            (3, 3, 7, 27),
            (2, 2, 6, 28, 2),
        ],
    ),
    "peel9": ((12000, 13800, 50000000, 3381), [(3, 3, 9, 13, 2)]),
    "short": (
        (6000, 7300, 190000, 1670),
        [(590, 3, 8, 4), (540, 3, 8, 21), (620, 3, 7, 4), (650, 2, 6, 4), (550, 2, 6, 20, 2)],
    ),
}


def params(name, z):
    w, l, r, x, y, lo, hi, m, W, L, V, H, i, b = rows[name]
    U = W * (45 if name in ("T", "U") else 47) // 100
    if w == 8:
        if z == 4 and name in ("IV", "VI"):
            U = 46 * W // 100
        if z == 4:
            if name == "I":
                V, i = 172500, 1965
            elif name not in ("VI", "VII"):
                i -= 15
        else:
            i = 1850 if name == "I" else i - 40
    if z == 4 and w == 8:
        changes = {
            "I": (23500, 172500, 1975),
            "IV": (23658, 161500, 1860),
            "IVb": (23581, 159000, 1790),
            "V": (23981, 158500, 1790),
            "VI": (25438, 161500, 1850),
            "VII": (25591, 159500, 1750),
        }
        if name in changes:
            U, V, i = changes[name]
    return w, l, r, x, y, lo, hi, m, W, L, V, H, i, b, U


def signed(name, z):
    w, l, r, x, y, lo, hi, m, W, L, V, H, i, b, U = params(name, z)
    assert z in ([4, 5] if w == 8 else [4] if w == 7 else [None])
    assert H - r >= max(V, m + b * i + W) and i > 0 and max(H, (m + i * b) * A) < P
    assert (m + i * b) * A > i * (hi + A - D)
    price = mixed(k, A, (r, max(y, w + 3), w), (H, V, W))
    if z is None:
        U = W
        z = 0
    N, J = population(H, V, W, L, U)
    gs = range((m + i - 1) // i + b + 1)
    ranks = [rankj(m + i * (b - g), W, L, H, U) for g in gs]
    values = []
    for h in (l, r):
        costs = [ranks[g] - rankj(m + i * (b - g) - g, W - w, L - 2, H - h, U - z) for g in gs]
        assert costs[-1] == 0
        peak = max(costs)
        for d in range(x, y + 1):
            Np, Jp = population(H-h, V-d, W-w, L-2, U-z)
            size = N - Np
            assert size > 0
            for t in (max(lo, d * D), hi):
                assert d * D <= t <= hi
                F = size * (m * A + i * ((b - 1) * A + D - t)) + Np * t - D * (J - Jp) - n * peak
                values.append((F // ((m + (b - 1) * i) * size), h, d, t, costs.index(peak), F))
    print("signed", name, z, U, i, V, len(gs), min(values), "price", price, flush=True)
    assert min(values)[0] > 0
    return price


def check_signed():
    return {
        name: max(
            signed(name, z) for z in ([4, 5] if row[0] == 8 else [4] if row[0] == 7 else [None])
        )
        for name, row in rows.items()
    }


def uniform(name):
    (m, W, H, L), corners = profiles[name]
    U = W * (49 if name in ("mid", "peel") else 47) // 100
    V = (m * A - 1) // D
    assert H >= V >= m + W and max(H, m * A) < P
    N, J = population(H, V, W, L, U)
    assert N == count(H, V, W, L, U)
    surplus = m * A * N - D * J - n * rankj(m, W, L, H, U)
    margins = [surplus]
    for x, y, w, t, *opt in corners:
        a, eta = opt + [1, A - D][len(opt) :]
        assert 0 < eta <= A - D and t >= max(y, 4)
        loss = 0
        # z >= 2a by the monomial attaining the third exponent.
        for j in range(1, 1 + min(H // x, V // y, W // w, L // a, U // (2 * a))):
            v = min(V - j * y, (m * A - 1 - j * t * D - (j - 1) * eta) // D)
            if v < 0:
                break
            loss += eta * count(H - j * x, v, W - j * w, L - j * a, U - 2 * a * j)
        assert loss > 0
        margins.append(surplus - loss)
    print(
        "uniform",
        name,
        (m, W, H, L, V, U),
        surplus,
        min(margins),
        [t // (m * N) for t in margins],
        flush=True,
    )
    assert min(margins) > 0
    return H, V, W


def finish(fees):
    """Cover all shapes, with two separately justified survivor reservations."""
    caps = {key: uniform(key) for key in profiles}
    assert caps["peel9"] == caps["peel"]
    assert caps["primary"] == g0
    assert 20 * D < Q < 21 * D and 14 * D < R < 15 * D and Q == 1378416046
    assert all(x <= y for x, y in zip(caps["midH"], caps["mid"]))

    def price(g, key):
        return mixed(k, A, g, caps[key])

    def prefix(res):
        def sub(g):
            return tuple(x - y for x, y in zip(g, res))

        peel = 0 if res[2] == 8 else price(sub(g2), "peel")
        if res[2] == 0:
            peel = max(peel, *[fees[key] for key, row in rows.items() if row[0] > 7])
        costs = [
            exceptional(k, A, (g0[0], g0[1], g0[2] + 2)),
            price(sub(g0), "early"),
            price(sub(g1), "mid"),
            peel,
        ]
        print("prefix", res, costs, sum(costs))
        return sum(costs)

    fixed = [prefix((0, 0, 0)), prefix((430, 20, 7)), prefix((500, 20, 8))]
    last = [price(g2, "peel"), price(g2, "short")] + [
        fees[key] for key, row in rows.items() if row[0] == 7
    ]
    print("final cuts", last)
    assert A - D > 4 * D // 3 and 4 * D + 3 * (4 * D // 3) + 2 >= 8 * D - 1
    # Include all possible Peel products through w=10. Short is only a singleton cut.
    direct = {}
    reserved = []
    linear_reserved = []
    old_reserved = []
    count = 0
    for w in range(3, 11):
        for a in range(1, w // 3 + 1):
            peak = (0,)
            for d in range((w + 2) // 3, 43):
                intervals = []
                for key in ("peel", "peel9", "short"):
                    if key == "short" and (w == 10 or (w >= 8 and a >= 2)):
                        continue
                    for x, y, z, t, *opts in profiles[key][1]:
                        power, e = opts + [1, A - D][len(opts) :]
                        if w >= z and a >= power and d >= y:
                            intervals.append(
                                (t * D, P if e == A - D else 4 * D + 3 * e + 2, x, 1350)
                            )
                for z, l, r, x, y, u, v, *_ in rows.values():
                    if w == z and a == 2 and x <= d <= y:
                        intervals.append((u, v, l, r))
                intervals.sort()
                for h in range(d, 1351):
                    count += 1
                    start = max(4 * D + 3, d * D)
                    for u, v, l, r in intervals:
                        if l <= h <= r and u <= start:
                            start = max(start, v + 1)
                    if start > P:
                        continue
                    assert w <= 7 or (w <= 9 and a == 1), (h, d, w, a, start)
                    old_price = single(k, A, h, d, w, a)
                    bill = interval_graph(h, d) if (w, a, d) == (7, 2, 20) and h >= 430 else old_price
                    item = (bill, h, d, w, a)
                    if h >= 430 and (d, w, a) == (20, 7, 2):
                        reserved.append(item)
                        old_reserved.append((old_price, h, d, w, a))
                    elif h >= 500 and d >= 20 and (w, a) == (8, 1):
                        linear_reserved.append(item)
                    else:
                        peak = max(peak, item)
            direct[w, a] = peak[0]
            print("direct", w, a, peak)
    # For a reserved final factor, only an index-ten product could have
    # been peeled. It uses the first uniform corner as the survivor has a=2.
    assert g2[2] - 7 == 3 and profiles["peel"][1][0] == (4, 4, 10, 8, 2)
    assert all(peak == 0 for (w, a), peak in direct.items() if w >= 8 and a >= 2)
    pair = 2 * max(direct[3, 1], direct[4, 1])
    peak = max(*last, pair, *direct.values())
    assert len(reserved) == 24 and max(reserved)[1] == 453
    print("examined", count, "pair", pair, "peak", peak, "special", max(reserved))
    print("linear reservation", len(linear_reserved), max(linear_reserved))
    print("old quadratic total", fixed[1] + max(old_reserved)[0])
    assert fixed[1] + max(old_reserved)[0] > B
    for i, v in enumerate([peak, max(reserved)[0], max(linear_reserved)[0]]):
        print("total", fixed[i] + v, "spare", B - fixed[i] - v)
        assert B >= fixed[i] + v
    print("PASS", A, n - A + 1)


if __name__ == "__main__":
    regressions()
    finish(check_signed())
    independent_counts()
