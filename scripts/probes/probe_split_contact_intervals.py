#!/usr/bin/env python3
"""Replay the repeated-factor certificates by local row spans and interval polynomials."""
# SPDX-License-Identifier: MIT OR Apache-2.0
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from math import comb

if __package__:
    from . import probe_split_contact_weights as cert
    from . import probe_symmetric_intervals as alt
else:
    import probe_split_contact_weights as cert
    import probe_symmetric_intervals as alt

N = 2**30


def radial_blocks():
    """Check every relevant quadratic block. The two new coefficient rows
    must vanish solely by the contact relations, without testing examples."""
    tested = 0
    for order in range(14):
        for m in range(order + 1):
            for power in range(m + 3):
                # The corresponding monomials are u^i S^j V^k.
                ks = [k for k in range(3) if 0 <= power - k <= m]
                rows = [[comb(k, z) for k in ks] for z in range(min(3, order - m))]

                def in_span(vector, more=()):
                    v = [Fraction(x) for x in vector]
                    basis = {}
                    for row in [*rows, *more]:
                        a = [Fraction(x) for x in row]
                        for c in range(len(v)):
                            if not a[c]:
                                continue
                            if c not in basis:
                                basis[c] = [x/a[c] for x in a]
                                break
                            a = [x-a[c]*y for x, y in zip(a, basis[c])]
                    for c, row in sorted(basis.items()):
                        v = [x-v[c]*y for x, y in zip(v, row)]
                    assert not any(v)

                top = [int(k == 2) for k in ks]
                for k in ks:
                    j = power - k
                    i = m - j
                    unit = [int(c == k) for c in ks]
                    if m < order-2 or (k == 2 and 2*i+j < order):
                        in_span(unit)
                    if k < 2 and m == order-2:
                        in_span(unit, [top])
                    if k == 1 and 2*i+j < order:
                        # [u^i S^j](B+S T_X) = B_ij + (i+1) T_(i+1,j-1)
                        target = [int(c == 1) + (i+1)*int(c == 2) for c in ks]
                        in_span(target)
                        tested += 1
                # Delta=(B+2zT)^2-4T(A+zB+z^2T), charging 2*order-2.
                if m < order:
                    in_span([1 for k in ks])
                if m < order-1:
                    in_span(ks)
    return tested


def refinements(key):
    q, b, original = key
    if key not in cert.SPLITS:
        yield original, -1
        return
    degrees = dict(original)
    assert set(degrees) <= {1, 2}
    n = degrees[2]
    for j in range(n + 1):
        pairs = ((1, degrees.get(1, 0)), (2, j), (2, n-j))
        yield tuple((power, d) for power, d in pairs if d), j


def classes(layers, common):
    if common < 0:
        return
    for i, (power, a) in enumerate(layers):
        if power == 2:
            yield i, a, common > 0
            common = 0


def sites(layers, common, b):
    for o, hit, miss in alt.all_sites(layers, b+2):
        # Count positive derivative marks to find the vertical order,
        # independently of the discriminant-based reconstruction.
        m = hit["content"] + sum(power*hit[f"root{i}0"] for i, (power, _) in enumerate(layers))
        for i, a, shared in classes(layers, common):
            l = hit[f"root{i}0"]
            v = sum(hit[f"root{i}{j}"] > 0 for j in range(a)) - l
            assert 0 <= v <= l and hit[f"disc{i}"] == l*(l-1)+v*v
            if shared:
                hit[f"red{i}"] = max(o-l-1, 0)
                miss[f"red{i}"] = 0
            else:
                discount = min(o, 2 if m < o-1 else 1)
                cost = o*l-(l-v)*discount
                hit[f"Bpole{i}"] = miss[f"Bpole{i}"] = cost
        yield o, hit, miss


@cache
def intercept(layers, common, b, items):
    prices = dict(items)
    assert all(k == "freq" or x >= 0 for k, x in items)
    return max(10**6*o - min(alt.dot(prices, hit), alt.dot(prices, miss))
               for o, hit, miss in sites(layers, common, b))


def resources(layers, common, d, t, b):
    """Represent all resource bounds by affine functions of the weight D."""
    a = sum(m*n for m, n in layers)
    for index, (scale, start, slope) in enumerate(alt.vertices(layers, d, t, b), -1):
        for i, degree, shared in classes(layers, common):
            excess = -(a+2)*d+2 if i == index else 0
            dr = int(i == index)
            if shared:
                start[f"red{i}"] = scale*(1-(degree+1)*d)-excess
                slope[f"red{i}"] = scale-dr
            else:
                start[f"Bpole{i}"] = scale*degree*(1-d)+(b-1)*excess
                slope[f"Bpole{i}"] = scale*degree+(b-1)*dr
        yield scale, start, slope


def special(key, layers, d, t, L, degree, smt):
    q, b, _, common = key
    left = b*d-2
    for edge, h, a, penalties, prices, point in cert.SPECIAL[key]:
        right = b*d - 3 + d*edge//1000
        assert left <= right < (b+1)*d-2
        assert h >= 2 and min([a, *prices.values(), *penalties.values()]) >= 0
        value = None
        for o, hit, miss in sites(layers, common, b):
            assert alt.dot(penalties, miss) == 0
            price = alt.dot(prices, hit)
            assert price == alt.dot(prices, miss)
            m = max(0, a-alt.dot(penalties, hit))
            charge = alt.rank(m, h)-alt.rank(m-o, h-2)-price
            value = charge if value is None else max(charge, value)
        for scale, start, slope in resources(layers, common, d, t, b):
            bias, loss = scale*a*t - alt.dot(penalties, start), alt.dot(penalties, slope)
            assert loss >= 0 and bias-loss*right >= scale*(right+h*(d-1))
            assert 2*(bias-loss*left) < scale*d*(L-4*degree**2-h*degree)

            def surplus(D):
                W = bias - loss*D
                # Use the tangent as an affine extension from values at
                # W0 and W0+1. The second difference of the source is 16.
                at = alt.lower(point, h, d, D, 2)
                derivative = alt.lower(point+1, h, d, D, 2) - at - 8
                cost = scale*N*value + alt.dot(prices, start) + D*alt.dot(prices, slope)
                return scale*at + derivative*(W-scale*point) - 8*d*cost
            alt.check_range(left, right, surplus, True, smt)
        left = right+1
    assert left == (b+1)*d-2


def quadratic(q, d, t, L, degree, smt):
    cases = special_count = 0
    for b in range(2, cert.CUT[q]):
        r = 50000
        left, right = b*d-2, (b+1)*d-3

        def tests(h):
            diff = alt.rank(r, h) - alt.rank(r, h-2)
            jump = alt.rank(r, h-2) - alt.rank(r-1, h-2)
            return diff, jump

        def midpoint(h):
            origin, delta = tests(h)
            return Fraction(alt.lower(r*t, h, d, (left+right)//2, 2) - 8*d*N*origin, delta)

        if q == 4 and b == 9:
            r, h = 200000, 89360
        else:
            h = max(range(500, r+1, 500), key=midpoint)
        assert 2*((r*t-1)//d)+h*b < L
        assert r*t-right >= h*(d-1)
        origin, delta = tests(h)
        assert delta > 0
        for o in range(b+3):
            assert alt.rank(r, h) - alt.rank(r-o, h-2) <= origin + delta*o
        for original in alt.all_profiles(b-2):
            for layers, common in refinements((q, b, original)):
                key = q, b, original, common
                cases += 1
                if key in cert.SPECIAL:
                    special(key, layers, d, t, L, degree, smt)
                    special_count += 1
                    continue
                if common >= 0:
                    cap = b
                    prices = cert.DIVIDED[key]
                else:
                    cap = 11
                    prices, = [p for r0, b0, p in cert.PRICES[original]
                               if r0 in (0, q) and b0 in (0, b)]
                bound = intercept(layers, common, cap, tuple(prices.items()))
                for scale, start, slope in resources(layers, common, d, t, cap):
                    def surplus(D):
                        need = alt.lower(r*t, h, d, D, 2) - 8*d*N*origin
                        paid = N*scale*bound + alt.dot(prices, start) + D*alt.dot(prices, slope)
                        return 10**6*scale*need - 8*d*delta*paid
                    alt.check_range(left, right, surplus, True, smt)
    return cases, special_count


def verify(q, smt):
    num, order, h0, divisor, first, price = cert.CONFIG[q]
    d, t = N//q-1, -(-N*num//100000)
    top = t*order-1
    degree, L = top//(d-1), N//divisor
    assert alt.raw(top+1, h0, d) > N*alt.rank(order, h0)
    assert h0*L+degree <= N
    assert set(cert.BOARDS[q]) == set(range(2, h0+1))
    high = 0
    for v, rows in cert.BOARDS[q].items():
        lo = cert.CUT[q]*d-2 if v == 2 else v*(d-1)
        for r, h, a, b, c, hi in rows:
            assert h >= v and min(a,b,c) >= 0 and lo <= hi <= top
            for o in range(degree+v+1):
                m = max(0, a-b*max(o-1, 0)-c*max(-(-o//2), o-v))
                assert alt.rank(m, h)-alt.rank(m-o, h-v) <= r*r

            def W(D):
                return a*t-(b+c)*D+(b+c*v)*(d-1)
            assert W(hi)-hi >= h*(d-1)
            assert v*((W(lo)-1)//d)+h*degree < L-degree*(degree+1)
            alt.check_range(lo, hi, lambda D: alt.lower(W(D), h, d, D, v)-8*d*N*r*r,
                            True, smt)
            lo = hi+1
            high += 1
        assert lo == top+1
    count, special_count = quadratic(q, d, t, L, degree, smt)
    M = N-(h0-1)*L-degree
    assert M > max(degree, first-1+(2*first-4)*d, Fraction(N-d,t-d))
    linear = sum(alt.check_linear(d, t, b*d-1, min(top,(b+1)*d-2), b,
                                  M, degree, price, smt) for b in range(first, degree+1))
    dim = ((10000+price)*N+10000*degree)//20000
    rank_defect = M-dim
    assert rank_defect > 1
    integral = (M-1)//(rank_defect-1)
    assert rank_defect+1 > (2+12*degree)*integral+5
    assert 6*d*M*M < 2**157
    assert t*M*(M-2) > N*(M-2)+M*(M-1)*d
    print(f"1/{q}: {high} high bands, {count} quadratic cases ({special_count} weighted), "
          f"{linear} linear pieces. First failure at least {N-t+1:,}.")
    return N-t, count, special_count


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--smt", action="count", help="check all real intervals with Z3")
    args = parser.parse_args()
    if args.smt and args.smt > 1:
        parser.error("--smt may be given at most once")
    args.smt = bool(args.smt)
    if not __debug__:
        raise SystemExit("Use Python without -O")
    print("Local coefficient constraints checked:", radial_blocks())
    assert set(alt.all_profiles(9)) == set(cert.PRICES)
    assert [verify(q, args.smt) for q in (2,4,8,16)] == [
        (323411037,187,1), (555017148,120,1), (713716190,200,9), (822217801,288,4)]
    print("All split-layer interval checks passed.")
