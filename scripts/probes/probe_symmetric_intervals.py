#!/usr/bin/env python3
"""Alternate local ranks and exact real interval checks for the four list floors."""
# SPDX-License-Identifier: MIT OR Apache-2.0
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache

if __package__:
    from . import probe_symmetric_all as cert
else:
    import probe_symmetric_all as cert

N = 2**30


@cache
def rank(m, h):
    """Sum the sizes of the anti-diagonals of the local exponent rectangle.

    At u-degree i the number of diagonals of length at least j+1 is
    i+h+1-2j. Keep j below min(m-i,i+1,h+1). Sum first in i.
    """
    if m <= 0:
        return 0
    r = min(h, (m - 1) // 2)
    # For j = 0..r, i ranges from j through m-1-j and averages (m-1)/2.
    t0, t1, t2 = r + 1, r * (r + 1) // 2, r * (r + 1) * (2 * r + 1) // 6
    ans = ((m + 2 * h + 1) * (m * t0 - 2 * t1) - 4 * (m * t1 - 2 * t2)) // 2
    assert ans == cert.contact(m, h)
    return ans


def raw(w, h, d):
    """Direct monomial count used only for the small primary."""
    return sum(max(0, w - d * i - (d - 1) * j)
               for i in range(w // d + 1) for j in range(h + 1))


def parabola(w, h, d):
    """Eight d times the unrounded source, by midpoint and variance of the rows."""
    # z runs from w to w-h(d-1), so mean z = mid/2.
    step = d - 1
    mid = 2 * w - h * step
    return ((h + 1) * mid * (mid + 2 * d)
            + (h + 1) * h * (h + 2) // 3 * step**2)


def lower(w, h, d, D, v):
    return parabola(w, h, d) - parabola(w - D, h - v, d) - (h + 1 - v) * d**2


def check_range(lo, hi, function, strict, smt):
    """Nonnegative concave quadratic on the entire interval, optionally by real QE."""
    assert lo <= hi
    f, last = function(lo), function(hi)
    first = function(lo + 1) - f
    second = function(lo + 2) - f - 2 * first
    assert second <= 0
    n = hi - lo
    assert last == f + first * n + second * n * (n - 1) // 2
    assert min(f, last) > 0 if strict else min(f, last) >= 0
    if smt:
        import z3
        x = z3.Real("weight")
        solver = z3.SolverFor("QF_NRA")
        solver.add(lo <= x, x <= hi, function(x) <= 0 if strict else function(x) < 0)
        assert solver.check() == z3.unsat


def all_profiles(maximum):
    """Partition the total ordinate degree by listing each multiplicity separately."""
    out = set()
    for count in range(maximum + 1):
        for parts in combinations_with_replacement(range(1, maximum + 1), count):
            if sum(parts) <= maximum:
                out.add(tuple(sorted(Counter(parts).items())))
    return sorted(out)


def dot(coeff, row):
    return sum(price * row[key] for key, price in coeff.items())


def all_sites(layers, bound):
    """Unpack the site costs directly, once per incidence flag."""
    a = sum(i * x for i, x in layers)
    ranges = [list((l, w - l) for w in range(n + 1) for l in range((w + 1) // 2, w + 1))
              for _, n in layers]
    for parts in product(*ranges):
        h0 = sum(k * x for (k, _), (x, _) in zip(layers, parts))
        v0 = sum(k * y for (k, _), (_, y) in zip(layers, parts))
        static = {}
        for i, ((_, n), (x, y)) in enumerate(zip(layers, parts)):
            static[f"disc{i}"] = x * (x - 1) + y * y
            for j in range(i):
                static[f"res{i}{j}"] = x * parts[j][0] + y * parts[j][1]
            for j in range(n):
                static[f"root{i}{j}"] = max(x - j, -((j - x - y) // 2), 0)
        for o in range(bound + 1):
            coefficient = [max(0, o - j - 2, -((j - o) // 2)) for j in range(a + 1)]
            for content in range(bound + 1):
                m = content + h0
                if o > min(m + 2, m + content + v0):
                    continue
                hit = dict(static, content=content, top=max(content, coefficient[a]),
                           freq=1, sep=max(0, o - 1))
                for i, (x, _) in enumerate(parts):
                    hit[f"pole{i}"] = x * max(0, o - (1 if m >= o - 1 else 2))
                for j in range(a):
                    u = max(0, h0 - j, -((j - h0 - v0) // 2))
                    hit[f"all{j}"] = max(content + u, coefficient[j])
                miss = {k: (0 if k in ("freq", "sep") or k.startswith("root") else
                            hit["top"] if k.startswith("all") else v)
                        for k, v in hit.items()}
                yield o, hit, miss


@cache
def intercept(layers, items):
    prices = dict(items)
    assert all(k == "freq" or v >= 0 for k, v in items)
    bound = max(100000 * o - min(dot(prices, hit), dot(prices, miss))
                for o, hit, miss in all_sites(layers, 12))
    assert bound == cert.upper_cost(layers, items)
    return bound


def vertices(layers, d, t, b):
    """Represent each resource by its affine interpolation from D=0 and D=1."""
    a = sum(power * degree for power, degree in layers)
    for k in range(-1, len(layers)):
        def cost(D):
            E = D - 2 * (d - 1)
            extra = E - a * d
            w = [Fraction(extra, power) if i == k else 0
                 for i, (power, _) in enumerate(layers)]
            values = dict(top=extra, sep=D - d + 1, content=extra if k < 0 else 0, freq=t)
            for j in range(a):
                values[f"all{j}"] = E - j * d
            for i, (_, n) in enumerate(layers):
                values[f"pole{i}"] = n * D + b * w[i]
                values[f"disc{i}"] = (n - 1) * (n * d + 2 * w[i])
                for j in range(i):
                    m = layers[j][1]
                    values[f"res{i}{j}"] = n * m * d + m * w[i] + n * w[j]
                for j in range(n):
                    values[f"root{i}{j}"] = w[i] + (n - j) * d
            return values
        v0, v1 = cost(0), cost(1)
        scale = 1 if k < 0 else layers[k][0]
        assert all((v * scale).denominator == 1 for v in (*v0.values(), *v1.values()))
        yield scale, {j: int(v0[j] * scale) for j in v0}, {
            j: int((v1[j] - v0[j]) * scale) for j in v0}


def special_case(q, b, layers, d, t, stock, b0, smt):
    lo = b * d - 2
    for end, h, a, penalty, discount, tangent in cert.SPECIAL[q, b, layers]:
        assert h >= 2 and min([a, *penalty.values(), *discount.values()]) >= 0
        assert all(j == "sep" or j.startswith("root") for j in penalty)
        assert all(j == "content" or j.startswith("disc") for j in discount)
        hi = b * d - 3 + end * d // 1000
        assert lo <= hi < (b + 1) * d - 2
        bias = None
        for o, hit, miss in all_sites(layers, b + 2):
            local = max(0, a - dot(penalty, hit))
            saving = dot(discount, hit)
            assert saving == dot(discount, miss)
            total = rank(local, h) - rank(local - o, h - 2) - saving
            bias = total if bias is None else max(total, bias)
        for scale, base, slope in vertices(layers, d, t, b):
            start = scale * a * t - dot(penalty, base)
            loss = dot(penalty, slope)
            assert loss >= 0
            assert start - loss * hi >= scale * (hi + h * (d - 1))
            assert d * scale * (stock - 4 * b0**2 - h * b0) > 2 * (start - loss * lo)

            def check(D):
                W = start - loss * D
                # Homogenize the parabolas in (W,D,1) to avoid rational rounding.
                def row(value, cap):
                    mid = 2 * value - scale * cap * (d - 1)
                    return ((cap + 1) * mid * (mid + scale * 2 * d)
                            + (cap + 1) * cap * (cap + 2) // 3 * (scale * (d - 1))**2)
                source = row(W, h) - row(W - D * scale, h - 2) - (h - 1) * (d * scale)**2
                total = scale * bias * N + dot(discount, base) + D * dot(discount, slope)
                return source - 8 * (W - tangent * scale)**2 - 8 * d * scale * total

            check_range(lo, hi, check, True, smt)
        lo = hi + 1
    assert lo == (b + 1) * d - 2


def check_quadratics(q, d, t, stock, b0, smt):
    r = 50000
    ntests = 0
    for b in range(2, cert.CUTOFF[q]):
        lo, hi = b * d - 2, (b + 1) * d - 3
        assert b <= 10

        def demand(h):
            jump = rank(r, h - 2) - rank(r - 1, h - 2)
            base = rank(r, h) - rank(r, h - 2)
            value = lower(r * t, h, d, (lo + hi) // 2, 2) - 8 * d * N * base
            return Fraction(value, jump)

        h = max(range(500, r + 1, 500), key=demand)
        origin = rank(r, h) - rank(r, h - 2)
        delta = rank(r, h - 2) - rank(r - 1, h - 2)
        assert 2 * ((r * t - 1) // d) + h * b0 < stock
        assert delta > 0 and r * t - hi >= (h - 2) * (d - 1)
        for i in range(b + 3):
            assert rank(r, h) - rank(r - i, h - 2) <= origin + i * delta
        for layers in all_profiles(b - 2):
            ntests += 1
            if (q, b, layers) in cert.SPECIAL:
                special_case(q, b, layers, d, t, stock, b0, smt)
                continue
            prices, = [p for den, j, p in cert.PRICES[layers] if den in (0, q) and j in (0, b)]
            bias = intercept(layers, tuple(prices.items()))
            for scale, base, slope in vertices(layers, d, t, 10):
                def surplus(D):
                    need = lower(r * t, h, d, D, 2) - 8 * d * N * origin
                    cost = scale * N * bias + dot(prices, base) + D * dot(prices, slope)
                    return 100000 * scale * need - 8 * d * delta * cost
                check_range(lo, hi, surplus, True, smt)
    return ntests


def check_linear(d, t, lo, hi, b, M, b0, price, smt):
    r = 200000
    h = max(range(r // 80, r + 1, r // 80),
            key=lambda x: cert.mean_floor(d, t, (lo + hi) // 2, r, x))
    assert M > (r * t - 1) // d + b * h
    origin = rank(r, h) - rank(r, h - 1)
    delta = rank(r, h - 1) - rank(r - 1, h - 1)
    assert delta > 0 and r * t - hi >= (h - 1) * (d - 1)
    for i in range(b0 + 2):
        assert rank(r, h) - rank(r - i, h - 1) <= origin + i * delta

    def margin(D, j, rebate):
        quota = lower(r * t, h, d, D, 1) - 8 * d * N * origin
        need = (2 * b - 1) * D + b - b**2 * d + (j * (j + 1) + 1) * N
        return (20000 * j * quota - 8 * d * delta * (10000 * need - price * N)
                + 160000 * d * delta * N * rebate)

    def passes(j, a=None):
        rebate = 0 if a is None else cert.saved(d, t, hi, a, j, M - b0)
        if rebate:
            assert 0 < rebate < 1 and j > 1
            if not a:
                assert (1 - rebate) * (j - 1) * N >= hi - d + 1
            else:
                c = max(0, j - 1 - a)
                i = a - 1 if c else j - 1
                v = Fraction(d, N) - Fraction(t, N)**2 + Fraction(t - d, N * (M - b0))
                gap = (t + N * c) * (1 - rebate) - (hi - (i + 1) * d + 1)
                assert gap > 0 and gap**2 > N**2 * v * rebate * (1 - rebate)
        # Rebate contributes a constant to the polynomial.
        if min(margin(x, j, rebate) for x in (lo, hi)) < 0:
            return False
        adjust = 160000 * d * delta * N * rebate
        assert adjust.denominator == 1
        check_range(lo, hi, lambda x: margin(x, j, 0) + int(adjust), False, smt)
        return True

    def one(a):
        return any(passes(j, a) for j in range(1, b + 3))

    if one(None) or all(one(a) for a in range(b)):
        return 1
    assert lo < hi
    mid = (lo + hi) // 2
    return (check_linear(d, t, lo, mid, b, M, b0, price, smt)
            + check_linear(d, t, mid + 1, hi, b, M, b0, price, smt))


def check(q, smt):
    a0, order, cap, divisor, start, price = cert.CONFIG[q]
    d, t = N // q - 1, -(-N * a0 // 100000)
    cut = t * order - 1
    b0, L = cut // (d - 1), N // divisor
    assert raw(cut + 1, cap, d) > N * rank(order, cap)
    assert cap * L + b0 <= N
    assert cap in (5, 6) and set(cert.BOARDS[q]) == set(range(2, cap + 1))
    count = 0
    for v, bounds in cert.BOARDS[q].items():
        lo = cert.CUTOFF[q] * d - 2 if v == 2 else v * (d - 1)
        for r, h, a, b, c, hi in bounds:
            assert 0 < r and v <= h and min(a, b, c) >= 0
            for j in range(b0 + v + 1):
                m = max(0, a - b * max(0, j - 1) - c * max(-(-j // 2), j - v))
                assert rank(m, h) <= r * r + rank(m - j, h - v)

            def weight(D):
                return a * t - (b + c) * D + (b + c * v) * (d - 1)

            assert weight(hi) - hi >= h * (d - 1)
            assert v * ((weight(lo) - 1) // d) + b0 * h < L - b0 * (b0 + 1)
            check_range(lo, hi, lambda D: lower(weight(D), h, d, D, v) - 8 * d * N * r * r,
                        True, smt)
            lo = hi + 1
            count += 1
        assert lo == cut + 1

    nprofile = check_quadratics(q, d, t, L, b0, smt)
    M = N - (cap - 1) * L - b0
    assert M > max(start - 1 + (2 * start - 4) * d, Fraction(N - d, t - d))
    linear = sum(check_linear(d, t, b * d - 1, min(cut, (b + 1) * d - 2),
                              b, M, b0, price, smt) for b in range(start, b0 + 1))
    hmax = ((10000 + price) * N + 10000 * b0) // 20000
    nullity = M - hmax
    a = (M - 1) // (nullity - 1)
    assert nullity > 1 and a * (2 + 12 * b0) + 5 < nullity + 1
    assert 6 * d * M**2 < 2**157
    assert t * M * (M - 2) > N * (M - 2) + M * (M - 1) * d
    print(q, "denominator,", count, "nonlinear,", nprofile, "quadratic profiles and", linear, "linear intervals,",
          "first failure at least", N - t + 1)
    return N - t + 1


def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--smt", action="count", help="also exclude real counterexamples with Z3")
    args = parser.parse_args()
    if args.smt and args.smt > 1:
        parser.error("--smt may be given at most once")
    args.smt = bool(args.smt)
    if not __debug__:
        raise SystemExit("Use Python without -O")
    for m in range(1, 18):
        for h in range(1, 13):
            direct = sum(min(m - i, min(i, u) - max(0, u - h) + 1)
                         for i in range(m) for u in range(i + h + 1))
            assert direct == rank(m, h)
    for d in range(1, 16):
        for h in range(10):
            for w in range(h * d, h * d + d + 1):
                assert 0 <= 8 * d * raw(w, h, d) - parabola(w, h, d) <= (h + 1) * d * d
    assert set(all_profiles(8)) == set(cert.PRICES) and len(cert.PRICES) == 67
    assert [check(q, args.smt) for q in (2, 4, 8, 16)] == [
        323196290, 554802401, 712212952, 821949367]
    print("All alternate arithmetic checks passed.", "Z3 enabled." if args.smt else "")


if __name__ == "__main__":
    main()
