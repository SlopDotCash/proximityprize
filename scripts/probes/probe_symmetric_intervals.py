#!/usr/bin/env python3
"""Alternate local ranks and exact real interval checks for the four list floors."""
# SPDX-License-Identifier: MIT OR Apache-2.0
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


def check(q, smt):
    a0, order, cap, divisor, start, price = cert.CONFIG[q]
    d, t = N // q - 1, -(-N * a0 // 100000)
    cut = t * order - 1
    b0, L = cut // (d - 1), N // divisor
    assert raw(cut + 1, cap, d) > N * rank(order, cap)
    assert 5 * L + b0 <= N
    assert cap == 5 and set(cert.BOARDS[q]) == set(range(2, 6))
    count = 0
    for v, bounds in cert.BOARDS[q].items():
        lo = v * (d - 1)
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

    M = N - 4 * L - b0
    assert M > max(start - 1 + (2 * start - 4) * d, Fraction(N - d, t - d))
    for b in range(start, b0 + 1):
        lo, hi = b * d - 1, min(cut, (b + 1) * d - 2)
        if q == 4 and b == 3:
            lo = 57 * d // 16
            bad = max(lo - d, 2 * lo - 4 * d)
            assert 4 * t * t * M > (M * d + 2 * t - d) * (3 * N + bad)
        r = 200000
        _, _, j, h = cert.linear(q, d, t, cut + 1, b0, b, M, Fraction(price, 10000))
        assert 1 <= h <= r and j > 0 and r * t - hi >= (h - 1) * (d - 1)
        assert M > (r * t - 1) // d + b * h
        origin = rank(r, h) - rank(r, h - 1)
        delta = rank(r, h - 1) - rank(r - 1, h - 1)
        assert delta > 0
        for i in range(b0 + 2):
            assert rank(r, h) - rank(r - i, h - 1) <= origin + i * delta

        def margin(D):
            contact = lower(r * t, h, d, D, 1) - 8 * d * N * origin
            bound = (2 * b - 1) * D + b - b**2 * d + (j * (j + 1) + 1) * N
            return 20000 * j * contact - 8 * d * delta * (10000 * bound - price * N)

        check_range(lo, hi, margin, False, smt)
    hmax = ((10000 + price) * N + 10000 * b0) // 20000
    nullity = M - hmax
    a = (M - 1) // (nullity - 1)
    assert nullity > 1 and a * (2 + 12 * b0) + 5 < nullity + 1
    assert 6 * d * M**2 < 2**157
    assert t * M * (M - 2) > N * (M - 2) + M * (M - 1) * d
    print(q, "denominator,", count, "nonlinear and", b0 + 1 - start, "linear intervals,",
          "first failure at least", N - t + 1)
    return N - t + 1


def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--smt", action="store_true", help="also exclude real counterexamples with Z3")
    args = parser.parse_args()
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
    assert [check(q, args.smt) for q in (2, 4, 8, 16)] == [
        321553465, 551108729, 710913725, 821047424]
    print("All alternate arithmetic checks passed.", "Z3 enabled." if args.smt else "")


if __name__ == "__main__":
    main()
