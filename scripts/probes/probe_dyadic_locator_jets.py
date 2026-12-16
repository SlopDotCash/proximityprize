#!/usr/bin/env python3
"""Exact arithmetic and finite controls for dyadic-locator-jets.tex.

Only Python's standard library is required. Run without -O. The tests use
rational truncated series and actual Reed--Solomon evaluations. They do not
rely on the asymptotic bound being numerically useful on a small grid.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0

import argparse
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt, prod
from random import Random


def finite_test(length_log, r, mca=False, characteristic_log=None):
    """A sufficient norm bound, with p strictly above 2^characteristic_log."""
    if length_log < 4 or r < 2:
        raise ValueError("Use length_log >= 4 and R >= 2")
    n = 1 << length_log
    if characteristic_log is None:
        characteristic_log = n // 4
    m = (64 if mca else 2) * r**2
    c = 2 if mca else 1
    d = comb(m + 3, 2) if mca else m + 2
    k0 = (1 << 19) * (m**2 if mca else isqrt(m**3 - 1) + 1)
    # d! <= d^d, and d <= 2^ceil(log2 d).
    log_height = d * (c * m + (d - 1).bit_length())
    limit = min(n, 2 * characteristic_log // log_height)
    if limit < 2 or 128 * m > n:
        return None
    order = 1 << (limit.bit_length() - 1)
    length = (order // 2 - 1) // (c * m * d) + 1
    if length * r < 16 * m**2 or length <= 32 * k0:
        return None
    assert n % order == 0 and c * m * d * (length - 1) < order // 2
    assert log_height * (order // 2) <= characteristic_log
    saving = (length**r // (32 * k0)**r).bit_length() - 1
    assert (32 * k0)**r << saving <= length**r < (32 * k0)**r << (saving + 1)
    return m, order.bit_length() - 1, length, k0, saving


def arithmetic():
    rows = [
        (64, 3, False, 42),
        (80, 9, False, 119),
        (96, 22, False, 336),
        (112, 63, False, 923),
        (128, 152, False, 2548),
        (160, 1217, False, 19175),
        (224, 2047, False, 146370),
        (256, 2047, False, 211874),
        (128, 3, True, 84),
        (160, 14, True, 348),
        (192, 57, True, 1406),
        (224, 228, True, 5625),
        (256, 1023, True, 22520),
    ]
    for length_log, r, mca, expected in rows:
        result = finite_test(length_log, r, mca)
        assert result and result[-1] == expected
        assert (result[0] < result[2] < 1 << result[1]) and result[1] <= length_log
        print(f"{'MCA' if mca else 'list':4} n=2^{length_log:3} R={r:3} "
              f"N=2^{result[1]:3} L0={result[2]} saving>={expected} bits")
    for mca in (False, True):
        assert finite_test(30, 2, mca, 254) is None
    for r in range(2, 501):
        m = 64 * r**2
        minimum = m - r + 1
        s = 3 * (r - 1)**2
        assert 2 * (24 * r**2 + s) <= minimum + 2
        assert 24 * r**2 + 2 * r <= minimum + 2
        assert 48 * r**2 + 1 <= m and 4 * (s + r) <= 12 * r**2
        assert 7 * r**2 >= 2 * r**2 + 1 + comb(3 * (r - 1), 2)
        assert 2 * r**2 >= 1 + comb(2 * (r - 1), 2)
        assert 2 * (r - 1)**2 <= 2 * r**2 - r + 3
        assert 2 * s + r <= minimum
    assert 96**2 * 4 < 2**16


def determinant(rows):
    """Rational Gaussian elimination, used for the Wronskian controls."""
    a = [list(map(Q, row)) for row in rows]
    det = Q(1)
    for j in range(len(a)):
        i = next((i for i in range(j, len(a)) if a[i][j]), None)
        if i is None:
            return Q(0)
        if i != j:
            a[j], a[i] = a[i], a[j]
            det = -det
        pivot = a[j][j]
        det *= pivot
        for i in range(j + 1, len(a)):
            if not a[i][j]:
                continue
            factor = a[i][j] / pivot
            for k in range(j, len(a)):
                a[i][k] -= factor * a[j][k]
    return det


def wronskian_controls():
    # Each block has basis exp(h*T). After modulation, its exponents are h+l*a.
    # The initial Wronskian is the Vandermonde on the modulated exponents.
    rng = Random(391027)
    tests = 0
    for j in (2, 3):
        for sizes in product(range(1, 4), repeat=j):
            labels = [sorted(rng.sample(range(0, 23), d)) for d in sizes]
            cap = sum(a * b for a, b in combinations(sizes, 2))
            roots = {Q(y - x, i - k) for i, k in combinations(range(j), 2)
                     for x in labels[i] for y in labels[k]}
            assert len(roots) <= cap
            for a in sorted(roots | {Q(-101), Q(0), Q(101)}):
                exps = [h + l * a for l, block in enumerate(labels) for h in block]
                mat = [[x**i for x in exps] for i in range(len(exps))]
                value = determinant(mat)
                assert value == prod(y - x for x, y in combinations(exps, 2))
                assert (not value) == (a in roots)
                tests += 1
            confluent = [[comb(i, u) * l**(i - u) if i >= u else 0
                          for l, d in enumerate(sizes) for u in range(d)]
                         for i in range(sum(sizes))]
            assert determinant(confluent) == prod((k - i)**(sizes[i] * sizes[k])
                                                   for i, k in combinations(range(j), 2))
    print(f"{tests} Wronskian evaluations and 36 confluent determinants passed")


def poly_mul(a, b, p=None):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return [x % p for x in out] if p else out


def locator(sites, p=None):
    poly = [1]
    for x in sites:
        poly = poly_mul(poly, [-x, 1], p)
    return poly


def evaluate(poly, x, p):
    value = 0
    for c in reversed(poly):
        value = (value * x + c) % p
    return value


def moments(grid, row, k, p):
    weights = [y * pow(prod(x - a for a in grid if a != x), -1, p) % p
               for x, y in zip(grid, row)]
    return [sum(w * pow(x, j, p) for w, x in zip(weights, grid)) % p
            for j in range(len(grid) - k)]


def pairing(syndrome, poly, p):
    assert len(poly) <= len(syndrome)
    return sum(a * b for a, b in zip(syndrome, poly)) % p


def fits(grid, row, k, p):
    """Directly evaluate Lagrange interpolation from the first k hits."""
    x0 = grid[:k]
    w = [y * pow(prod(x - a for a in x0 if a != x), -1, p) % p
         for x, y in zip(x0, row[:k])]
    for x, y in zip(grid[k:], row[k:]):
        value = sum(c * prod(x - b for b in x0 if b != a) for a, c in zip(x0, w))
        if (value - y) % p:
            return False
    return True


def local_controls():
    # Check the quadratic gradient identities on genuine marked error sets.
    # Compare disagreement after folding to a separate interpolation test.
    rng = Random(529697)
    count, nonzero, selected = 0, 0, 0
    for n, p, generator in [(8, 17, 3), (16, 97, 5), (32, 193, 5)]:
        root = pow(generator, (p - 1) // n, p)
        grid = [7 * pow(root, i, p) % p for i in range(n)]
        assert len(set(grid)) == n
        for d in (2, 4, 8, 16):
            k = n // d
            if not k:
                continue
            for extra in (2, 3):
                e = n - k - extra
                for trial in range(20):
                    hits = sorted(rng.sample(grid, k + extra))
                    errors = sorted(set(grid) - set(hits))
                    message = [rng.randrange(p) for _ in range(k)]
                    folded = [evaluate(message, x, p) for x in grid]
                    for i, x in enumerate(grid):
                        if x in errors and (trial % 3 or x != errors[0]):
                            folded[i] = (folded[i] + rng.randrange(1, p)) % p
                    folded_syn = moments(grid, folded, k, p)
                    loc = locator(errors, p)
                    assert all(pairing(folded_syn, [0] * j + loc, p) == 0 for j in range(extra))
                    assert fits(hits, [folded[grid.index(x)] for x in hits], k, p)
                    for i, x in enumerate(errors):
                        deleted = locator(errors[:i] + errors[i + 1:], p)
                        b = pairing(folded_syn, deleted, p)
                        assert bool(b) == (folded[grid.index(x)] != evaluate(message, x, p))
                        count += 1
                        nonzero += bool(b)
                    if extra != 3:
                        continue
                    v = [rng.randrange(p) for _ in grid]
                    label = rng.randrange(p)
                    u = [(a - label * b) % p for a, b in zip(folded, v)]
                    su, sv = moments(grid, u, k, p), moments(grid, v, k, p)
                    selected_rows = [[row[grid.index(x)] for x in hits] for row in (u, v)]
                    direct = not fits(hits, selected_rows[1], k, p)
                    direction = any(pairing(sv, [0] * j + loc, p) for j in range(3))
                    assert direct == direction
                    if not direct:
                        continue
                    selected += 1

                    def wedge(f, g):
                        return (pairing(su, f, p) * pairing(sv, g, p) -
                                pairing(su, g, p) * pairing(sv, f, p)) % p

                    def form(f, g):
                        return (wedge(f, [0] + g) - wedge([0] + f, g)) % p

                    assert form(loc, loc) == form(loc, [0] + loc) == form([0] + loc, [0] + loc) == 0
                    for i, x in enumerate(errors):
                        dl = locator(errors[:i] + errors[i + 1:], p)
                        a = form(dl, loc)
                        b = form(dl, [0] + loc) + form([0] + dl, loc)
                        c = form([0] + dl, [0] + loc)
                        assert form(loc, dl) == a
                        assert (a * x**2 - b * x + c) % p == 0
                    assert e == len(errors)
    assert 0 < nonzero < count
    print(f"{count} deletion checks ({nonzero} true errors), {selected} MCA witnesses passed")


def product_witnesses():
    # The adjacent failure witnesses work independently of the upper bound.
    for n, p, generator in [(8, 17, 3), (16, 97, 5), (16, 257, 3)]:
        zeta = pow(generator, (p - 1) // n, p)
        grid = tuple(pow(zeta, i, p) for i in range(n))
        assert len(set(grid)) == n
        for d in (2, 4, 8, 16):
            k = n // d
            if k == 0:
                continue
            for extra in (1, 2):
                h = k + extra
                classes = Counter(prod(t) % p for t in combinations(grid, h))
                assert len(classes) <= n
                group, size = classes.most_common(1)[0]
                target = (comb(n, h) + n - 1) // n
                assert size >= target
                constant = group * (-1)**h % p
                center = [(pow(x, h - 1, p) + constant * pow(x, -1, p)) % p for x in grid]
                messages = {}
                for sites in combinations(grid, h):
                    if prod(sites) % p != group:
                        continue
                    loc = locator(sites, p)
                    assert loc[0] == constant and loc[-1] == 1
                    msg = tuple(-c % p for c in loc[1:-1])
                    assert len(msg) == k + extra - 1
                    actual = tuple(x for x, y in zip(grid, center) if evaluate(msg, x, p) == y)
                    assert actual == sites and msg not in messages
                    messages[msg] = sites
                    if len(messages) == target:
                        break
                if extra == 1:
                    continue
                outside = sorted(set(range(p)) - set(grid))
                def score(z):
                    return len({evaluate(f, z, p) for f in messages})
                z = max(outside, key=score)
                assert score(z) * (p - n + k * (target - 1)) >= target * (p - n)
                v = {x: pow(x - z, -1, p) for x in grid}
                u = {x: y * v[x] % p for x, y in zip(grid, center)}
                for f, sites in messages.items():
                    label = -evaluate(f, z, p)
                    assert fits(sites, [(u[x] + label * v[x]) % p for x in sites], k, p)
                    assert not fits(sites, [v[x] for x in sites], k, p)
    print("Product classes and exterior labels passed on 11 codes")


def falling(a, b):
    return prod(range(a - b + 1, a + 1)) if a >= b else 0


def shift_controls():
    # Independently replay the two counts used when summing over a fixed core.
    total = 0
    for n in (8, 16):
        for e, m, r, length in [(3, 2, 1, 4), (4, 3, 2, 5), (5, 4, 2, 7)]:
            if e >= n:
                continue
            for shift in range(n):
                block = {(i + shift) % n for i in range(length)}
                lhs = sum(falling(len(block.difference(core)), m - r)
                          for core in combinations(range(n), e - m))
                assert lhs == falling(length, m - r) * comb(n - m + r, e - m)
                total += 1
    assert total == 72
    print("72 shifted core identities passed")


def spectral_controls():
    # Check the leading-order argument with a lagged diagonal Smith form.
    # A shift acts as [[1,T],[0,1]] on two blocks. Enumerate short jets.
    count = 0
    for h in range(1, 6):
        for a, b, c, d in product(range(-2, 3), repeat=4):
            x = [a, b] + [0] * (h + 1)
            y = [c, d] + [0] * (h + 1)
            u = [x[i] + (y[i - 1] if i else 0) for i in range(h + 3)]
            v = [0] * h + y[:3]
            out = [(u[i] + (v[i - 1] if i else 0), v[i]) for i in range(h + 3)]
            first = next((i for i, pair in enumerate(out) if pair != (0, 0)), h + 3)
            if first:
                assert a == 0
            if first < h:
                assert out[first][1] == 0
            elif first == h:
                assert out[first][1] == c
            else:
                assert c == 0
            count += 1
    print(f"{count} valuation and flag checks passed")


def jet_controls():
    # Compare the exponent derivatives with direct differentiation of locators.
    # Differentiate in a square-zero variable, with truncated rational T-series.
    size = 8
    def add(x, y):
        return [a + b for a, b in zip(x, y)]
    def scale(c, x):
        return [c * a for a in x]
    def mul(x, y):
        return poly_mul(x, y)[:size]
    def shift(x):
        return [Q(0)] + x[:-1]
    def exp(a):
        return [Q(a**j, factorial(j)) for j in range(size)]
    def site(a):
        return [Q(a**(j + 1), factorial(j + 1)) for j in range(size)]
    zero = [Q(0)] * size
    one = exp(0)
    checks = 0
    for args in permutations([0, 1, 3, 4, 7], 3):
        roots = [site(a) for a in args]
        for i, a in enumerate(args):
            coeffs = [(one, zero)]
            for j, z in enumerate(roots):
                new = [(zero, zero) for _ in range(len(coeffs) + 1)]
                for k, (c, g) in enumerate(coeffs):
                    dx = exp(a) if i == j else zero
                    value = scale(-1, mul(z, c))
                    delta = scale(-1, add(mul(z, g), mul(dx, c)))
                    new[k] = add(new[k][0], value), add(new[k][1], delta)
                    new[k + 1] = add(new[k + 1][0], c), add(new[k + 1][1], g)
                coeffs = new
            b, c = (z for j, z in enumerate(roots) if i != j)
            deletion = [mul(b, c), scale(-1, add(b, c)), one, zero]
            assert [g for _, g in coeffs] == [scale(-1, mul(exp(a), h)) for h in deletion]
            # Use all three quadratic gradient entries with nonzero arbitrary rows.
            aa = mul(exp(a), b)
            bb = add(mul(roots[i], aa), c)
            cc = mul(roots[i], c)
            left = add(add(aa, shift(bb)), shift(shift(cc)))
            mid = mul(exp(a), add(scale(-2, aa), scale(-1, shift(bb))))
            assert add(add(left, mid), mul(exp(2 * a), aa)) == zero
            checks += 1
    print(f"{checks} rational gradient checks through T^{size - 1} passed")


def multiple_test(length_log, c, r):
    """Replay the sufficient inequalities for the many-point theorem."""
    n = 1 << length_log
    assert c in (1, 2) and r >= 2
    m = 32 * r
    b0 = m ** (c + 1)
    s = (1 << 21) * b0
    length = (1 << 16) * s * r
    assert length == (1 << 32) * m ** (c + 2)
    assert n >= 64 * b0**2 * length
    d = m + 2 if c == 1 else comb(m + 3, 2)
    order = 1 << (4 * b0 * (length - 1)).bit_length()
    assert order // 2 > c * m * d * (length - 1)
    assert order <= n and n % order == 0
    assert d * (d - 1).bit_length() <= b0 and c * m * d <= 2 * b0
    assert (order // 2) * 3 * b0 <= n // 4
    bound = 2 * b0 * length
    j = 4 * r
    assert (r + 1) * j - comb(2 * r, 2) > 2 * r**2
    assert 16 * bound <= r * s**2
    assert 96 * s * (j + 1) <= length // 128
    assert bound + 2 <= length**2
    assert 12 * r**2 * 64 <= m**2
    assert m ** (c + 2) <= length
    assert (4 * r * (c + 1) - m) * 3 * (c + 2) + 6 * m <= -8 * r * (c + 2)
    assert length >= 2**32 and 32 * r * 3 - 8 * r * 32 <= -3
    assert 16 * (m * length + m**2 * n) <= n * length
    assert 16 * m * 17 <= n
    assert 16 * (r + 1) <= n
    return r


def rank_mod(matrix, p):
    """Rank via a pivot dictionary. The input can have more columns than rows."""
    pivots = {}
    for row in matrix:
        v = list(row)
        for j, x in enumerate(v):
            if x % p:
                if j in pivots:
                    v[:] = [(u - x * b) % p for u, b in zip(v, pivots[j], strict=True)]
                else:
                    inv = pow(x, -1, p)
                    pivots[j] = [u * inv % p for u in v]
                    break
    return len(pivots)


def many_point_controls():
    for power in (128, 160, 224, 256, 320):
        for c in (1, 2):
            r = 1 << ((power - 38) // (3 * c + 4) - 5)
            multiple_test(power, c, r)
            print(f"many points, c={c}, n=2^{power}, saving >= {r} bits")
    for c, r in product((1, 2), range(2, 65)):
        multiple_test(38 + (32 * r - 1).bit_length() * (3 * c + 4), c, r)

    # The small field contains roots of each order used here (up to order 8).
    # For this control only, use Hasse coefficients to compute ranks directly.
    p, root = 2521, 17
    assert pow(root, p - 1, p) == 1
    assert all(pow(root, (p - 1) // h, p) != 1 for h in (2, 3, 5, 7))
    rng = Random(74129)
    checks = 0
    bad_count = 0
    for r in (2, 3):
        j, t = 4 * r, 2 * r
        for order in range(1, 9):
            z = pow(root, (p - 1) // order, p)
            for _ in range(8):
                labels = rng.sample(range(1, 40), t)
                # Independent monomials and a system with a forced order-j zero.
                for force in (False, True):
                    basis = [[0] * a + [1] for a in labels]
                    if force:
                        power = locator([z] * j, p)
                        basis = [poly_mul(f, power, p) for f in basis]
                    d = max(map(len, basis)) - 1
                    assert rank_mod([f + [0] * (d + 1 - len(f)) for f in basis], p) == t
                    # Rows are coefficients after translating by z.
                    translated = [[sum(u * comb(i, k) * pow(z, i - k, p)
                                       for i, u in enumerate(f) if i >= k) % p
                                   for f in basis] for k in range(d + 1)]
                    # Compute all Wronskian pivot orders at this point.
                    ranks = [0]
                    for k in range(1, d + 2):
                        ranks.append(rank_mod(translated[:k], p))
                        if ranks[-1] == t:
                            break
                    order_wr = sum(i for i in range(len(ranks) - 1)
                                   if ranks[i] < ranks[i + 1]) - comb(t, 2)
                    if rank_mod(translated[:j], p) < r:
                        assert order_wr >= (r + 1) * j - comb(t, 2)
                        bad_count += 1
                    assert order_wr == (t * j if force else 0)
                    # Rows after the exponential substitution Y=z exp(T).
                    mat = [[sum(u * pow(z, i, p) * pow(i, k, p)
                                for i, u in enumerate(f)) * pow(factorial(k), -1, p) % p
                            for f in basis] for k in range(j)]
                    assert rank_mod(mat, p) == rank_mod(translated[:j], p)
                    checks += 1
    assert 0 < bad_count < checks
    print(f"{checks} expansion-point tests, including {bad_count} rank drops, passed")


def _plain_int(value):
    """argparse type: plain decimal spelling only (optional '-', ASCII digits)."""
    text = value[1:] if value.startswith("-") else value
    if not text or not text.isascii() or not text.isdigit():
        raise argparse.ArgumentTypeError(
            f"expected plain decimal integer, got {value!r}")
    return int(value)


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required. Run Python without -O.")
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--length-log", type=_plain_int)
    parser.add_argument("--r", type=_plain_int)
    parser.add_argument("--mca", action="store_true")
    parser.add_argument("--characteristic-log", type=_plain_int,
                        help="Supply a guaranteed strict lower bound p > 2^this_number")
    args = parser.parse_args()
    if args.length_log is None:
        if args.r is not None or args.mca or args.characteristic_log is not None:
            parser.error("--r, --mca and --characteristic-log only apply "
                         "with --length-log")
    else:
        if args.length_log < 4:
            parser.error("--length-log must be at least 4")
        if args.r is not None and args.r < 2:
            parser.error("--r must be at least 2")
        result = finite_test(args.length_log, 2 if args.r is None else args.r,
                             args.mca, args.characteristic_log)
        if result:
            print(dict(zip(("m", "log2_N", "L0", "K", "saving_bits"), result)))
        else:
            print("No nontrivial bound with these parameters.")
        return
    arithmetic()
    many_point_controls()
    wronskian_controls()
    jet_controls()
    spectral_controls()
    shift_controls()
    local_controls()
    product_witnesses()


if __name__ == "__main__":
    main()
