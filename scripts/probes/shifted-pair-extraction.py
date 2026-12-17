#!/usr/bin/env python3
"""Recover a hole, a primitive direction and the punctured quartet on a finite example.

See docs/research/proximity-gap/shifted-pair-extraction.md. The example checks the
reconstruction algebra. Production over-budget extraction uses the separate
four-head theorem at length 2^30. Run from this directory or the project root.
"""

from math import comb, prod

from probe_shifted_pair_rank import BLS, P1, P2, check, extra_rank, interpolate_profile


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def add(p, a, b, scale=1):
    result = a[:] + [0] * max(0, len(b) - len(a))
    for i, c in enumerate(b):
        result[i] = (result[i] + c * scale) % p
    return trim(result)


def mul(p, a, b):
    out = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] = (out[i+j] + x * y) % p
    return trim(out)


def divrem(p, a, b):
    inv = pow(b[-1], -1, p)
    out = [0] * max(0, len(a) + 1 - len(b))
    while len(a) >= len(b):
        j = len(a) - len(b)
        out[j] = a[-1] * inv % p
        a = add(p, a, [0] * j + b, -out[j])
    return out, a


def value(p, f, x):
    a = 0
    for c in reversed(f):
        a = (x * a + c) % p
    return a


def interpolate(p, xs, ys):
    f, w = [], [1]
    for x, y in zip(xs, ys):
        error = (y - value(p, f, x)) * pow(value(p, w, x), -1, p) % p
        f = add(p, f, w, error)
        w = mul(p, w, [-x, 1])
    return f


def kernel(p, rows):
    """A basis over the specified prime, using the actual rows at that prime."""
    pivots = {}
    for row in rows:
        for i in range(len(row)):
            a = row[i]
            if not a:
                continue
            if i not in pivots:
                inv = pow(a, -1, p)
                pivots[i] = [x * inv % p for x in row]
                break
            row = [(x - a * y) % p for x, y in zip(row, pivots[i])]
    basis = []
    for j in range(len(rows[0])):
        if j in pivots:
            continue
        b = [0] * len(rows[0])
        b[j] = 1
        for i in sorted(pivots, reverse=True):
            b[i] = -sum(x * y for x, y in zip(pivots[i], b)) % p
        check(all(sum(x * y for x, y in zip(row, b)) % p == 0 for row in rows), "kernel")
        basis.append(b)
    return basis


def quadratic(p, xs, stack):
    """Stack the six-column quotient matrices for each pair of rows."""
    k = len(xs) // 2
    rows = []
    for u, v in stack:
        columns = []
        for word in (u, v):
            for d in range(3):
                shifted = [w * pow(x, d, p) % p for x, w in zip(xs, word)]
                f = interpolate(p, xs[:k+2], shifted[:k+2])
                columns.append([(y - value(p, f, x)) % p
                                for x, y in zip(xs[k+2:], shifted[k+2:])])
        rows.extend(zip(*columns))
    basis = kernel(p, rows)
    check(len(basis) == 1, "expected one relation")
    a, b = basis[0][:3], basis[0][3:]
    roots = [x for x in xs if value(p, a, x) == value(p, b, x) == 0]
    check(len(roots) == 1, "expected one hole")
    hole, = roots
    left, right = [], []
    for f, target in ((b, left), (a, right)):
        quotient, rem = divrem(p, trim(f), [-hole, 1])
        check(not rem and 0 < len(quotient) <= 2, "affine factors")
        target.extend(quotient + [0] * (2 - len(quotient)))
    # The direction is (S,T) = (-b,a)/(X-hole), written M (X,1).
    matrix = tuple(x % p for x in (-left[1], -left[0], right[1], right[0]))
    return hole, matrix


def inverse_pair(p, matrix, u, v):
    a, b, c, d = matrix
    inv = pow(a*d - b*c, -1, p)
    return [(d*x-b*y)*inv % p for x, y in zip(u, v)], [
        (a*y-c*x)*inv % p for x, y in zip(u, v)]


def normalize(p, grid, hole, matrix, u, v):
    """Remove the residual codewords and give coordinates in direction (X,1)."""
    k = len(grid) // 2
    a, b = inverse_pair(p, matrix, u, v)
    xs = [x for x in grid if x != hole]
    f = interpolate(p, xs, [(r-x*t) % p for x, r, t in zip(grid, a, b) if x != hole])
    check(len(f) <= k+1, "residual degree")
    high = f[k] if len(f) == k+1 else 0
    a = [(r-value(p, f[:k], x)) % p for x, r in zip(grid, a)]
    b = [(t+high*pow(x, k-1, p)) % p for x, t in zip(grid, b)]
    check(all(((r-x*t) % p != 0) == (x == hole) for x, r, t in zip(grid, a, b)),
          "off-line defect")
    return a, b


def multiplicity_three(p, xs, ys):
    """Hasse derivatives at the actual punctured sites, followed by content removal."""
    h = (len(xs)+1) // 4
    sizes = [3*(3*h-2) - j*(2*h-2) for j in range(5)]
    rows = []
    for x, y in zip(xs, ys):
        for r in range(3):
            for t in range(3-r):
                rows.append([comb(i, r)*comb(j, t)*pow(x, i-r, p)*pow(y, j-t, p) % p
                             if i >= r and j >= t else 0
                             for j, m in enumerate(sizes) for i in range(m)])
    basis = kernel(p, rows)
    check(len(basis) >= h-4, "interpolation surplus")
    c = basis[0]
    coeffs = []
    for size in sizes:
        coeffs.append(trim(c[:size]))
        c = c[size:]
    check(coeffs[4], "degree four required")
    monic = []
    for f in coeffs:
        quotient, rem = divrem(p, f, coeffs[4])
        check(not rem, "leading coefficient must divide every slot")
        monic.append(quotient)
    return monic


def substitute(p, coeffs, f):
    out = []
    for g in reversed(coeffs):
        out = add(p, mul(p, out, f), g)
    return out


def quartet(p, xs, ys):
    """Extract each simple branch by interpolation in the local parameter X-x."""
    h = (len(xs)+1)//4
    coeffs = multiplicity_three(p, xs, ys)
    heads = []
    for degree in (4, 3, 2, 1):
        for x, y in zip(xs, ys):
            special = [value(p, g, x) for g in coeffs]
            root = (-special[-2] - (degree-1)*y) % p
            if root == y:
                continue
            expected = [-root % p, 1]
            for _ in range(degree-1):
                expected = mul(p, expected, [-y, 1])
            if special == expected:
                break
        else:
            raise ArithmeticError("missing a private site")
        inv = pow(root-y, -(degree-1), p)
        f, power = trim([root]), [1]
        for j in range(1, 2*h-1):
            power = mul(p, power, [-x, 1])
            err, rem = divrem(p, substitute(p, coeffs, f), power)
            check(not rem, "lost a Taylor coefficient")
            f = add(p, f, power, -inv*value(p, err, x))
        check(not substitute(p, coeffs, f), "failed exact substitution")
        check(sum(value(p, f, x) != y for x, y in zip(xs, ys)) == h+1, "wrong error weight")
        heads.append(f)
        out = [coeffs[-1]]
        for g in reversed(coeffs[1:-1]):
            out.append(add(p, g, mul(p, f, out[-1])))
        coeffs = out[::-1]
    check(len(set(map(tuple, heads))) == 4, "repeated factor")
    return heads


def recover(p, grid, u, v):
    hole, matrix = quadratic(p, grid, [(u, v)])
    r, t = normalize(p, grid, hole, matrix, u, v)
    xs, ys = zip(*[(x, y) for x, y in zip(grid, t) if x != hole])
    heads = quartet(p, xs, ys)
    a, b, c, d = matrix
    labels = set()
    for f in heads:
        for x, y0, y1 in zip(grid, r, t):
            val = value(p, f, x)
            e0, e1 = y0-x*val, y1-val
            slope = (c*e0 + d*e1) % p
            if slope:
                labels.add(-(a*e0+b*e1)*pow(slope, -1, p) % p)
    return labels


def witnesses():
    # Each monic locator has the same terms of degree two and up. The centre
    # is the negative vanisher of the complement of the first locator.
    p = 29
    supports = ((0, 8, 14, 21, 23, 24), (0, 12, 13, 15, 22, 28),
                (1, 2, 8, 15, 17, 18), (1, 6, 7, 9, 16, 22))
    xs = sorted(set().union(*supports))
    check(len(xs) == 19, "punctured length")
    centre = [-prod(x-y for y in xs if y not in supports[0]) % p for x in xs]
    hole = 3
    grid = xs + [hole]
    u = [x*y % p for x, y in zip(xs, centre)] + [0]
    v = centre + [4]
    # One additional label lacks a head in this small characteristic.
    f = [5, 18, 27, 15, 10, 20, 17, 20, 28, 14]
    hits = [i for i, x in enumerate(grid) if (u[i]+3*v[i]-value(p, f, x)) % p == 0]
    bad_v = interpolate(p, [grid[i] for i in hits], [v[i] for i in hits])
    check(len(hits) == 14 and len(bad_v) == 14, "uncovered label 3")
    print("F_29  hole=3  (u,v) at hole=(0,4)  uncovered witness has 14 hits")
    for matrix, expected in [((1, 0, 0, 1), (21, 22, [3])), ((1, 3, 2, 1), (20, 21, [0]))]:
        a, b, c, d = matrix
        first = [(a*r+b*t+x**9) % p for x, r, t in zip(grid, u, v)]
        second = [(c*r+d*t+x**8+1) % p for x, r, t in zip(grid, u, v)]
        actual = recover(p, grid, first, second)
        independent = interpolate_profile(p, grid, 10, first, second)
        truth = {z for z, errors in independent.items() if min(errors) <= 6}
        result = len(actual), len(truth), sorted(truth-actual)
        check(actual <= truth and result == expected, (actual, truth))
        ranks = [10+s+extra_rank(p, grid, 10, s, first, second) for s in range(1, 5)]
        check(ranks == [15, 17, 19, 20], ranks)
        print(f"matrix={matrix}  heads={len(actual)}  bad={len(truth)}"
              f"  extras={sorted(truth-actual)}  ranks={ranks}")


def sweep(p):
    # The support conditions alone imply this rank profile. A quartet is
    # not presumed on these small smooth grids in large characteristic.
    n, k, h = 32, 16, 8
    g = next(pow(a, (p-1)//n, p) for a in range(2, p)
             if pow(a, (p-1)//2, p) == p-1)
    grid = [pow(g, i, p) for i in range(n)]
    hole = grid[-1]
    matrix = (2, 3, 5, 7)
    u = [(2*x+3) % p if i <= h else 0 for i, x in enumerate(grid)]
    v = [(5*x+7) % p if i <= h else 0 for i, x in enumerate(grid)]
    # The second row has the off-line error. The first has ordinary support.
    w = [0]*(n-1) + [2]
    t = [0]*(n-1) + [5]
    hole2, got = quadratic(p, grid, [(u, v), (w, t)])
    check(hole2 == hole and all((a*got[0] - 2*b) % p == 0 for a, b in zip(matrix, got)),
          "joint direction")
    u[-1], v[-1] = w[-1], t[-1]
    ranks = [k+s+extra_rank(p, grid, k, s, u, v) for s in range(1, h)]
    check(ranks == [k+2*s+3 for s in range(1, h-1)] + [n], (p, ranks))
    normalize(p, grid, hole, got, u, v)
    return ranks


if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__).parse_args()
    primes = (97, 193, 257, 1153, 65537, 2013265921, P1, P2, BLS)
    for prime in primes:
        ranks = sweep(prime)
    print(f"mu_32  {len(primes)} primes  widths 1 and 2  scalar ranks={ranks}")
    witnesses()
