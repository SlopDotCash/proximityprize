#!/usr/bin/env python3
"""Independent small-field checks of the marked half-rate Cartier equations."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()


from itertools import product
from math import comb

from probe_half_quartet_exceptional_ratios import EXAMPLES, require


def check(p, n, shape, marks, private=None):
    # All coefficients are in increasing degree. The zero polynomial is [].
    def trim(a):
        while a and not a[-1]:
            a.pop()
        return a

    def plus(a, b):
        return trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p
                     for i in range(max(len(a), len(b)))])

    def scale(a, k):
        return trim([k*x % p for x in a])

    def sub(a, b):
        return plus(a, scale(b, -1))

    def mul(*args):
        ans = [1]
        for a in args:
            row = [0]*(len(ans)+len(a)-1)
            for i, x in enumerate(ans):
                for j, y in enumerate(a):
                    row[i+j] = (row[i+j]+x*y) % p
            ans = trim(row)
        return ans

    def power(a, k):
        require(k >= 0, "negative exponent")
        return mul(*([a]*k))

    def quo(a, b):
        out = [0]*(len(a)-len(b)+1)
        while len(a) >= len(b):
            j = len(a)-len(b)
            out[j] = a[-1]*pow(b[-1], -1, p) % p
            a = sub(a, [0]*j+scale(b, out[j]))
        require(not a, "not exact")
        return trim(out)

    def val(a, x):
        return sum(c*pow(x, j, p) for j, c in enumerate(a)) % p

    def diff(a):
        return trim([j*a[j] % p for j in range(1, len(a))])

    def loc(labels):
        return mul(*([(-x) % p, 1] for x in labels))

    def vector(a, m):
        require(len(a) <= m, "degree")
        return a+[0]*(m-len(a))

    def dot(a, b):
        return sum(x*y for x, y in zip(a, b)) % p

    def kernel(rows, width):
        """Right nullspace over F_p, reduced by pivot columns."""
        pivots = {}
        for row in rows:
            row = list(row)
            for j, r in pivots.items():
                if row[j]:
                    row = [(u-row[j]*v) % p for u, v in zip(row, r)]
            if any(row):
                j = next(i for i, x in enumerate(row) if x)
                pivots[j] = [v*pow(row[j], -1, p) % p for v in row]
        result = []
        for j in range(width):
            if j not in pivots:
                v = [0]*width
                v[j] = 1
                for k in reversed(pivots):
                    v[k] = (-dot(v, pivots[k])) % p
                result.append(v)
        return result

    if shape == "complete":
        a, b, c, d, e, f, _, _ = marks
        m0, m1, m2, g0 = [b], [d], [f], [a]
    elif shape == "missing":
        a, b, c, d, e, _ = marks
        m0, m1, m2, g0 = [b], [d], [], [a]
    else:
        c, d, e, _, _ = marks
        m0, m1, m2, g0 = [], [d], [], []
    num, den = loc(m0+[c]), loc(m1+g0)
    kappa = val(den, e)*pow(val(num, e), -1, p) % p
    num = scale(num, kappa)
    jprod = mul(num, den)
    h, k = n//4, (p-1)//4
    require(4*h == n and 4*k == p-1, "orders")
    sites = {x for x in range(p) if pow(x, n, p) == 1}
    require(len(sites) == n and set(marks) <= sites, "domain")
    ordinary = sites-set(marks)
    # D0 = U/V in notation local to this script.
    upper = loc(list(ordinary)+m0+m1+m2+m0+m2)
    lower = loc(g0)
    # Matrix weight J^(p-1) D0^(3k) R^l, polynomial after cancellation.
    def weight(l):
        return mul(power(num, 4*k+l), power(quo(den, lower), 4*k-l),
                   power(lower, k-l), power(upper, 3*k))

    def weighted(offset, parity):
        result = []
        for i in range(k+1-parity):
            result = plus(result, scale(weight(i+offset), comb(2*k, 2*i+parity)))
        return result

    blocks = ((weighted(0, 0), weighted(1, 1)),
              (weighted(-2*k, 1), weighted(-2*k, 0)))
    size = 3*h-4+2*(len(num)-1)
    rows = []
    for part in blocks:
        for i in range(size):
            rows.append([(a[l] if 0 <= (l := p*(i+1)-1-j) < len(a) else 0)
                         for a in part for j in range(size)])
    require(max(len(b) for part in blocks for b in part) <= (p-1)*(size+1)+1,
            "matrix does not preserve the degree range")
    # Guaranteed polynomial divisors of eta0 and eta1, tested by remainders.
    extra_rows = []
    for block, div in enumerate((loc(m0+m0+[c]+m1+m2), loc(m0+m1+m2))):
        for x in set(marks):
            if val(div, x):
                continue
            for order in range(2 if not val(diff(div), x) else 1):
                row = [0]*(2*size)
                for j in range(order, size):
                    row[block*size+j] = comb(j, order)*pow(x, j-order, p) % p
                extra_rows.append(row)
    dims = {}
    lines = matching = 0
    exact = set()
    coefficient = comb(2*k, k) % p
    for lam in sorted({coefficient*pow(x, k, p) % p for x in range(1, p)}):
        mat = [r.copy() for r in rows]
        for i in range(2*size):
            mat[i][i] = (mat[i][i]-lam) % p
        basis = kernel(mat+extra_rows, 2*size)
        require(all(not any(dot(v, r) for r in mat+extra_rows) for v in basis), "nullspace")
        dims[lam] = len(basis)
        for j, first in enumerate(basis):
            for coeffs in product(range(p), repeat=len(basis)-1-j):
                lines += 1
                w = first.copy()
                for z, r in zip(coeffs, basis[j+1:]):
                    w = [(x+z*y) % p for x, y in zip(w, r)]
                labels = [set() for _ in range(4)]
                pending = []
                for x in ordinary:
                    u, v = val(w[:size], x), val(w[size:], x)
                    rn, rd = val(num, x), val(den, x)
                    tests = ((rd*u-rn*v) % p, (u-v) % p, v, u)
                    if tests.count(0) == 1 and rn != rd:
                        labels[tests.index(0)].add(x)
                    elif tests.count(0) == 2 and rn == rd and tests[0] == 0:
                        pending.append(x)
                    else:
                        break
                else:
                    require(len(pending) <= 1, "unmarked collision")
                    for choice in range(2 if pending else 1):
                        u0, u1, u2, u3 = parts = [r.copy() for r in labels]
                        if pending:
                            parts[choice].add(pending[0])
                        if any(len(u)+len(m) != h-1 for u, m in zip(parts, (m0, m1, m2, m2))):
                            continue
                        matching += 1
                        # Original pencil conditions on the recovered classes.
                        fz, fp = loc(list(u0)+m0), loc(list(u1)+m1)
                        gz, gp = loc(list(u0)+g0), loc(list(u1)+[c])
                        co = {val(fp, x)*pow(val(fz, x), -1, p) % p for x in list(u2)+m2}
                        co.update(kappa*val(gp, x)*pow(val(gz, x), -1, p) % p
                                  for x in list(u3)+m2)
                        if len(co) == 1:
                            exact.add(tuple(tuple(sorted(u)) for u in parts))
    require(len(dims) == 4, "four twists")
    stats = (lines, matching, len(exact))
    if private is None:
        return dims, stats
    # Build an actual pair of pencils independently of the matrix.
    u0, u1, u2, u3 = private
    a, b = loc(list(u0)+m0), loc(list(u1)+m1)
    x0 = min(u2)
    alpha = val(b, x0)*pow(val(a, x0), -1, p) % p
    a = scale(a, alpha)
    third = sub(mul(a, den), mul(b, num))
    lhs = mul(a, b, sub(a, b), third, lower)
    rhs = mul(upper, den)
    twist = lhs[-1]*pow(rhs[-1], -1, p) % p
    require(lhs == scale(rhs, twist), "quartic normalization")
    omega = sub(mul(diff(a), b), mul(a, diff(b)))
    log = sub(mul(diff(num), den), mul(num, diff(den)))
    q0 = mul(num, third, omega)
    q1 = mul(sub(a, b), sub(mul(jprod, omega), mul(log, a, b)))
    v = vector(q0, size)+vector(q1, size)
    lam = coefficient*pow(twist, -3*k, p) % p
    require(any(v) and all(dot(row, v) == lam*t % p for row, t in zip(rows, v)),
            "eigenvalue")
    require(all(not dot(row, v) for row in extra_rows), "marked divisors")
    for i, sites_i in enumerate(private):
        for x in sites_i:
            u, w = val(q0, x), val(q1, x)
            require(u or w, "common zero at private site")
            rn, rd = val(num, x), val(den, x)
            tests = ((rd*u-rn*w) % p, (u-w) % p, w, u)
            require(not tests[i], "lost private color")
            require(tests.count(0) == 1 or (rn == rd and i in (0, 1)), "collision")
    require(tuple(tuple(sorted(u)) for u in private) in exact, "witness not recovered")
    return dims, stats, lam


if __name__ == "__main__":
    for shape, marks, private in EXAMPLES:
        dims, stats, lam = check(17, 16, shape, marks, private)
        require(stats[2] == (2 if shape == "triple" else 1), "old census")
        print(f"{shape} eigenspaces={dims} actual={lam} counts={stats}")
        census = {x: check(17, 16, shape, marks[:-1]+(x,))[1]
                  for x in range(1, 17) if x not in marks[:-1]}
        if shape == "complete":
            require(census[14] == (1, 0, 0), "lost eigenline false positive")
        totals = tuple(map(sum, zip(*census.values())))
        empty = sum(t[0] == 0 for t in census.values())
        observed = len(census), empty, *totals
        expected = {"complete": (9, 5, 6, 2, 2), "missing": (11, 4, 316, 1, 1),
                    "triple": (12, 1, 36, 3, 3)}
        require(observed == expected[shape], "marking census")
        print(f"  {len(census)} markings, {empty} have no eigenline, totals={totals}")
