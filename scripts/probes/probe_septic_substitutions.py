#!/usr/bin/env python3
"""Exact test of the six-septic construction under rational transformations."""
# SPDX-License-Identifier: MIT OR Apache-2.0
from argparse import ArgumentParser
from functools import reduce
from itertools import combinations
from math import gcd

if __package__:
    from .probe_list_quotients_transfer import P2, certify
    from .probe_septic_half_mca import N, P, W, direct
else:
    from probe_list_quotients_transfer import P2, certify
    from probe_septic_half_mca import N, P, W, direct

S = N // 16
ROWS = tuple(range(6))
TRIPLES = tuple(combinations(ROWS, 3))


def poly(coefs):
    a = [x % P for x in coefs]
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def minus(a, b):
    n = max(len(a), len(b))
    return poly(x - y for x, y in zip(a + (0,) * (n - len(a)), b + (0,) * (n - len(b))))


def times(a, b):
    h = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            h[i + j] += x * y
    return poly(h)


def divide(a, b):
    assert b
    h = [0] * max(0, len(a) - len(b) + 1)
    c = pow(b[-1], -1, P)
    while len(a) >= len(b):
        n = len(a) - len(b)
        h[n] = c * a[-1] % P
        a = minus(a, times((0,) * n + (h[n],), b))
    return poly(h), a


def pgcd(a, b):
    while b:
        a, b = b, divide(a, b)[1]
    return times(a, (pow(a[-1], -1, P),)) if a else ()


def at(f, x):
    return sum(c * pow(x, j, P) for j, c in enumerate(f)) % P


def primitive(w):
    _, _, tables = direct(P, w)
    u, v = [[poly(h) for h in row[1:]] for row in tables]
    det = {}
    for i, j, k in TRIPLES:
        det[i, j, k] = minus(times(minus(u[j], u[i]), minus(v[k], v[i])),
                             times(minus(u[k], u[i]), minus(v[j], v[i])))
    assert max(map(len, det.values())) == 15
    h = reduce(pgcd, det.values())
    expected = reduce(times, [(-pow(w, j, P), 1) for j in (3, 10, 10, 11, 12, 12)])
    assert h == expected
    for key in det:
        p, r = divide(det[key], h)
        assert not r
        det[key] = p
    assert max(map(len, det.values())) == 9
    assert reduce(pgcd, det.values()) == (1,)
    return det


def profile(w):
    det = primitive(w)
    sites = [pow(w, j, P) for j in range(16)]
    bounds = [[1, 3] for _ in sites]
    for level in (0, 1):
        # A double match at order zero, or four matches at order one,
        # requires all the specified minors to vanish together.
        for size in range(2 + 2 * level, 7):
            for subset in combinations(ROWS, size):
                a = [v for key, v in det.items() if len(set(key) & set(subset)) >= level + 2]
                assert a and max(map(len, a)) == 9  # No such coincidence at infinity.
                f = reduce(pgcd, a)
                assert f
                for j, x in enumerate(sites):
                    while not at(f, x):
                        bounds[j][level] = size
                        f, rem = divide(f, (-x, 1))
                        assert not rem
                assert f == (1,)  # No exceptional finite argument outside the table.
    expected = [(4, 5) if j in (0, 6) else (2, 5) if j in (3, 11)
                else (1, 3) if j in (10, 12) else (3, 4) for j in range(16)]
    assert list(map(tuple, bounds)) == expected
    return expected


def dual(B, price):
    """Intercept at each special point and at an ordinary point."""
    intercepts = [max(2 * a, 2 * b - price, 12 - 2 * price) for a, b in [*B, (1, 3)]]
    base = intercepts[-1]
    return base, sum(x - base for x in intercepts[:-1])


def verify():
    assert P == P2 and certify(P) and pow(W, 8, P) == P - 1
    for i in range(1, 16, 2):
        table = profile(pow(W, i, P))
        assert dual(table, 3) == (6, 6)
        assert dual(table, 5) == (2, 58)
    # A line of six sections is already excluded at the preceding radius.
    t, e = 21 * S // 2 + 1, 11 * S // 2 - 1
    assert 5 * (e + 1) + 1 + e // 2 <= 2 * N
    least = 6 * (t - 1)
    holes = (N + 5) // 5
    assert 4 * least - 10 * (N - holes) > 15 * (N // 2 - 1)
    # For a noncollinear rational transformation the two affine prices
    # bound twice the required total number of joint hits.
    assert 6 * N + 6 * S + 3 * (N - 2 - 8 * S) < 2 * least
    assert 2 * N + 18 * (S // 2) + 5 * (N - 2) < 2 * least
    assert N & (N - 1) == 0 and gcd(S, N) == S
    lower = (14 * S + 10 + 17) // 18
    print("All eight primitive roots passed the polynomial gcd and incidence checks.")
    print("Necessary inner degree interval", lower, S - 1)
    print("Every power substitution with a fractional linear change of target is excluded.")


def smt():
    """Optional independent integer feasibility tests. Requires z3-solver."""
    import z3
    d, f, r, h, u, m = z3.Ints("d f r h u m")
    constraints = [d >= 0, f >= 0, f <= d, r >= 0, r + 8 * d <= N - 2,
                   h >= 63 * S, 2 * h <= 6 * N + 6 * f + 3 * r,
                   2 * h <= 2 * N + 58 * f + 5 * r]
    for desc, test in (
        ("large inner degree", [*constraints, d >= S]),
        ("small fiber", [*constraints, f <= S // 2]),
        ("below the restricted interval", [*constraints, 18 * d < 14 * S + 10]),
        ("widely spaced degree", [*constraints, d == m * (S // 4)]),
        ("collinear", [h >= 63 * S, u >= 0, N + 5 * u > 2 * N,
                       4 * h - 10 * (N - u) <= 15 * (N // 2 - 1)])):
        solver = z3.Solver()
        solver.add(*test)
        assert solver.check() == z3.unsat
        print("Infeasible", desc)
    # These inequalities leave other rational substitutions unresolved.
    solver = z3.Solver()
    solver.add(*constraints)
    assert solver.check() == z3.sat
    print("The unrestricted relaxation is feasible. No such map is inferred.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--smt", action="count", help="check the integer implications with Z3")
    args = parser.parse_args()
    if args.smt and args.smt > 1:
        parser.error("--smt may be given at most once")
    args.smt = bool(args.smt)
    if not __debug__:
        raise SystemExit("Use Python without -O")
    verify()
    if args.smt:
        smt()
