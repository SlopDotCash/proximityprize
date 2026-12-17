#!/usr/bin/env python3
"""Exact integral E3 counterexample to extrapolating C-contact >= g-1.
All fields of characteristic > 3; arbitrary local grid centre. This is a
local irreducible-factor obstruction, not a strict global MCA assignment.
Standard library only, with explicit errors and no imported probe code.
"""

import argparse
from collections import defaultdict


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def add(*polys):
    q = defaultdict(int)
    for p in polys:
        for a, c in p.items():
            q[a] += c
    return {a: c for a, c in q.items() if c}


def mul(p, q):
    r = defaultdict(int)
    for a, c in p.items():
        for b, d in q.items():
            r[tuple(x + y for x, y in zip(a, b))] += c * d
    return {a: c for a, c in r.items() if c}


def scale(c, p):
    return {a: c * b for a, b in p.items() if c * b}


def power(p, n):
    q = {(0,) * 7: 1}
    for _ in range(n):
        q = mul(q, p)
    return q


def var(i):
    a = [0] * 7
    a[i] = 1
    return {tuple(a): 1}


def subY(p, y):
    q = {}
    for a, c in p.items():
        aa = list(a)
        s = aa[2]
        aa[2] = 0
        q = add(q, scale(c, mul({tuple(aa): 1}, power(y, s))))
    return q


def coefficient(p, i, j, last_index):
    q = {}
    for a, c in p.items():
        if a[3:6] == (i, j, last_index):
            aa = list(a)
            aa[3:6] = [0, 0, 0]
            q[tuple(aa)] = c
    return q


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    T, Z, Y, v, b, c, e = [var(i) for i in range(7)]
    W = add(Y, scale(-1, mul(T, v)))
    G = add(mul(v, W), mul(mul(T, Y), b))
    H = add(
        mul(power(Y, 3), c),
        mul(mul(mul(Y, v), add(Y, scale(-2, mul(T, v)))), b),
        scale(-1, mul(power(v, 3), W)),
    )
    core = mul(G, H)
    expected = {
        (0, 0, 2, 4, 0, 0, 0): -1,
        (0, 0, 3, 2, 1, 0, 0): 1,
        (0, 0, 4, 1, 0, 1, 0): 1,
        (1, 0, 1, 5, 0, 0, 0): 2,
        (1, 0, 2, 3, 1, 0, 0): -4,
        (1, 0, 3, 1, 2, 0, 0): 1,
        (1, 0, 3, 2, 0, 1, 0): -1,
        (1, 0, 4, 0, 1, 1, 0): 1,
        (2, 0, 0, 6, 0, 0, 0): -1,
        (2, 0, 1, 4, 1, 0, 0): 3,
        (2, 0, 2, 2, 2, 0, 0): -2,
    }
    require(core == expected, "exact displayed factorization of the unperturbed core")
    f = add(core, mul(power(Z, 209), power(Y, 11)))
    chart = add(
        mul(T, v),
        scale(-1, mul(power(T, 2), b)),
        mul(power(T, 3), c),
        scale(-1, mul(power(T, 4), e)),
    )
    ff = subY(f, chart)
    require(min(a[0] for a in ff) == 7, "exact free-chart contact seven")
    require(
        any(a[0] == 7 and abs(cc) == 1 for a, cc in ff.items()),
        "unit leading contact coefficient",
    )
    require(coefficient(f, 1, 1, 1) == {} and coefficient(f, 0, 3, 0) == {}, "Q=R=0")
    C = coefficient(f, 0, 1, 1)
    require(C == mul(T, power(Y, 4)), "C=T Y^4")
    require(min(a[0] + a[2] for a in C) == 5, "ordinary C contact is five, not six")
    S = {}
    for a, cc in f.items():
        if a[5]:
            aa = list(a)
            aa[5] -= 1
            S[tuple(aa)] = cc * a[5]
    require(
        S == mul(power(Y, 3), G), "separant factorization for the written Gauss proof"
    )
    require(
        {a: cc for a, cc in f.items() if a[2] == 0} == {(2, 0, 0, 6, 0, 0, 0): -1},
        "Y does not divide the constant coefficient",
    )
    D = 2**27 - 1
    caps = (
        max(sum(a[1:6]) for a in f),
        max(sum(a[2:6]) for a in f),
        max(a[3] + 2 * a[4] + 3 * a[5] for a in f),
        max(a[5] for a in f),
        max(a[4] + 2 * a[5] for a in f),
        max(a[0] + D * sum(a[2:6]) for a in f),
    )
    require(caps == (220, 11, 6, 1, 3, 11 * D), ("literal E3 caps", caps))
    print(
        "PASS integral factorization, chart contact7, Q=R=0, C order5, exact E3 caps",
        caps,
    )
    print(
        "Irreducibility: written Gauss argument from S=Y^3 G and the Z^209 Y^11 perturbation."
    )
    print("SCOPE: local obstruction only; no strict global witness family is supplied.")


if __name__ == "__main__":
    main()
