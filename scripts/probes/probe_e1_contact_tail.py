#!/usr/bin/env python3
"""An integral four-row identity proves an all-contact E1 coefficient bound.
Self-contained standard library only; no saved data, imports from probes, or
assertions. The symbolic identities, not a sweep over contacts, prove the tail.
"""

from collections import defaultdict
from fractions import Fraction as F
from math import comb

CHECKS = 0


def require(ok, why):
    global CHECKS
    CHECKS += 1
    if not ok:
        raise ArithmeticError(why)


def add_scaled(v, w, a):
    for j, b in w.items():
        c = v.get(j, F(0)) + a * b
        if c:
            v[j] = c
        else:
            v.pop(j, None)


def combination(rows, target):
    piv = {}
    for i, row in enumerate(rows):
        v = dict(row)
        w = {i: F(1)}
        while v:
            j = min(v)
            a = v[j]
            if j not in piv:
                piv[j] = (
                    {k: b / a for k, b in v.items()},
                    {k: b / a for k, b in w.items()},
                )
                break
            r, c = piv[j]
            add_scaled(v, r, -a)
            add_scaled(w, c, -a)
    v = {target: F(1)}
    w = {}
    while v:
        j = min(v)
        a = v[j]
        require(j in piv, ("coefficient not in row span", target, j))
        r, c = piv[j]
        add_scaled(v, r, -a)
        add_scaled(w, c, a)
    check = {}
    for i, c in w.items():
        add_scaled(check, rows[i], c)
    require(check == {target: F(1)}, "independent row recombination")
    return w


def graded_rows(t, cap):
    out = defaultdict(dict)
    for ell in range(2):
        for j in range((6 - 3 * ell) // 2 + 1):
            for i in range(7 - 3 * ell - 2 * j):
                if (i, j, ell) == (1, 1, 1):
                    continue
                r = t - i - j - ell
                if r < 0:
                    continue
                src = (r, i, j, ell)
                for b in range(r + 1):
                    for c in range(r - b + 1):
                        for e in range(r - b - c + 1):
                            row = (i + r - b - c - e, j + b, ell + c, e)
                            wt = sum((q + 1) * x for q, x in enumerate(row))
                            if wt > cap:
                                continue
                            val = (
                                comb(r, b)
                                * comb(r - b, c)
                                * comb(r - b - c, e)
                                * (-1) ** (b + e)
                            )
                            out[row][src] = F(val)
    labels = sorted(out)
    return labels, [out[x] for x in labels]


def identity_checks():
    total = 0
    for s in range(8):
        cap = s + 7
        labels, rows = graded_rows(s + 2, cap)
        co = combination(rows, (s, 0, 1, 1))
        # Reconstruct the identity in Z[T] for arbitrary coefficient functions.
        # A source column has derivative index source_index=i+2j+3ell; a row has
        # weight J=v+2u+3w+4e. Its actual entry is constant*T^(J-source_index).
        # Multiplication of row J by T^(s+7-J) leaves T^(s+7-source_index).
        terms = {}
        for row_idx, c in co.items():
            require(c.denominator == 1, "integral universal identity")
            J = sum((q + 1) * x for q, x in enumerate(labels[row_idx]))
            require(cap - J >= 0, "polynomial row multiplier")
            for src, val in rows[row_idx].items():
                _, i, j, ell = src
                source_index = i + 2 * j + 3 * ell
                require(J - source_index >= 0, "chart entry exponent")
                key = (src, cap - source_index)
                terms[key] = terms.get(key, F(0)) + c * val
        terms = {key: v for key, v in terms.items() if v}
        require(terms == {((s, 0, 1, 1), s + 2): F(1)}, "full polynomial identity")
        print("integral identity s=", s, "nonzero row multipliers=", len(co))
        total += len(co)
    print(
        "Eight identities,",
        total,
        "nonzero row multipliers; all contact orders covered.",
    )


# Sparse integral polynomials in (T,Z,Y,v,u,w,e).
def poly_add(*ps):
    r = defaultdict(int)
    for p in ps:
        for a, c in p.items():
            r[a] += c
    return {a: c for a, c in r.items() if c}


def scale(p, c):
    return {a: c * v for a, v in p.items() if c * v}


def mul(p, q):
    r = defaultdict(int)
    for a, c in p.items():
        for b, d in q.items():
            r[tuple(x + y for x, y in zip(a, b))] += c * d
    return {a: c for a, c in r.items() if c}


def power(p, n):
    q = {(0,) * 7: 1}
    for _ in range(n):
        q = mul(q, p)
    return q


def var(j):
    es = [0] * 7
    es[j] = 1
    return {tuple(es): 1}


def coeff(p, jet):
    r = {}
    for a, c in p.items():
        if a[3:6] == jet:
            aa = list(a)
            aa[3:6] = [0, 0, 0]
            r[tuple(aa)] = c
    return r


def sharpness():
    T, Z, Y, v, u, w, e = [var(j) for j in range(7)]
    W = poly_add(Y, scale(mul(T, v), -1))
    G = poly_add(mul(v, W), mul(mul(T, Y), u))
    H = poly_add(
        mul(power(Y, 3), w),
        mul(mul(mul(Y, v), poly_add(Y, scale(mul(T, v), -2))), u),
        scale(mul(power(v, 3), W), -1),
    )
    f = poly_add(mul(G, H), mul(power(Z, 211), power(Y, 9)))
    C = coeff(f, (0, 1, 1))
    require(not coeff(f, (1, 1, 1)) and not coeff(f, (0, 3, 0)), "Q=R=0")
    require(C == mul(T, power(Y, 4)), "sharp ordinary coefficient")
    sub = poly_add(
        mul(T, v),
        scale(mul(power(T, 2), u), -1),
        mul(power(T, 3), w),
        scale(mul(power(T, 4), e), -1),
    )
    chart = {}
    for a, c in f.items():
        aa = list(a)
        s = aa[2]
        aa[2] = 0
        chart = poly_add(chart, scale(mul({tuple(aa): 1}, power(sub, s)), c))
    contact = min(a[0] for a in chart)
    ordinary = min(a[0] + a[2] for a in C)
    require((contact, ordinary) == (7, 5), "defect two is sharp")
    require(max(sum(a[2:6]) for a in f) == 9, "actual degree-nine example")
    require(max(a[3] + 2 * a[4] + 3 * a[5] for a in f) == 6, "actual index six")
    require(max(a[5] for a in f) == 1, "last linear")
    require(max(a[4] + 2 * a[5] for a in f) == 3, "actual combined three")
    print("Sharp integral local example: contact 7, coefficient order 5, jet degree 9.")


def production_arithmetic():
    n = 2**30
    D = 2**27 - 1
    A = 321921000
    alpha = 32800
    price = 897000
    tau = 321974000 - A - alpha
    outside = F(n * tau, price)
    gain = F(17239, 400000 + 4 * 17239) * (D - outside)
    require(D > outside and gain > tau, "bootstrap gain dominates the old deficit")
    require(
        558 * ((4 * D + 2) * 9 - 2 * D) + 9 * (n - A + 1) < 3000000000000,
        "on-C family price",
    )
    print(
        "Given the E1 schedule, outside <=",
        outside,
        "and improved normalized slack >=",
        gain - tau,
    )
    print("This arithmetic is a branch implication, not an unrestricted endpoint.")


def main():
    identity_checks()
    sharpness()
    production_arithmetic()
    print(
        "PASS",
        CHECKS,
        "explicit checks; local theorem and sharpness are symbolic integral identities.",
    )


if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    main()
