#!/usr/bin/env python3
"""Check the signed, all-width Paley identity over polynomial rings."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, product
from math import comb

from probe_paley_shift_multiplicities import (
    add_signed, determinant, evaluate, multiply, poly_det, polynomial_power,
    require, translated_coefficients, trim,
)
from probe_paley_signed_square_root import characters, signed_jets


def staircase(forms, height, p):
    """Compute the Schur polynomial by the dual Jacobi-Trudi determinant."""
    if height <= 0:
        return [1]
    elementary = [[1]] + [[] for _ in forms]
    for k, form in enumerate(forms):
        for j in range(k+1, 0, -1):
            elementary[j] = add_signed(elementary[j], multiply(form, elementary[j-1], p), 1, p)

    def e(i):
        return elementary[i] if 0 <= i <= len(forms) else []

    return poly_det([[e(height-2*i+j) for j in range(height)] for i in range(height)], p)


def normal_indices(p, sites, signs, t):
    """Euclidean algorithm on the majority and minority locators."""
    chi = characters(p)
    parts = [[1], [1]]
    for u, w in zip(sites, signs):
        h = (t+u) % p
        if h:
            index = int(w*chi[h] < 0)
            parts[index] = multiply(parts[index], [-pow(h, -1, p), 1], p)
    first, second = sorted(parts, key=len, reverse=True)
    indices = {len(first)-1}
    while second:
        indices.add(len(second)-1)
        while len(first) >= len(second):
            q = first[-1]*pow(second[-1], -1, p) % p
            first = add_signed(first, [0]*(len(first)-len(second))+[q*c for c in second], -1, p)
        first, second = second, first
    require(len(first) == 1, "coprime locators")
    return sorted(indices)


def check(p, sites, signs):
    a, d, m = len(sites), (p-1)//2, len(sites)//2
    frobenius = [0, p-1]+[0]*(p-2)+[1]
    source = [1]
    for u in sites:
        source = multiply(source, [u, 1], p)
    forms = [[w*comb(d, j)*pow(u, d-j, p) % p for j in range(d+1)]
             for u, w in zip(sites, signs)]
    jets = signed_jets(sites, signs, d+a-2, m, p)
    central = determinant(jets, m, p)
    chi = characters(p)
    indices = [normal_indices(p, sites, signs, t) for t in range(p)]
    orders = count = extra = 0
    for x in range(m+1):
        r = a-2*x
        det = determinant(jets, x, p)
        schur = staircase(forms, r-1, p)
        left = multiply(polynomial_power(frobenius, r*r//4, p), det, p)
        right = multiply(polynomial_power(source, m-x, p), multiply(central, schur, p), p)
        right = trim([((-1)**(m-x))*c % p for c in right])
        require(left == right, ("polynomial identity", p, sites, signs, x))
        count += 1
        for t in range(p):
            row = [w*chi[(t+u) % p] for u, w in zip(sites, signs)]
            b, z = abs(sum(row)), row.count(0)
            value = evaluate(schur, t, p)
            require((value != 0) == (b >= r-1), ("filter", p, sites, signs, x, t))
            local = translated_coefficients(det, t, p)
            nu = next(i for i, c in enumerate(local) if c)
            lo = max(i for i in indices[t] if i <= x)
            hi = min(i for i in indices[t] if i >= x)
            require(nu == (x-lo)*(hi-x), ("Euclidean profile", p, sites, signs, x, t))
            e = (a-z-b)//2
            if e <= x:
                require(nu == (x-e)*(a-z-x-e), ("exact order", p, sites, signs, x, t))
                orders += 1
            elif nu:
                extra += 1
    return count, orders, extra


def main():
    totals = [0, 0, 0]
    for p in (3, 5, 7, 11, 13, 17, 19):
        for a in range(2, min((p+1)//2, 8)+1):
            choices = combinations(range(p), a) if p <= 7 else [tuple(range(a))]
            for sites in choices:
                tails = product((1, -1), repeat=a-1) if p <= 13 else [(1,)*(a-1), (-1,)*(a-1)]
                for rest in tails:
                    result = check(p, sites, (1, *rest))
                    totals = [x+y for x, y in zip(totals, result)]
    require(totals[2] > 0, "missing accidental zeros")
    print(f"{totals[0]} polynomial identities, {totals[1]} exact orders, "
          f"{totals[2]} extra low-bias roots")


if __name__ == "__main__":
    main()
