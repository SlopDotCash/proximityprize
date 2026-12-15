#!/usr/bin/env python3
"""Local weighted-degree checks and list sums over small prime fields."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from functools import cache
from itertools import chain
from math import factorial, floor, log, prod

from probe_paley_shift_multiplicities import require


@cache
def monomials(s, weight):
    if s == 0:
        return ((),) if weight == 0 else ()
    return tuple(v + (e,) for e in range(weight//s+1)
                 for v in monomials(s-1, weight-s*e))


def check_layer(p, s, d, w):
    """Span the weight-w layer by multiples of the s consecutive coefficients."""
    pivots = {}
    size = len(monomials(s, w))
    for t in range(d+1, d+s+1):
        terms = [(v, pow(prod(factorial(a) for a in v), -1, p)) for v in monomials(s, t)]
        for u in monomials(s, w-t):
            row = {tuple(i+j for i, j in zip(u, v)): c for v, c in terms}
            while row:
                col = max(row)
                if col not in pivots:
                    scale = pow(row[col], -1, p)
                    pivots[col] = {v: x*scale % p for v, x in row.items()}
                    break
                scale = row[col]
                for v, x in pivots[col].items():
                    y = (row.get(v, 0)-scale*x) % p
                    if y:
                        row[v] = y
                    else:
                        row.pop(v, None)
    require(len(pivots) == size, ("layer", p, s, d, w, len(pivots), size))


def check_lists(p, h, s):
    """Use changing triangular bases in dimension two with translated interval lists."""
    D = (p-1)*s*(s+1)//2
    count = 1+floor(D*log(2*D+1)/(h-s+1))
    zero = (0,)*(2*s)
    reachable = {zero}
    for k in range(count):
        for j, (a, b) in enumerate(((1, k % p), (0, 1))):
            allowed = [(j+2*k+t) % p for t in range(h+1)]
            addends = [tuple(chain.from_iterable((a*pow(x, q, p), b*pow(x, q, p))
                                                 for q in range(1, s+1))) for x in allowed]
            reachable = {tuple((u+v) % p for u, v in zip(y, z))
                         for y in reachable for z in addends}
        if len(reachable) == p**(2*s):
            return len(reachable)
    raise ArithmeticError(("unattained syndromes", p, h, s, count, len(reachable)))


def main():
    layers = 0
    for p in (3, 5, 7, 11):
        for s in range(1, min(p, 5)):
            for d in range(p-s):
                for w in range(s*d+1, s*d+s+1):
                    check_layer(p, s, d, w)
                    layers += 1
    print(f"Checked {layers} weighted layers by modular elimination.")
    totals = [check_lists(*params) for params in
              [(3, 2, 2), (5, 3, 2), (5, 4, 3), (7, 3, 2), (11, 4, 2)]]
    print(f"All targets attained in five systems of sizes {totals}.")


if __name__ == "__main__":
    main()
