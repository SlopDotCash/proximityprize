#!/usr/bin/env python3
"""Exact checks for projective binary forms and their pencils, degrees one to three."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import product
from math import prod

from probe_paley_shift_multiplicities import require


def evaluate(v, x, p):
    z = 0
    for c in reversed(v):
        z = (z*x + c) % p
    return z


def forms(p, h):
    return [v + (1,) + (0,)*(h-k) for k in range(h+1)
            for v in product(range(p), repeat=k)]


def field_columns(p, j, A):
    """Quadratic signs of x-u over an independently constructed extension field."""
    elements = list(product(range(p), repeat=j))
    # In degrees 2 and 3 irreducibility is equivalent to having no field root.
    modulus = ((0,) if j == 1 else next(
        v for v in elements if all(evaluate(v+(1,), x, p) for x in range(p))))

    def square(v):
        a = [0]*(2*j-1)
        for i, u in enumerate(v):
            for k, w in enumerate(v):
                a[i+k] += u*w
        for d in range(2*j-2, j-1, -1):
            for k, c in enumerate(modulus):
                a[d-j+k] -= a[d]*c
        return tuple(t % p for t in a[:j])

    squares = {square(u) for u in elements}
    require(len(squares) == (p**j+1)//2, ("field", p, j))

    def sign(v):
        return 0 if not any(v) else 1 if v in squares else -1

    return [tuple(sign(((x-u[0]) % p,) + tuple(-y % p for y in u[1:]))
                  for x in A) for u in elements]


def pencil(q, r, p):
    """Canonical reduced row basis of the span of two distinct forms."""
    i = next(j for j, x in enumerate(q) if x or r[j])
    if not q[i]:
        q, r = r, q
    a = tuple(x*pow(q[i], -1, p) % p for x in q)
    b = tuple((y-r[i]*x) % p for x, y in zip(a, r))
    k = next(j for j, x in enumerate(b) if x)
    b = tuple(y*pow(b[k], -1, p) % p for y in b)
    return tuple((x-a[k]*y) % p for x, y in zip(a, b)), b


def check(p, A, r):
    classes = [forms(p, h) for h in range(4)]
    squares = {i*i % p for i in range(1, p)}

    def sign(x):
        return 0 if x == 0 else 1 if x in squares else -1

    columns = [{q: tuple(sign(evaluate(q, x, p)) for x in A) for q in level}
               for level in classes]
    extensions = [field_columns(p, j, A) for j in range(1, 4)]
    total = [0]*4
    for indices in product(range(len(A)), repeat=2*r):
        def term(v):
            return prod(v[i] for i in indices)

        sigma = [sum(map(term, level.values())) for level in columns]
        S = [1 + sum(map(term, level)) for level in extensions]
        for h in range(1, 4):
            require(h*sigma[h] == sum(S[j-1]*sigma[h-j] for j in range(1, h+1)),
                    ("recurrence", p, h, indices))
            total[h] += sigma[h]**2

    for h in range(1, 4):
        V, counts = {}, {}
        diagonal = 0
        for q, a in columns[h].items():
            for t, b in columns[h].items():
                moment = sum(x*y for x, y in zip(a, b))**(2*r)
                if q == t:
                    diagonal += moment
                    continue
                W = pencil(q, t, p)
                V[W] = V.get(W, 0) + moment
                counts[W] = counts.get(W, 0) + 1
        require(set(counts.values()) == {p*(p+1)}, ("incidence", p, h))
        require(sum(V.values()) + diagonal == total[h], ("expansion", p, h))
        if h == 1:
            linear = sum(V.values())
        padded = {pencil(H+(0,), (0,)+H, p)
                  for H, v in columns[h-1].items() if all(v)}
        require(all(V[W] == linear for W in padded), ("padding", p, h))
        require(h == 1 or len(padded) >= len(classes[h-1])-len(A)*len(classes[h-2]),
                ("union bound", p, h))
        print(f"p={p} h={h} r={r} tuples={len(A)**(2*r)} "
              f"pencils={len(V)} unchanged={len(padded)}")


if __name__ == "__main__":
    check(3, [0, 2], 3)
    check(5, [0, 1, 3], 3)
    check(7, [0, 2, 3], 2)
