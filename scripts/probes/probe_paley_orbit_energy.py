#!/usr/bin/env python3
"""Numerical checks of the signed Paley orbit identities, in cyclic coordinates."""

import argparse
import cmath
from itertools import product
from math import pi, sqrt
from random import Random


def check(test, *where):
    if not test:
        raise AssertionError(where)


def close(a, b):
    return abs(a - b) <= 1e-9 * max(1, abs(a), abs(b))


def kernels(p):
    """Return the cyclic group kernels after removing the two vertex phases."""
    def chi(x):
        t = pow(x, (p - 1) // 2, p)
        return -1 if t == p - 1 else t

    yield [chi(-t) for t in range(p)]
    g = next(x for x in range(1, p)
             if len({pow(x, t, p) for t in range(p-1)}) == p-1)
    yield [chi(1 - pow(g, t, p)) for t in range(p-1)]

    # Take a primitive generator of the quadratic extension. Its (p+1)st
    # power generates the base field units, on which kappa equals chi.
    d = next(x for x in range(p) if chi(x) == -1)
    for a, b in product(range(p), repeat=2):
        if not b:
            continue
        x, y = 1, 0
        powers = []
        while not powers or (x, y) != (1, 0):
            powers.append((x, y))
            x, y = (a*x + d*b*y) % p, (a*y + b*x) % p
        if len(powers) == p*p - 1:
            break
    check(len(powers) == p*p - 1, "primitive element", p)
    root = cmath.exp(1j*pi/(p+1))
    phi = [chi(y) * root**(-t) for t, (_, y) in enumerate(powers[:p+1])]
    for s, (x, y) in enumerate(powers[:p+1]):
        for t, (z, w) in enumerate(powers[:p+1]):
            value = chi(x*x - d*y*y) * root**(t-s) * phi[(t-s) % (p+1)]
            check(close(chi(x*w-y*z), value), "nonsplit phases", p, s, t)
    yield phi


def trial(phi, rng, count):
    size = len(phi)
    group = range(size)

    def sample():
        return set(rng.sample(group, rng.randrange(1, size+1)))

    def unit(s):
        phases = [1] if count % 4 == 0 else [1, -1, 1j, -1j, 2+1j]
        weights = [rng.choice(phases) if x in s else 0 for x in group]
        norm = sqrt(sum(abs(z)**2 for z in weights))
        return [z/norm for z in weights]

    rows, cols, moves = sample(), sample(), sample()
    target = {(y+j) % size for y in cols for j in moves}
    m, n, r = len(rows), len(cols), len(moves)
    k = len(target)/n
    u, v = unit(rows), unit(cols)
    response = [sum(u[x]*phi[(y-x) % size].conjugate() for x in rows)
                for y in group]
    pairing = sum(response[y].conjugate()*v[y] for y in cols)/sqrt(m*n)
    corr = [sum(u[x].conjugate()*v[(x+g) % size] for x in rows) for g in group]
    c = [sum(phi[(-j-z) % size]*corr[(-j-z) % size] for j in moves)/(r*sqrt(m*n))
         for z in group]
    check(close(sum(c), pairing), "signed lift")
    gram = [[sum(phi[(-j-z) % size].conjugate()*phi[(-j-w) % size]
                 for j in moves)/r for w in group] for z in group]
    weight = [[sum(u[(i+z) % size]*u[(i+w) % size].conjugate()
                   for i in target) for w in group] for z in group]
    total = sum(gram[z][w]*weight[z][w] for z in group for w in group)
    copies = sum(abs(response[(i-j) % size])**2 for i in target for j in moves)/r
    check(close(total, copies), "Gram expansion")
    energy = sum(abs(z)**2 for row in weight for z in row)
    cross = [abs(sum(u[x]*u[(x+t) % size].conjugate() for x in rows))**2
             for t in group]
    check(close(energy, sum(cross[(i-j) % size] for i in target for j in target)),
          "Gram swap")
    root = cmath.exp(-2j*pi/size)
    spectrum = [abs(sum(u[x]*root**(x*t) for x in rows))**2 for t in group]
    check(close(sum(cross), sum(t*t for t in spectrum)/size), "Parseval")
    nz = [sum(abs(u[(i+z) % size])**2 for i in target) for z in group]
    for d in (1, 2, 4):
        b = [sum(abs(z)**(2*d) for z in row) for row in gram]
        h = [nz[z]/n*(b[z]/m)**(1/(2*d)) for z in group]
        value = 0
        for z in group:
            if h[z]:
                value += abs(c[z])**2/h[z]
            else:
                check(close(c[z], 0), "zero dual weight")
        check(value <= 1 + 1e-9, "dual bound", d, value)
        lhs = sum(map(abs, c))**(4*d+2)
        rhs = k**(2*d)*sum(b)/m*sum(abs(t)**2 for t in c)
        check(lhs <= rhs + 1e-9, "signed interpolation", d, lhs, rhs)
        delta2 = sum(abs(response[y])**2 for y in cols)/(m*n)
        check(delta2**(2*d) <= k**(2*d-1)*sum(b)*max(spectrum)/(m*m*n) + 1e-9,
              "adjoint bound", d)


def main():
    argparse.ArgumentParser(description=__doc__).parse_args()
    rng = Random(271828)
    total = 0
    for p in (3, 5, 7, 11, 13, 17):
        for phi in kernels(p):
            for j in range(128):
                trial(phi, rng, j)
                total += 1
    print(f"Checked {total} signed orbit samples at orders 1, 2 and 4.")


if __name__ == "__main__":
    main()
