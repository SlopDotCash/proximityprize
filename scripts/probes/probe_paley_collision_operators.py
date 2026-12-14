#!/usr/bin/env python3
"""Prime-field collision operators, full binary matrix algebra and shifted-square traces."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import factorial, prod

from probe_paley_parity_check import forms
from probe_paley_shift_multiplicities import require


def operator(p, sites, j):
    """Use e_0+e_i for i=1,...,n-2 as basis, with the last branch sent to infinity."""
    n = len(sites)-2
    midsum = (sites[0]+sites[j]) % p
    edges = [(a, b) for a, b in combinations(range(n+2), 2)
             if (sites[a]+sites[b]) % p == midsum]
    require((0, j) in edges and all((a, b) == (0, j) or 0 < a < b < j for a, b in edges),
            ("ordering", p, sites, j, edges))
    rows = [0]*n
    for a, b in edges:
        if a == 0:
            rows[b-1] = ((1 << n)-1) ^ (1 << (b-1))
        else:
            rows[a-1] = rows[b-1] = (1 << (a-1)) ^ (1 << (b-1))
    return rows


def algebra_rank(gens):
    """Close the linear span of the identity under right multiplication by each generator."""
    n = len(gens)
    mask = (1 << n)-1
    tables = []
    for rows in gens:
        mult = [0]
        for row in rows:
            mult += [x ^ row for x in mult]
        tables.append(mult)
    basis = {}
    todo = [sum(1 << (i*n+i) for i in range(n))]
    while todo:
        M = todo.pop()
        while M and (k := M.bit_length()) in basis:
            M ^= basis[k]
        if not M:
            continue
        basis[M.bit_length()] = M
        for mult in tables:
            todo.append(sum(mult[(M >> i) & mask] << i for i in range(0, n*n, n)))
    return len(basis)


def check_algebra(p, n):
    # Exhaust every rectified configuration up to translation into [0,(p-1)/2].
    count = multiple = 0
    for tail in combinations(range(1, p//2+1), n-1):
        sites = (0,)+tail
        ops = [operator(p, sites, j) for j in range(1, n-1)]
        require(algebra_rank(ops) == (n-2)**2, ("algebra", p, sites))
        count += 1
        multiple += any(sum(bool(row) for row in op) > 1 for op in ops)
    require(count > 0, ("empty", p, n))
    print(f"p={p} branches={n} configurations={count} simultaneous={multiple}")


def check_moments(p, A, r):
    m = len(A)
    Q = {x*x % p for x in range(1, p)}
    chi = [0]+[1 if x in Q else -1 for x in range(1, p)]
    gross = diagonal = even = regular = singular = 0
    for t in range(p):
        X = [(a-t)**2 % p for a in A]
        cols = [tuple(chi[(x-y) % p] for x in X) for y in range(p)] + [(1,)*m]
        require(max(Counter(X).values()) <= 2, ("fibers", p, t))
        terms = sum(sum(a*b for a, b in zip(u, v))**(2*r) for u in cols for v in cols)
        diag = sum(sum(a*a for a in u)**(2*r) for u in cols)
        gross += terms
        diagonal += diag
        expanded = diag_count = 0
        for indices in combinations_with_replacement(range(m), 2*r):
            counts = Counter(indices)
            weight = factorial(2*r)//prod(factorial(c) for c in counts.values())
            sites = Counter(X[i] for i in indices)
            trace = 1+sum(prod(chi[(x-y) % p]**c for x, c in sites.items()) for y in range(p))
            expanded += weight*trace*trace
            diag_count += weight*(p+1-len(sites))
            if all(c % 2 == 0 for c in sites.values()):
                require(trace == p+1-len(sites), ("even", p, t, indices))
                even += weight
            elif len(sites) < len(counts):
                singular += weight
            else:
                odd = [x for x, c in sites.items() if c % 2]
                clean = 1+sum(prod(chi[(x-y) % p] for x in odd) for y in range(p))
                require(abs(clean-trace) <= len(sites)-len(odd), ("deletions", p, t))
                require(clean*clean <= (len(odd)-2)**2*p, ("curve", p, t))
                regular += weight
        require(terms == expanded and diag == diag_count, ("Gram", p, t, terms, expanded))
    require(regular+singular+even == p*m**(2*r), ("count", p))
    require(even <= p*prod(range(1, 2*r, 2))*(2*m)**r, ("pairing", p))
    print(f"p={p} r={r} even={even} collision={singular} regular={regular} "
          f"off-diagonal numerator={gross-diagonal}")


def check_pencils(p, r):
    # Representatives for a double root, two distinct roots, and a conjugate pair.
    Q = {x*x % p for x in range(1, p)}
    d = next(x for x in range(1, p) if x not in Q)
    chi = [0]+[1 if x in Q else -1 for x in range(1, p)]
    sites = list(range(p+1))

    def value(C, x):
        a, b, c = C
        return a if x == p else (a*x*x+b*x+c) % p

    for kind, D, U, V in [
            ("double", (0, 0, 1), (1, 0, 0), (0, 1, 0)),
            ("split", (0, 1, 0), (1, 0, 0), (0, 0, 1)),
            ("irreducible", (1, 0, -d), (0, 0, 1), (0, 1, 0))]:
        X = [a for a in sites if value(D, a) != 0]
        n = len(X)
        weights = [1 if i % 3 else -1 for i in range(n)]
        pencil_moment = gram = 0
        collisions = Counter()
        for t in sites:
            P = V if t == p else tuple((x+t*y) % p for x, y in zip(U, V))
            image = [value(P, x)*pow(value(D, x), -1, p) % p for x in X]
            require(max(Counter(image).values()) <= 2, ("pencil fibers", p, kind, t))
            collisions.update((i, j) for i, j in combinations(X, 2)
                              if (value(P, i)*value(D, j)-value(P, j)*value(D, i)) % p == 0)
            cols = [[chi[(x-y) % p] for x in image] for y in range(p)]
            pencil_moment += sum(sum(w*z for w, z in zip(weights, col))**(2*r) for col in cols)
            cols.append([1]*n)
            gram += 2*sum(sum(x*y for x, y in zip(u, v))**(2*r) for u, v in combinations(cols, 2))
        require(all(collisions[i, j] == 1 for i, j in combinations(X, 2)), ("pair", p, kind))
        normalized_D = tuple(chi[value(D, x)] for x in sites)
        # The moment partitions every class except D. Include D separately even if the
        # selected representative has different scale, as the power is even.
        total = sum(sum(w*normalized_D[x]*col[x] for w, x in zip(weights, X))**(2*r)
                    for col in forms(p, 2))
        require(total == pencil_moment+sum(weights)**(2*r), ("partition", p, kind))
        print(f"p={p} D={kind} rows={n} weighted={pencil_moment} ordered Gram={gram}")


if __name__ == "__main__":
    for prime, size in ((13, 4), (17, 6), (19, 8), (23, 10)):
        check_algebra(prime, size)
    for prime in (7, 11, 17):
        check_pencils(prime, 3)
    check_moments(7, (0, 1, 2, 5), 2)
    check_moments(13, (1, 2, 3, 4, 6, 9), 3)
    check_moments(17, (0, 1, 2, 4, 8, 12), 4)
