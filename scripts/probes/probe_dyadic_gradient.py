#!/usr/bin/env python3
"""Exact regression checks for the dyadic two-omission proof.

Run python3 -B scripts/probes/probe_dyadic_gradient.py without arguments.
No external packages, floating-point computations or search data are used.
The proof of the asymptotic theorem and the geometry are in dyadic-gradient.md.
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, isqrt, prod
from random import Random


def require(truth, *message):
    if not truth:
        raise ArithmeticError(message)


def rank(rows, p=None):
    """Rational row rank, or rank modulo a specified prime."""
    pivots = {}
    for row in rows:
        row = [x % p if p else Fraction(x) for x in row]
        for j in range(len(row)):
            x = row[j]
            if not x:
                continue
            if j not in pivots:
                if p:
                    inv = pow(x, -1, p)
                    pivots[j] = [inv*y % p for y in row]
                else:
                    pivots[j] = [y/x for y in row]
                break
            row = [y-x*t for y, t in zip(row, pivots[j], strict=True)]
            if p:
                row = [y % p for y in row]
    return len(pivots)


def shift(row, a):
    """Multiplication by zeta**a in Q[X]/(X**D+1)."""
    D = len(row)
    return [row[(j-a) % D] * (-1 if ((j-a)//D) % 2 else 1)
            for j in range(D)]


def ratios():
    for p in (None, 65537):
        require(rank([[1, 1], [1, 0]], p) == 2, "pivot update", p)
        require(rank([[1, 1], [2, 2]], p) == 1, "proportional", p)
    rng = Random(4571)
    count = equal = 0
    for M in (4, 8, 16, 32):
        D = M//2
        for case in range(30):
            def pick():
                def sample():
                    return [rng.randint(-1, 1) for _ in range(D)]
                size = rng.randrange(1, min(6, D)+1)
                if case % 2:
                    return [sample() for _ in range(size)]
                return [[int(j == i) for j in range(D)]
                        for i in rng.sample(range(D), size)]

            U, V = pick(), pick()
            u, w = rank(U), rank(V)
            mass = sum(u+w-rank([shift(row, a) for row in U] + V)
                       for a in range(M))
            require(0 <= mass <= 2*u*w, M, case, mass, u, w)
            if case % 2 == 0:
                require(mass == 2*u*w, "coordinate equality", M)
                equal += 1
            count += 1
    return count, equal


def shortest(M, t):
    """Search up to sqrt(M) in both directions, using central residues."""
    L = isqrt(M)
    best = min(max(a, abs((t*a + M//2) % M - M//2))
               for a in range(1, L+1))
    require(1 <= best <= L, M, t, best)
    return best


def ceilroot(q):
    return isqrt(q-1)+1


def lattice():
    """Check multiplicities and the worst weighted sum, with no PSD oracle.

    Under sum C=m and C<=m**2/D, a maximizing allocation fills the
    largest multiplicities first. Scale the weights by D for integrality.
    """
    cases = terms = 0
    for v in range(2, 13):
        M, D = 2**v, 2**(v-1)
        lengths = {t: shortest(M, t) for t in range(1, M, 2)}
        hist = Counter(lengths.values())
        total = 0
        for k in sorted(hist):
            total += hist[k]
            require(total <= 8*k*k, M, k, total)
        for s in sorted({2, min(7, D), min(20, D), min(61, D)}):
            h = ceilroot(M*s)
            S = range(1, h+1, 2)
            counts = Counter((pow(a, -1, M)*b) % M for a in S for b in S)
            require(sum(counts.values()) == len(S)**2, M, h)
            for t, length in lengths.items():
                max_lines = 1+4*h*length//M
                per_line = 1+h//length
                require(counts[t] <= max_lines*per_line, M, t, h)
                require(counts[t]*M*length <=
                        M*length + 5*h*M + 4*h*h*length, M, t, h)
                terms += 1
            for m in sorted({(s+3)//4, s//2, s}):
                left = m*D
                cost = 0
                for n in sorted(counts.values(), reverse=True):
                    take = min(left, m*m)
                    cost += n*take
                    left -= take
                # The remaining mass, if any, has zero multiplicity.
                require(cost <= 168*h*h*m, M, s, m, cost)
                require(672*len(S)**2*m*m >= m*cost, M, s, m)
                cases += 1
    return cases, terms


def roots(M, p=65537):
    xi = pow(3, (p-1)//M, p)
    require(pow(xi, M//2, p) == p-1, M, p)
    return [pow(xi, i, p) for i in range(M)]


def conjugate_ranks():
    """A rational upper rank and a modular lower rank agree on the full orbit.

    The modular short rank is independently a lower bound on the short
    characteristic-zero rank. No characteristic-zero statement is inferred
    from a modular rank drop.
    """
    p, rng = 65537, Random(2149)
    trials = 0
    for M in (16, 32, 64, 128):
        D, mu = M//2, roots(M, p)
        for s in (4, min(12, D), min(D, 21)):
            h = ceilroot(M*s)
            for case in range(12):
                cols = (s+3)//4 + case % (s-(s+3)//4+1)
                # Each block is an element of K**s with an integral expansion.
                blocks = []
                for _ in range(1+case % 3):
                    basis = [[rng.randrange(-2, 3) for _ in range(cols)]
                             for _ in range(D)]
                    blocks.append([row + [row[i % cols] for i in range(s-cols)]
                                   for row in basis])
                m = rank([row for block in blocks for row in block])
                orbit = []
                for g in range(1, M, 2):
                    for block in blocks:
                        orbit.append([sum(mu[g*j % M]*x for j, x in enumerate(col)) % p
                                      for col in zip(*block, strict=True)])
                require(rank(orbit, p) == m, M, s, case)
                z = rank(orbit[:((h+1)//2)*len(blocks)], p)
                require(m >= (s+3)//4 and 672*z >= m, s, case, m, z)
                trials += 1
    return trials


def omissions():
    """An explicit zero-message fixture with exactly one constant derivative.

    All arithmetic on the column is in F_65537. Separately expand twice
    each derivative over Q(zeta_32) and compare after reduction.
    """
    M, k, p = 32, 16, 65537
    mu = roots(M, p)
    T = (1, 2, 4, 8)
    hits = [i for i in range(M) if i not in T][:k+2]
    D, s = M//2, len(T)

    def locator(sites, value):
        return prod((value-mu[i]) % p for i in sites) % p

    def y(i):
        u = mu[i]
        return locator(hits, u)*pow(u*(u-1), -1, p) % p

    low = []
    product_class = 0
    for x in hits:
        U = (set(hits) - {x}) | set(T)
        weights = {i: y(i)*pow(locator(U-{i}, mu[i]), -1, p) % p for i in T}

        def phi(sites):
            return sum(weights[i]*locator(sites, mu[i]) for i in T) % p

        require(phi(T) == 0, x)
        derivatives = []
        for i in T:
            u = mu[i]
            got = (-u*phi(set(T)-{i})) % p
            expected = -(u-mu[x])*pow(u-1, -1, p) % p
            require(got == expected != 0, x, i, got)
            # 2 times -1+(x-1)/(u-1). The order of mu[i] is M/i here.
            col = [-2] + [0]*(D-1)
            unit = [1] + [0]*(D-1)
            for j in range(M//(2*i)):
                col = [a+b-c for a, b, c in
                       zip(col, shift(unit, i*j), shift(unit, i*j+x), strict=True)]
            reduced = sum(b*mu[j] for j, b in enumerate(col)) % p
            require(reduced == 2*got % p, x, i, reduced, got)
            derivatives.append(col)
        if rank(derivatives) == 1:
            low.append(x)
        if x == 0:
            # The functional vanishes exactly on the product class.
            for V in combinations(sorted(U), s):
                same_product = (sum(V)-sum(T)) % M == 0
                require((phi(V) == 0) == same_product, V)
                if same_product:
                    require(all(phi(set(V)-{i}) != 0 for i in V), V)
                    product_class += 1
    require(low == [0] and product_class > 1, low, product_class)
    return low, product_class


def falling(n, j):
    return prod(range(n-j+1, n+1))


def incidence():
    cases = 0
    for n in (16, 32, 64, 128):
        for d in (2, 4, 8, 16):
            k = n//d
            for M in (4, 8, 16):
                for s in range(2, min(6, M//2, n-k-2)+1):
                    t = k+s+1
                    for r in range(1, s+1):
                        j = s-r
                        direct = sum(comb(M, i)*comb(n-M, t-i)*falling(i, j)
                                     for i in range(min(t, M)+1))
                        require(direct*falling(n, j) ==
                                comb(n, t)*falling(M, j)*falling(t, j), n, d, M, s, r)
                        require(comb(n, t)*falling(t, j)*falling(k+r+1, r) ==
                                comb(n, k+1)*falling(n-k-1, s), n, k, r)
                        cases += 1
    return cases


def scales():
    """Certify the two cost factors without materializing huge binomials.

    Use n=64J and assume log2(p)>=J. The finite estimate over such fields
    is conditional on n dividing p-1. No particular prime is asserted.
    """
    for s in range(2, 41):
        R = factorial(s+1)*prod(comb(s, i) for i in range(s+1))
        A = 4*s*R
        H = factorial(2*s)*A**(2*s)
        require(H.bit_length() <= 16*s**3, s, H.bit_length())
        require((A+1)**2 > 2*s*R*A+1, s)
    cases = 0
    for t in (16, 20, 24, 33, 64):
        s = 1 << t
        M = (1 << 40)*s**3
        J = (1 << 46)*s**6
        n = 64*J
        r = (s+2999)//3000
        h = ceilroot(M*s)
        # log_2 H <= 2s log_2(2s)+2s(log_2(4s) +
        # (s+1)log_2(s+1)+s(s+1)) <= 16s^3 in these cases.
        logH = 2*s*((t+1)+(t+2)+(s+1)*(t+1)+s*(s+1))
        require(logH <= 16*s**3 and logH*(M//2) < J, s)
        require(n % M == 0 and h <= M and 3000*r >= s, s)
        for d in (2, 4, 8, 16):
            k = n//d
            eta = Fraction(M*(n-k-s-1), n)-2*s*s
            rate = Fraction(1, d)
            require(eta > 0 and s+2 <= n-k, s, d)
            # Each costly reciprocal to power s is at most two by Bernoulli.
            require(2*s*(1-eta/((1-rate)*M)) <= 1 and 2*s*s <= n, s, d)
            # e<3 in the binomial upper bound.
            require(Fraction(3*s, r)*s*h/(rate*M) <= Fraction(1, 2), s, d)
            # Absorb 2n into the first two binomial factors.
            require(512*(s+2)**2 <= n and 2*(s+2) <= k+s+2, s, d)
            require(s >= 7*6000 and 65 <= 2**7, s)
            require(s**6 * 2**46 == J and n >= 2**148, s, n)
            require((2**23*s)**6 >= 6000**6*n, "budget constant", n)
            cases += 1
    return cases


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    print("rational subspaces, sharp cases", ratios())
    print("weighted rank bounds, lattice counts", lattice())
    print("conjugate rank comparisons", conjugate_ranks())
    print("rank-one omissions, full product-class locators", omissions())
    print("falling-factorial identities", incidence())
    print("scale checks", scales())
    print("PASS for the checked instances. The general theorem is a written proof.")


if __name__ == "__main__":
    main()
