"""Referee re-census at n = 16 over small primes (cross-check of transfer-identities 3.2 and
transfer-norms section 6): dihedral classes of split-pencil triples, how many are reductions of
characteristic-0 pencils, ramification (e_0, e_inf) of the accidental ones, Case I/II, and for
the char-0 triples the number with a locator equal to the average of the other two.
Usage: python3 census_small_p.py N d p [p ...]
"""

import sys as _sys

if __name__ == "__main__" and (len(_sys.argv) < 4):
    _sys.exit("usage: census_small_p.py N D P [P...]")

import sys
from itertools import combinations
from rt_lib import element_of_order, from_roots, Cyc, char0_dependent, pencil_alpha, psub, is_prime

def canon(triple, N):
    best = None
    for u in range(N):
        for k in (1, -1):
            img = tuple(sorted(tuple(sorted((u + k * x) % N for x in S)) for S in triple))
            if best is None or img < best:
                best = img
    return best

def run(N, d, p):
    g = element_of_order(N, p)
    pts = [pow(g, i, p) for i in range(N)]
    subsets = list(combinations(range(N), d))
    Z = {S: from_roots([pts[i] for i in S], p) for S in subsets}
    triples = set()
    for A in subsets:
        sA = set(A)
        dct = {}
        for S in subsets:
            if sA.isdisjoint(S):
                v = [(a - b) % p for a, b in zip(Z[S], Z[A])][:-1]
                i0 = next(i for i, c in enumerate(v) if c)
                iv = pow(v[i0], p - 2, p)
                dct.setdefault(tuple(c * iv % p for c in v), []).append(S)
        for lst in dct.values():
            for S1, S2 in combinations(lst, 2):
                if set(S1).isdisjoint(S2):
                    triples.add(frozenset([A, S1, S2]))
    cy = Cyc(N)
    classes = {}
    for t in triples:
        c = canon(tuple(t), N)
        classes.setdefault(c, t)
    nchar0 = 0
    ram = {}
    cases = {}
    for c, t in classes.items():
        A, B, C = sorted(t)
        if char0_dependent(cy, A, B, C):
            nchar0 += 1
            continue
        ZA, ZB = Z[A], Z[B]
        U = psub(ZA, ZB, p)
        einf = d - max(i for i, x in enumerate(U) if x)
        # e_0 via reciprocal polynomials
        RA = [x * pow(ZA[0], p - 2, p) % p for x in reversed(ZA)]
        RB = [x * pow(ZB[0], p - 2, p) % p for x in reversed(ZB)]
        U0 = psub(RA, RB, p)
        e0 = d - max(i for i, x in enumerate(U0) if x)
        ram[(e0, einf)] = ram.get((e0, einf), 0) + 1
        PA, PB, PC = (pow(g, sum(S) % N, p) for S in (A, B, C))
        cs = 'I' if len({PA, PB, PC}) == 3 else 'II'
        cases[cs] = cases.get(cs, 0) + 1
    return len(classes), nchar0, ram, cases

if __name__ == '__main__':
    if not all(x.isascii() and x.isdigit() for x in sys.argv[1:]):
        sys.exit("usage: census_small_p.py N D P [P...]")
    try:
        N, d = int(sys.argv[1]), int(sys.argv[2])
        ps = [int(x) for x in sys.argv[3:]]
    except ValueError:
        sys.exit("usage: census_small_p.py N D P [P...]")
    if (N < 2 or N & (N - 1) or d < 1
            or any((p - 1) % N or not is_prime(p) for p in ps)):
        sys.exit("usage: census_small_p.py N D P [P...]")
    for p in ps:
        tot, c0, ram, cases = run(N, d, p)
        print(f'(N,d,p)=({N},{d},{p}): dihedral classes {tot}, char-0 {c0}, modp-only {tot - c0};'
              f' accidental (e0,einf): {ram}; Case: {cases}', flush=True)
