"""Referee census of characteristic-zero split pencils with three full fibres on mu_N, N = 8, 16
(and the cubic case N = 32), independent of the reports' enumerators.

Method: enumerate all triples over F_q for a prime q = 1 mod N of about 2^61 (every complex
pencil reduces to one), then keep exactly those that are dependent over Z[zeta_N] (exact test).
Reports: unordered triples; classes under rotation, under rotation + inversion (dihedral), under
the affine group x -> u + k x (k odd); pencils (maps) up to rotation and inversion with their
number of full fibres and whether they have a toric deck (x -> c x or c / x fixing every fibre).
Usage: python3 census_char0.py N d [q]
"""
import sys
from itertools import combinations
from rt_lib import is_prime, element_of_order, from_roots, Cyc, char0_dependent


def find_prime(N, start=2 ** 61):
    q = start - (start % N) + 1
    while not is_prime(q):
        q += N
    return q


def direction(ZS, ZA, q):
    v = [(a - b) % q for a, b in zip(ZS, ZA)][:-1]
    i0 = next(i for i, c in enumerate(v) if c)
    inv = pow(v[i0], q - 2, q)
    return tuple(c * inv % q for c in v)


def canon(triple, maps, N):
    best = None
    for (u, k) in maps:
        img = tuple(sorted(tuple(sorted((u + k * x) % N for x in S)) for S in triple))
        if best is None or img < best:
            best = img
    return best


def main():
    # Extra arguments were dropped, and impossible parameters (three
    # disjoint d-fibres cannot fit in mu_N, or q not a prime 1 mod N)
    # printed an empty census and exited 0 instead of being refused.
    if not 3 <= len(sys.argv) <= 4:
        sys.exit("usage: census_char0.py N d [q]")
    try:
        N, d = int(sys.argv[1]), int(sys.argv[2])
        q = int(sys.argv[3]) if len(sys.argv) > 3 else None
    except ValueError:
        sys.exit(f"N, d and q must be integers, got {sys.argv[1:]!r}")
    if d < 1 or 3 * d > N:
        sys.exit(f"need 1 <= d and 3d <= N for three disjoint fibres, got N={N} d={d}")
    # The cyclotomic basis in rt_lib.Cyc and the odd affine multipliers
    # both assume that N is a power of two.
    if N & (N - 1):
        sys.exit(f"N must be a power of two, got {N}")
    if q is None:
        q = find_prime(N)
    elif not is_prime(q) or q % N != 1:
        sys.exit(f"q must be a prime congruent to 1 mod N, got q={q} N={N}")
    h = element_of_order(N, q)
    pts = [pow(h, i, q) for i in range(N)]
    subsets = list(combinations(range(N), d))
    Z = {S: from_roots([pts[i] for i in S], q) for S in subsets}
    triples = set()
    fibres_of = {}
    for A in subsets:
        sA = set(A)
        dct = {}
        for S in subsets:
            if sA.isdisjoint(S):
                dct.setdefault(direction(Z[S], Z[A], q), []).append(S)
        for v, lst in dct.items():
            if len(lst) < 2:
                continue
            for S1, S2 in combinations(lst, 2):
                if set(S1).isdisjoint(S2):
                    t = frozenset([A, S1, S2])
                    triples.add(t)
                    fibres_of[t] = frozenset([A] + lst)
    cy = Cyc(N)
    char0 = [t for t in triples if char0_dependent(cy, *sorted(t))]
    print(f'N={N} d={d} q={q}: F_q triples {len(triples)}, char-0 triples {len(char0)}')
    rot = [(u, 1) for u in range(N)]
    dih = rot + [(u, -1) for u in range(N)]
    aff = [(u, k) for u in range(N) for k in range(1, N, 2)]
    for name, maps in (('rotation', rot), ('dihedral', dih), ('affine', aff)):
        cl = {canon(tuple(t), maps, N) for t in char0}
        print(f'   classes of char-0 triples mod {name}: {len(cl)}')
    # pencils (maps): sets of full fibres
    pencils = {}
    for t in char0:
        F = fibres_of[t]
        # pencil class up to dihedral maps
        key = None
        for (u, k) in dih:
            img = tuple(sorted(tuple(sorted((u + k * x) % N for x in S)) for S in F))
            if key is None or img < key:
                key = img
        pencils[key] = F
    print(f'   pencils (maps) mod dihedral: {len(pencils)}')
    for key, F in sorted(pencils.items()):
        sets = [frozenset(S) for S in F]
        toric = False
        for (u, k) in dih:
            if (u, k) == (0, 1):
                continue
            if all(frozenset((u + k * x) % N for x in S) == S for S in sets):
                toric = True
                break
        print(f'      fibres={len(F)} toric_deck={toric} rep={key}')
    return char0


if __name__ == '__main__':
    main()
