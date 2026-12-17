#!/usr/bin/env python3
"""Lane 18: reconcile the four-family classification with the repository's mu_32 census of
degree-2 three-split pencils (docs/research/proximity-gap/dyadic-radius-successor-list-three.md,
Section 6: 2401 classes "up to the dihedral action on the first root set", 2296 of them not a
pullback under X -> X^2).

A degree-2 three-split pencil with pairwise disjoint root sets is a triple of pairs in involution.
The census normalises the first root set by the dihedral group (first chord {1, zeta^b},
1 <= b <= n/2) and counts all completions; we do the same from the family list and also count the
completions that are three diameters (pullbacks under X -> X^2).  Expected at n = 32: 2401 and
2401 - 2296 = 105.
"""
import io, sys, contextlib
import s16_l18_polygon_concurrency as pc

pc.XCHECK = ()
with contextlib.redirect_stdout(io.StringIO()):
    mx = pc.classify()
for n in (16, 32):
    marked = pc.coset_triples_with_zero(n, mx)
    N = {}
    diam = {}
    for t in marked:
        (first,) = [ch for ch in t if 0 in ch]
        (b,) = [x for x in first if x != 0]
        N[b] = N.get(b, 0) + 1
        if all(len(set(x % (n // 2) for x in ch)) == 1 for ch in t):
            diam[b] = diam.get(b, 0) + 1
    assert all(N[b] == N[n - b] for b in range(1, n))
    total = sum(N[b] for b in range(1, n // 2 + 1))
    pull = sum(diam.get(b, 0) for b in range(1, n // 2 + 1))
    print('n=%d: concurrent triples with a chord through 1: %d ; completions N_b of the chord {1, zeta^b}: %s'
          % (n, len(marked), [N[b] for b in range(1, n // 2 + 1)]))
    print('      classes with the first root set normalised by the dihedral group (b = 1..n/2): %d ; '
          'of which three diameters (pullbacks under X -> X^2): %d ; not a pullback: %d'
          % (total, pull, total - pull))
