#!/usr/bin/env python3
"""Lane 18: independent check at n = 64 (and 128 for the count formula) of the four-family
classification of concurrent triples of pairwise-disjoint chords of the regular 2^nu-gon.

n = 64: the set of concurrent triples with a vertex at 1, enumerated from the 16 maximal torsion
cosets of s16_l18_polygon_concurrency.py, is compared with the exhaustive list obtained by
s16_l18_mds3_psweep.char0 (all 105,432,705 marked triples filtered modulo two 31-bit primes and
then decided exactly in Z[zeta_64]).  The two computations share no code beyond the definition of
Delta_0.
"""
import io, sys, contextlib
import s16_l18_polygon_concurrency as pc
import s16_l18_mds3_psweep as ps

n = int(sys.argv[1]) if len(sys.argv) > 1 else 64
pc.XCHECK = ()
with contextlib.redirect_stdout(io.StringIO()):
    mx = pc.classify()
pred = pc.coset_triples_with_zero(n, mx)
from collections import Counter
tc = Counter(tuple(sorted(v)) for v in pred.values())
print('n=%d: concurrent triples with a vertex at 1 predicted by the families: %d  %s'
      % (n, len(pred), dict(sorted(tc.items()))))
if n <= 64:
    sing = ps.char0(n)
    brute = set(pc.canon_triple(e) for e in sing)
    print('exhaustive (two-prime filter + exact): %d ; sets equal: %s' % (len(brute), brute == set(pred)))
