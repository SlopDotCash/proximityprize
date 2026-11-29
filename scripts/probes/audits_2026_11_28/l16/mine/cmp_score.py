import sys, random
sys.argv = ['x', '1', '0']
src = open('mc_uniform_pool.py').read().split('random.seed(')[0]
exec(src)
sys.path.insert(0, '/tmp/claude-1000/-home-shaw-Work-proximityprize/9f99de5c-9ef9-41ce-a1ab-8576d47d5ad2/scratchpad/audit/l16/probes')
from probe_reciprocal_fiber_lists import signature_of, counts
random.seed(5)
bad = 0
for _ in range(3000):
    R = random.sample(ordinary, 9)
    sig = signature_of(set(R), 128)
    # their score: per-tree product of counts over the 8 subtrees of 4 leaves
    poly = [1] + [0]*9
    for ti in range(8):
        q = counts(sig[4*ti:4*ti+4])
        new = [0]*10
        for i, a in enumerate(poly):
            for j in range(min(len(q), 10 - i)):
                new[i+j] += a * q[j]
        poly = new
    theirs = poly[9]
    mine = sc(vector(R))
    if theirs != mine:
        bad += 1
        if bad < 5: print('score mismatch', R, theirs, mine)
print('score mismatches:', bad)
