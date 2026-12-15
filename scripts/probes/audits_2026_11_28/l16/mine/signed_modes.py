# Test the signed-mode claims used by the P1 sixteenth-rate witness at M = 128 on both named primes:
#  (1) the relative signed mode (leaf vector v, high bit of e(R) mod 2M) determines prod(1-u^r) in F_p;
#  (2) the odd-multiplier transport formula for the high bit;
#  (3) the unsigned claim: v determines prod(1-u^r)^2 up to the fixed product (two values).
import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(
        description="Test the signed-mode claims for the P1 sixteenth-rate witness."
    , allow_abbrev=False).parse_args()
import random
from collections import defaultdict
M = 128
P1 = 2**30*(2**128+192)+1
P2 = 2**30*(2*2**128+13)+1
g1 = 303645430271030343624574566109998498685964493478
g2 = 192152681249815148642741928588691886362054863855
assert pow(g1, 2**29, P1) == P1-1 and pow(g1, 2**30, P1) == 1
assert pow(g2, 2**29, P2) == P2-1 and pow(g2, 2**30, P2) == 1
u1 = pow(g1, 2**23, P1); u2 = pow(g2, 2**23, P2)
ordinary = [j for j in range(1, M) if j % 8]
assert len(ordinary) == 112
# leaf structure: leaves are odd exponents up to inversion; node j (even, not mult of 8) has
# children j/2 and (M-j)/2 (its two square roots up to inversion); the leaf vector entry for
# leaf l counts chosen exponents lying on the path from l up to the tree root.
def leaf_of(j):
    return min(j % M, (-j) % M)
leaves = sorted({leaf_of(j) for j in range(1, M, 2)})
assert len(leaves) == 32
def ancestors(l):
    # nodes above leaf l (including itself), as classes {j, -j}
    out = [leaf_of(l)]
    x = l
    while True:
        x = (2 * x) % M
        if x % 8 == 0:
            break
        out.append(leaf_of(x))
    return out
anc = {l: ancestors(l) for l in leaves}
def leafvec(R):
    cls = defaultdict(int)
    for r in R:
        cls[leaf_of(r)] += 1
    return tuple(sum(cls[c] for c in anc[l]) for l in leaves)
def mode(R):
    return (leafvec(R), (sum(R) // M) % 2)   # sum of representatives in [0,M): high bit mod 2M
def val(R, u, p):
    x = 1
    for r in R:
        x = x * (1 - pow(u, r, p)) % p
    return x
random.seed(12345)
# (1) collisions of modes: build many random 9-sets with a FIXED residue of the sum mod M
#     (as at an anchor), bucket by mode, compare field values.
for (u, p, name) in ((u1, P1, 'P1'), (u2, P2, 'P2')):
    buckets = defaultdict(set)
    sq = defaultdict(set)
    trials = 0
    # to force collisions, draw R from small pools sharing leaf structure: random reflections of a base set
    for base_try in range(300):
        base = random.sample(ordinary, 9)
        for _ in range(200):
            # apply random inversions j -> -j to members (preserves leaf vector)
            R = sorted({(-r) % M if random.random() < 0.5 else r for r in base})
            if len(R) != 9:
                continue
            trials += 1
            mo = mode(R)
            res = sum(R) % M
            buckets[(res, mo)].add(val(R, u, p))
            sq[(res, mo[0])].add(val(R, u, p))
    multi = sum(1 for v in buckets.values() if len(v) > 1)
    maxsq = max(len(v) for v in sq.values())
    print(name, 'trials', trials, 'signed buckets', len(buckets), 'buckets with >1 value:', multi,
          ' max values per (residue, leaf vector):', maxsq)
# (2) transport formula for the high bit under odd multipliers w:
def f(w, j):
    return (w * j) // M
bad = 0
for _ in range(20000):
    R = random.sample(ordinary, 9)
    v = leafvec(R)
    e = sum(R)
    w = random.randrange(1, M, 2)
    wR = [(w * r) % M for r in R]
    lhs = sum(wR) % (2 * M)
    corr = sum(vi * f(w, l) for vi, l in zip(v, leaves)) + (w - 1) // 2 * (sum(v) - len(R))
    rhs = (w * e - M * corr) % (2 * M)
    if lhs != rhs:
        bad += 1
print('transport formula mismatches:', bad, 'of 20000')
