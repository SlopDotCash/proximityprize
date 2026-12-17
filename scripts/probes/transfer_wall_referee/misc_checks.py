"""Referee miscellany:
 (a) transfer-norms Lemma 1 census: Case I/II split of the char-0 triples on mu_16 (claimed
     600/728, 64/0, 52/20 at d = 2, 3, 4) and the number of Case-II triples in which one locator
     is the average of the other two (claimed 28 of 748);
 (b) transfer-identities pullback claim (64,11,257) -> (256,44,257) with generator 3 (3^4 = 81).
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: misc_checks.py")

from itertools import combinations
from rt_lib import is_prime, element_of_order, from_roots, Cyc, char0_dependent, pencil_alpha, is_pencil_exps

def find_prime(N, start=2 ** 61):
    q = start - (start % N) + 1
    while not is_prime(q):
        q += N
    return q

N = 16
q = find_prime(N)
h = element_of_order(N, q)
cy = Cyc(N)
tot_avg = 0
tot_II = 0
for d in (2, 3, 4):
    subsets = list(combinations(range(N), d))
    Z = {S: from_roots([pow(h, i, q) for i in S], q) for S in subsets}
    found = set()
    for A in subsets:
        dct = {}
        for S in subsets:
            if set(A).isdisjoint(S):
                v = [(a - b) % q for a, b in zip(Z[S], Z[A])][:-1]
                i0 = next(i for i, c in enumerate(v) if c)
                iv = pow(v[i0], q - 2, q)
                dct.setdefault(tuple(c * iv % q for c in v), []).append(S)
        for lst in dct.values():
            for S1, S2 in combinations(lst, 2):
                if set(S1).isdisjoint(S2):
                    found.add(frozenset([A, S1, S2]))
    c1 = c2 = avg = 0
    for t in found:
        A, B, C = sorted(t)
        if not char0_dependent(cy, A, B, C):
            continue
        PA, PB, PC = (pow(h, sum(S) % N, q) for S in (A, B, C))
        if len({PA, PB, PC}) == 3:
            c1 += 1
        else:
            c2 += 1
            # one locator the average of the other two: some ordering has alpha = -1
            for X, Y, W in ((A, B, C), (B, C, A), (C, A, B)):
                al = pencil_alpha(Z[X], Z[Y], Z[W], q)   # Z_W = al Z_X + (1-al) Z_Y
                if al is not None and al == q - 1:
                    avg += 1
                    break
    tot_avg += avg
    tot_II += c2
    print(f'd={d}: char-0 triples Case I {c1}, Case II {c2}; Case-II triples with a locator = average of the other two: {avg}')
print('total Case II', tot_II, ' with averaged locator', tot_avg)

# (b) pullback
p, gam = 257, 3
A = [1, 11, 15, 28, 39, 40, 43, 44, 47, 51, 52]
B = [12, 13, 17, 20, 21, 24, 25, 36, 49, 53, 63]
C = [0, 2, 6, 7, 18, 23, 41, 46, 57, 58, 62]
assert pow(gam, 4, p) == 81
lift = lambda S: [a + 64 * t for a in S for t in range(4)]
print('(64,11,257) pencil with g = 81:', is_pencil_exps(A, B, C, 81, p) is not None)
A2, B2, C2 = lift(A), lift(B), lift(C)
al = is_pencil_exps(A2, B2, C2, gam, p)
print('pullback (256,44,257) pencil with generator 3:', al is not None,
      ' antipodal fibres:', [set((x + 128) % 256 for x in S) == set(S) for S in (A2, B2, C2)])
