"""Referee check of the sigma-stable accident of transfer-identities.md section 3.4:
(n, d, p) = (32, 5, 97), generator 28, A = {0,4,8,10,16}, B = {3,5,19,21,22}, C = {6,15,24,26,31}.
Claims: F_97 pencil, not char-0, sigma = 1 + n/2 = 17 in T, and the three-centre parity lemma
fails with B as tester (B has >= 3 odd points; the lemma would force A and C to be antipodally
symmetric on the even class).
Also re-derives the referee lemma E_{d/2} = 0 on reflection-symmetric even configurations on
random examples (exact, in Z[zeta_64]).
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import random
from rt_lib import Cyc, is_pencil_exps, char0_dependent

n, p, g = 32, 97, 28
A, B, C = [0, 4, 8, 10, 16], [3, 5, 19, 21, 22], [6, 15, 24, 26, 31]
cy = Cyc(n)
print('pencil alpha:', is_pencil_exps(A, B, C, g, p))
print('char0 dependent:', char0_dependent(cy, A, B, C))
T = [k for k in range(1, n, 2)
     if is_pencil_exps([k * x % n for x in A], [k * x % n for x in B], [k * x % n for x in C], g, p) is not None]
print('T =', T)
s = 1 + n // 2
print('sigma A,B,C == A,B,C:', [sorted(s * x % n for x in S) == sorted(S) for S in (A, B, C)])
odd_B = [x for x in B if x % 2]
print('odd points of tester B:', odd_B)
for name, S in (('A', A), ('C', C)):
    ev = [x for x in S if x % 2 == 0]
    print(f'{name} even part {ev} antipodally symmetric on even class:',
          set((x + n // 2) % n for x in ev) == set(ev))
# the hypothesis of the lemma: ratio L_A/L_C constant on three sites of one parity of B
print('ratio Z_A/Z_C constant on B (pencil, any order):', is_pencil_exps(A, C, B, g, p) is not None)

# --- referee lemma: middle level vanishes on reflection-symmetric configurations
def E_levels(cy, A, B, C):
    N = cy.n
    d = len(A)
    sA, sB, sC = sum(A) % N, sum(B) % N, sum(C) % N
    eA, eB, eC = cy.elem_sym(A), cy.elem_sym(B), cy.elem_sym(C)
    zA, zB, zC = cy.root(sA), cy.root(sB), cy.root(sC)
    out = []
    for i in range(1, d):
        t1 = cy.mul(cy.sub(zA, zB), cy.sub(eC[i], eB[i]))
        t2 = cy.mul(cy.sub(zC, zB), cy.sub(eA[i], eB[i]))
        out.append(cy.sub(t1, t2))
    return out

random.seed(1)
N = 64
cy64 = Cyc(N)
tested = 0
ok = 0
for trial in range(60):
    d = random.choice([4, 6, 8, 10])
    # C: contains 0 and N/2 (fixed points of x -> -x), plus (d-2)/2 inversion pairs
    pool = list(range(1, N // 2))
    random.shuffle(pool)
    pairsC = pool[:(d - 2) // 2]
    C = sorted({0, N // 2} | set(pairsC) | {(-x) % N for x in pairsC})
    rest = [x for x in range(N) if x not in C and (-x) % N not in C]
    random.shuffle(rest)
    A = []
    for x in rest:
        if len(A) == d:
            break
        if (-x) % N not in A and x not in A and x != (-x) % N:
            A.append(x)
    if len(A) < d:
        continue
    B = [(-x) % N for x in A]
    if set(A) & set(B) or set(A) & set(C) or set(B) & set(C):
        continue
    if len({sum(A) % N, sum(B) % N, sum(C) % N}) < 3:
        continue  # Case I only
    E = E_levels(cy64, A, B, C)
    tested += 1
    if cy64.is_zero(E[d // 2 - 1]):
        ok += 1
print(f'reflection-symmetric random configurations on mu_64 (Case I): middle level zero in {ok}/{tested}')
