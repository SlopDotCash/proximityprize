"""For every pencil in an enum_pencils census file whose Galois stabiliser T contains
sigma = 1 + n/2, test the conclusion of the char-0 three-centre parity lemma: if a fibre (the
tester) has >= 3 points of parity par, the other two fibres are antipodally symmetric on the
opposite parity class.  Over C the lemma holds (Galois + unit independence); for an F_p pencil
with sigma in T only the unit-independence input can fail.
usage: python3 parity_lemma_check.py N d p rawfile
"""
import sys
from pencil_lib import read_fibre_census, gen_mu, locator_p, mask_to_set
from verify_sol import dependent
if len(sys.argv) != 5:
    sys.exit("usage: parity_lemma_check.py N d p rawfile")
if not all(x.isascii() and x.isdigit() for x in sys.argv[1:4]):
    sys.exit("usage: parity_lemma_check.py N d p rawfile")
try:
    N, d, p = map(int, sys.argv[1:4])
except ValueError:
    sys.exit("N, d and p must be integers")
try:
    parsed = read_fibre_census(sys.argv[4], N, d, p)
except (OSError, ValueError) as error:
    sys.exit(str(error))
g = gen_mu(N, p)
pts = [pow(g, i, p) for i in range(N)]
def sym_on(S, par):
    return all(((s + N // 2) % N in S) for s in S if s % 2 == par)
for masks in parsed:
    S = [mask_to_set(m, N) for m in masks]
    T = [t for t in range(1, N, 2) if dependent(*[locator_p([pts[(t * i) % N] for i in s], p) for s in S], p)[0]]
    if (1 + N // 2) in T and len(T) < N // 2:
        print('pencil', S, 'T', T)
        for k in range(3):
            others = [S[j] for j in range(3) if j != k]
            for par in (0, 1):
                cnt = sum(1 for s in S[k] if s % 2 == par)
                if cnt >= 3:
                    print('   tester %d: %d points of parity %d; others antipodal on parity %d: %s'
                          % (k, cnt, par, 1 - par, [sym_on(o, 1 - par) for o in others]))
