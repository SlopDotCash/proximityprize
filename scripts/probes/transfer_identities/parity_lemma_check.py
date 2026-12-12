"""For every pencil in an enum_pencils census file whose Galois stabiliser T contains
sigma = 1 + n/2, test the conclusion of the char-0 three-centre parity lemma: if a fibre (the
tester) has >= 3 points of parity par, the other two fibres are antipodally symmetric on the
opposite parity class.  Over C the lemma holds (Galois + unit independence); for an F_p pencil
with sigma in T only the unit-independence input can fail.
usage: python3 parity_lemma_check.py N d p rawfile
"""
import sys
from pencil_lib import gen_mu, locator_p, mask_to_set
from verify_sol import dependent
if len(sys.argv) != 5:
    sys.exit("usage: parity_lemma_check.py N d p rawfile")
try:
    N, d, p = map(int, sys.argv[1:4])
except ValueError:
    sys.exit("N, d and p must be integers")
if N < 2 or N % 2 or d < 1 or p <= 1 or (p - 1) % N:
    sys.exit("N must be even and at least 2, d positive, and p a prime "
             "congruent to 1 mod N")
try:
    _lines = [ln for ln in open(sys.argv[4])
              if ln.strip() and not ln.startswith('#')]
except OSError as error:
    sys.exit(f"cannot read {sys.argv[4]}: {error.strerror or error}")
if not _lines:
    sys.exit(f"{sys.argv[4]}: no census lines to check")
_parsed = []
for _ln in _lines:
    try:
        _masks = [int(x, 16) for x in _ln.split()]
    except ValueError:
        sys.exit(f"malformed census line: {_ln.strip()!r}")
    if len(_masks) != 3 or any(not 0 <= m < (1 << N) for m in _masks):
        sys.exit(f"census line must have three masks using bits below N: {_ln.strip()!r}")
    if any(bin(m).count("1") != d for m in _masks):
        sys.exit(f"each fibre mask must have exactly d={d} bits: {_ln.strip()!r}")
    _parsed.append(_masks)
g = gen_mu(N, p)
pts = [pow(g, i, p) for i in range(N)]
def sym_on(S, par):
    return all(((s + N // 2) % N in S) for s in S if s % 2 == par)
for masks in _parsed:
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
