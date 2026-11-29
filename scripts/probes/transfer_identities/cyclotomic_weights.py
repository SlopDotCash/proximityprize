"""Check: for a split pencil Z_C = alpha Z_A + beta Z_B (monic), evaluating at X=0 gives
Pi(C) = alpha Pi(A) + beta Pi(B) (Pi = product of the fibre), so if Pi(A) != Pi(B):
alpha = (Pi C - Pi B)/(Pi A - Pi B), beta = (Pi A - Pi C)/(Pi A - Pi B): the pencil coefficients and
the cross-ratio lambda = -beta/alpha are ratios of differences of n-th roots of unity, and the three
products are either pairwise distinct or all equal.  Also checks the normalised map
psi = (Pi B Z_A - Pi A Z_B)/(Z_A - Z_B): psi(0)=0, psi(inf)=inf, psi = Pi S on each full fibre S.
usage: python3 cyclotomic_weights.py [--sol] N d p file
"""
import sys
from pencil_lib import gen_mu, locator_p, mask_to_set
from verify_sol import prim_root, dependent
from verify_identities import peval

args = sys.argv[1:]
sol = args[0] == "--sol"
if sol:
    args = args[1:]
N, d, p = map(int, args[:3])
g = pow(prim_root(p), (p - 1) // N, p) if sol else gen_mu(N, p)
pts = [pow(g, i, p) for i in range(N)]
seen = set(); ok_all = True; nall = 0
for ln in open(args[3]):
    if ln.startswith("#") or not ln.strip():
        continue
    parts = ln.split()
    if parts[0] == "SOL":
        parts = parts[1:4]
    masks = tuple(int(x, 16) for x in parts[:3])
    if tuple(sorted(masks)) in seen:
        continue
    seen.add(tuple(sorted(masks)))
    S = [mask_to_set(m, N) for m in masks]
    Z = [locator_p([pts[i] for i in s], p) for s in S]
    ok, beta = dependent(*Z, p)
    alpha = (1 - beta) % p
    Pi = [1, 1, 1]
    for k in range(3):
        for i in S[k]:
            Pi[k] = Pi[k] * pts[i] % p
    if Pi[0] != Pi[1]:
        a2 = (Pi[2] - Pi[1]) * pow(Pi[0] - Pi[1], p - 2, p) % p
        good = (a2 == alpha) and len(set(Pi)) == 3
        # psi checks
        num = [(Pi[1] * x - Pi[0] * y) % p for x, y in zip(Z[0], Z[1])]
        den = [(x - y) % p for x, y in zip(Z[0], Z[1])]
        good &= (num[0] == 0)
        for k in range(3):
            for i in S[k]:
                x = pts[i]
                good &= (peval(num, x, p) == Pi[k] * peval(den, x, p) % p)
    else:
        good = (Pi[2] == Pi[0])
    ok_all &= good; nall += 1
print("N=%d d=%d p=%d: %d pencils, cyclotomic-weight identity and psi-normalisation hold for all: %s" % (N, d, p, nall, ok_all))
