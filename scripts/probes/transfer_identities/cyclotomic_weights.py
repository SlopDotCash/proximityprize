"""Check: for a split pencil Z_C = alpha Z_A + beta Z_B (monic), evaluating at X=0 gives
Pi(C) = alpha Pi(A) + beta Pi(B) (Pi = product of the fibre), so if Pi(A) != Pi(B):
alpha = (Pi C - Pi B)/(Pi A - Pi B), beta = (Pi A - Pi C)/(Pi A - Pi B): the pencil coefficients and
the cross-ratio lambda = -beta/alpha are ratios of differences of n-th roots of unity, and the three
products are either pairwise distinct or all equal.  Also checks the normalised map
psi = (Pi B Z_A - Pi A Z_B)/(Z_A - Z_B): psi(0)=0, psi(inf)=inf, psi = Pi S on each full fibre S.
usage: python3 cyclotomic_weights.py [--sol] N d p file
"""
import sys
from pencil_lib import gen_mu, is_prime, locator_p, mask_to_set
from verify_sol import prim_root, dependent
from verify_identities import peval

# Refuse missing, extra or invalid arguments instead of tracebacking
# (no argument died at args[0]; a bogus N/d/p died in int(); a missing
# or malformed census file died in open()/int(x, 16)) or reporting a
# verdict over zero pencils for an empty file.  Rules mirror the
# guarded sibling powersum_coincidences.py.
args = sys.argv[1:]
sol = bool(args) and args[0] == "--sol"
if sol:
    args = args[1:]
if len(args) != 4:
    sys.exit("usage: cyclotomic_weights.py [--sol] N d p file")
if not all(x.isascii() and x.isdigit() for x in args[:3]):
    sys.exit("usage: cyclotomic_weights.py [--sol] N d p file")
try:
    N, d, p = map(int, args[:3])
except ValueError:
    sys.exit("N, d and p must be integers")
if N < 2 or N & (N - 1):
    sys.exit("N must be a power of two >= 2")
if d < 1 or 3 * d > N:
    sys.exit("d must satisfy 1 <= 3d <= N: three disjoint fibres cannot fit otherwise")
if p < 3 or p >= 2**64 or (p - 1) % N or not is_prime(p):
    sys.exit("p must be an odd prime below 2^64 with N dividing p - 1")
for _fn in args[3:4]:
    try:
        with open(_fn, encoding="utf-8") as _source:
            _lines = _source.readlines()
    except (OSError, UnicodeError) as _error:
        sys.exit(f"cannot read {_fn}: {_error}")
    _count = 0
    for _ln in _lines:
        if _ln.startswith("#") or not _ln.strip():
            continue
        _parts = _ln.split()
        if _parts[0] == "SOL":
            _parts = _parts[1:]
        try:
            _masks = tuple(int(_x, 16) for _x in _parts)
        except ValueError:
            sys.exit(f"{_fn}: malformed census line: {_ln.strip()!r}")
        if (len(_masks) != 3
                or any(_m < 0 or _m.bit_length() > N or _m.bit_count() != d
                       for _m in _masks)
                or _masks[0] & _masks[1] or _masks[0] & _masks[2]
                or _masks[1] & _masks[2]):
            sys.exit(f"{_fn}: masks must be three disjoint d-subsets of mu_N: {_ln.strip()!r}")
        _count += 1
    if not _count:
        sys.exit(f"{_fn}: no census lines to check")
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
