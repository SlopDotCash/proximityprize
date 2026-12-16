"""For every pencil in the given raw files, compute the Galois stabiliser
T = {t odd : (tA,tB,tC) is an F_p-pencil}, the char-0 test, and antipodality pattern.
usage: python3 galois_stab_census.py N d p rawfile [rawfile2 ...]  (all with the same N,d,p)
       python3 galois_stab_census.py --sol N d p solfile   (mitm output; generator = prim-root power)
"""
import sys
from collections import Counter
from pencil_lib import gen_mu, is_prime, locator_p, mask_to_set, char0_pencil, antipodal
from verify_sol import prim_root, dependent

# Refuse missing, extra or invalid arguments instead of tracebacking
# (no argument died at args[0]; a bogus N/d/p died in int(); a missing
# or malformed census file died in open()/int(x, 16)) or reporting a
# verdict over zero pencils for an empty file.  Rules mirror the
# guarded sibling powersum_coincidences.py.
args = sys.argv[1:]
sol = bool(args) and args[0] == "--sol"
if sol:
    args = args[1:]
if len(args) < 4:
    sys.exit("usage: galois_stab_census.py [--sol] N d p file [file ...]")
if not all(x.isascii() and x.isdigit() for x in args[:3]):
    sys.exit("usage: galois_stab_census.py [--sol] N d p file [file ...]")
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
for _fn in args[3:]:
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
stats = Counter()
seen = set()
for fn in args[3:]:
    for ln in open(fn):
        if ln.startswith("#") or not ln.strip():
            continue
        parts = ln.split()
        if parts[0] == "SOL":
            parts = parts[1:4]
        masks = tuple(int(x, 16) for x in parts[:3])
        key = tuple(sorted(masks))
        if key in seen:
            continue
        seen.add(key)
        S = [mask_to_set(m, N) for m in masks]
        T = []
        for t in range(1, N, 2):
            Z = [locator_p([pts[(t * i) % N] for i in s], p) for s in S]
            if dependent(*Z, p)[0]:
                T.append(t)
        c0 = char0_pencil(N, *S)
        ap = sum(antipodal(m, N) for m in masks)
        stats[(c0, len(T), ap)] += 1
print("N=%d d=%d p=%d: (char0, |T|, #antipodal fibres) -> count:" % (N, d, p), dict(stats))
