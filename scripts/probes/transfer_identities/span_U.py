"""dim U, U = span{Z_A(X), Z_B(X), Z_A(-X), Z_B(-X)} over F_p (the pencil and its antipodal image),
and the number of x in mu_n with x, -x in one fibre (roots of Omega on mu_n).
dim U = 2 <=> the pencil is preserved by x -> -x; dim U = 3 <=> some member of the pencil is even or odd.
usage: python3 span_U.py [--sol] N d p file
"""
import sys
from collections import Counter
from pencil_lib import gen_mu, is_prime, locator_p, mask_to_set
from verify_sol import prim_root

def rank_mod_p(rows, p):
    rows = [list(r) for r in rows]
    rk, col = 0, 0
    ncol = len(rows[0])
    for col in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] % p), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], p - 2, p)
        rows[rk] = [x * inv % p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] % p:
                f = rows[i][col]
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk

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
    sys.exit("usage: span_U.py [--sol] N d p file")
if not all(x.isascii() and x.isdigit() for x in args[:3]):
    sys.exit("usage: span_U.py [--sol] N d p file")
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
seen = set(); stats = Counter()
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
    ZA, ZB = (locator_p([pts[i] for i in s], p) for s in S[:2])
    neg = lambda P: [(c if k % 2 == 0 else -c) % p for k, c in enumerate(P)]
    r = rank_mod_p([ZA, ZB, neg(ZA), neg(ZB)], p)
    same = sum(1 for s in S for i in s if (i + N // 2) % N in s)
    stats[(r, same)] += 1
print("N=%d d=%d p=%d: (dim U, #{x: x,-x same fibre}) -> count %s" % (N, d, p, dict(stats)))
