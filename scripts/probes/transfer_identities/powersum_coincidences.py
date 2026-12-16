"""Power-sum coincidences of accidental pencils (the raw material of norm descent).
For each pencil: J_XY = {1<=j<n : p_j(X) = p_j(Y)} for the three pairs, and
J_w = {j : p_j(C) = alpha p_j(A) + beta p_j(B)} (Lagrange-weighted relation of (I2)).
usage: python3 powersum_coincidences.py [--sol] N d p file
"""
import sys
from pencil_lib import gen_mu, locator_p, mask_to_set, is_prime
from verify_sol import prim_root, dependent

args = sys.argv[1:]
sol = bool(args) and args[0] == "--sol"
if sol:
    args = args[1:]
if len(args) != 4:
    sys.exit("usage: powersum_coincidences.py [--sol] N d p file")
if not all(x.isascii() and x.isdigit() for x in args[:3]):
    sys.exit("usage: powersum_coincidences.py [--sol] N d p file")
try:
    N, d, p = map(int, args[:3])
except ValueError:
    sys.exit("N, d and p must be integers")
if N < 2 or N & (N - 1):
    sys.exit("N must be a power of two >= 2")
if d < 1:
    sys.exit("d must be positive")
if p < 3 or p >= 2**64 or (p - 1) % N or not is_prime(p):
    sys.exit("p must be an odd prime below 2^64 with N dividing p - 1")
import os
if not os.path.isfile(args[3]):
    sys.exit(f"not a file: {args[3]}")
try:
    with open(args[3], encoding="utf-8") as f:
        lines = f.readlines()
except (OSError, UnicodeError) as error:
    sys.exit(f"cannot read input: {error}")
seen = set()
rows = []
for ln in lines:
    if ln.lstrip().startswith("#") or not ln.strip():
        continue
    parts = ln.split()
    if parts[0] == "SOL":
        parts = parts[1:]
    if len(parts) != 3:
        sys.exit(f"expected exactly three masks per line, got: {ln.strip()!r}")
    try:
        masks = tuple(int(x, 16) for x in parts)
    except ValueError:
        sys.exit(f"masks must be hexadecimal: {ln.strip()!r}")
    if any(m >> N for m in masks):
        sys.exit(f"mask has exponents outside [0, {N}): {ln.strip()!r}")
    if any(bin(m).count("1") != d for m in masks):
        sys.exit(f"each mask must have exactly d={d} exponents: {ln.strip()!r}")
    if len(set(masks)) != 3:
        sys.exit("expected three distinct masks")
    if tuple(sorted(masks)) in seen:
        continue
    seen.add(tuple(sorted(masks)))
    rows.append((parts, masks))
if not rows:
    sys.exit("expected at least one mask triple")
g = pow(prim_root(p), (p - 1) // N, p) if sol else gen_mu(N, p)
pts = [pow(g, i, p) for i in range(N)]
for parts, masks in rows:
    S = [mask_to_set(m, N) for m in masks]
    Z = [locator_p([pts[i] for i in s], p) for s in S]
    ok, beta = dependent(*Z, p)
    alpha = (1 - beta) % p
    ps = lambda s, j: sum(pow(pts[i], j, p) for i in s) % p
    P = [[ps(s, j) for j in range(N)] for s in S]
    J = {}
    for (a, b, nm) in ((0, 1, "AB"), (0, 2, "AC"), (1, 2, "BC")):
        J[nm] = [j for j in range(1, N) if P[a][j] == P[b][j]]
    J["w"] = [j for j in range(1, N) if (P[2][j] - alpha * P[0][j] - beta * P[1][j]) % p == 0]
    print(" ".join(parts[:3]), J)
