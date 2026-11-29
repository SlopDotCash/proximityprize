"""Power-sum coincidences of accidental pencils (the raw material of norm descent).
For each pencil: J_XY = {1<=j<n : p_j(X) = p_j(Y)} for the three pairs, and
J_w = {j : p_j(C) = alpha p_j(A) + beta p_j(B)} (Lagrange-weighted relation of (I2)).
usage: python3 powersum_coincidences.py [--sol] N d p file
"""
import sys
from pencil_lib import gen_mu, locator_p, mask_to_set
from verify_sol import prim_root, dependent

args = sys.argv[1:]
sol = args[0] == "--sol"
if sol:
    args = args[1:]
N, d, p = map(int, args[:3])
g = pow(prim_root(p), (p - 1) // N, p) if sol else gen_mu(N, p)
pts = [pow(g, i, p) for i in range(N)]
seen = set()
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
    ps = lambda s, j: sum(pow(pts[i], j, p) for i in s) % p
    P = [[ps(s, j) for j in range(N)] for s in S]
    J = {}
    for (a, b, nm) in ((0, 1, "AB"), (0, 2, "AC"), (1, 2, "BC")):
        J[nm] = [j for j in range(1, N) if P[a][j] == P[b][j]]
    J["w"] = [j for j in range(1, N) if (P[2][j] - alpha * P[0][j] - beta * P[1][j]) % p == 0]
    print(" ".join(parts[:3]), J)
