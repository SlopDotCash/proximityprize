#!/usr/bin/env python3
"""Characteristic-0 rebuild of every feasible k = 2 configuration (FEAS lines): read the pairwise agreement points
(exponents of zeta_16) mod p, solve the linear system (a_i - a_j) + zeta^m (b_i - b_j) = 0 over C for all served pairs
with c_1 = 0, c_2 = x - 1 (least squares), and check: residual ~ 0, codewords distinct, and every pairwise agreement
point of the complex solution equals the mod-p one (exact 16th root of unity or none)."""
import sys
if len(sys.argv) != 2:
    sys.exit("usage: char0_rebuild_k2.py FEASFILE")
from pgtools import Fld, P62

configs = []
try:
    with open(sys.argv[1], encoding="utf-8") as source:
        for line in source:
            if not line.startswith("FEAS"):
                continue
            try:
                header, pairs = line.split("|")
                tag, *ids = header.split()
                indices = [int(i) for i in ids]
                words = [tuple(int(t) for t in tok.split(":")) for tok in pairs.split()]
            except ValueError:
                sys.exit(f"malformed FEAS line: {line!r}")
            # k2_t5_census emits distinct words after the two anchors.
            # Rebuilding a different prime's data with P62 changes their
            # agreement sites, even when all tokens are valid integers.
            if (tag != "FEAS" or len(words) < 3
                    or len(indices) != len(words) - 2
                    or any(i < 0 for i in indices) or len(set(indices)) != len(indices)
                    or words[:2] != [(0, 0), (P62 - 1, 1)]
                    or any(len(word) != 2 or any(not 0 <= t < P62 for t in word)
                           for word in words)
                    or len(set(words)) != len(words)):
                sys.exit(f"malformed FEAS line (expected distinct P62 words): {line!r}")
            configs.append(words)
except (OSError, UnicodeError) as error:
    sys.exit(f"cannot read {sys.argv[1]}: {error}")
if not configs:
    sys.exit(f"{sys.argv[1]}: no FEAS configurations to rebuild")
import cmath
import numpy as np
from itertools import combinations
F = Fld(P62, 16); p = F.p
z = np.exp(2j * np.pi * np.arange(16) / 16)
def agr_p(cw, i, j):
    (ai, bi), (aj, bj) = cw[i], cw[j]
    if (bi - bj) % p == 0: return None
    x = (aj - ai) * F.inv(bi - bj) % p
    return F.idx.get(x)
ok = bad = 0
for cw in configs:
    L = len(cw)
    pat = {(i, j): agr_p(cw, i, j) for i, j in combinations(range(L), 2)}
    # unknowns: a_j, b_j for j = 2..L-1 (0-based), c_0 = (0,0), c_1 = (-1, 1)
    nun = 2 * (L - 2)
    rows, rhs = [], []
    fixed = {0: (0, 0), 1: (-1, 1)}
    for (i, j), m in pat.items():
        if m is None: continue
        row = np.zeros(nun, dtype=complex); c = 0j
        for idx, sgn in ((i, 1), (j, -1)):
            if idx in fixed:
                a, b = fixed[idx]; c -= sgn * (a + z[m] * b)
            else:
                q = idx - 2; row[2 * q] += sgn; row[2 * q + 1] += sgn * z[m]
        rows.append(row); rhs.append(c)
    A = np.array(rows); y = np.array(rhs)
    sol, *_ = np.linalg.lstsq(A, y, rcond=None)
    res = np.linalg.norm(A @ sol - y)
    C = [(0, 0), (-1, 1)] + [(sol[2 * q], sol[2 * q + 1]) for q in range(L - 2)]
    good = res < 1e-8 and np.linalg.matrix_rank(A, tol=1e-9) == nun
    for (i, j), m in pat.items():
        (ai, bi), (aj, bj) = C[i], C[j]
        if abs(bi - bj) < 1e-10:
            m0 = None
        else:
            x = -(ai - aj) / (bi - bj)
            mm = int(round(cmath.phase(x) * 16 / (2 * cmath.pi))) % 16
            m0 = mm if abs(x - z[mm]) < 1e-8 else None
        if m0 != m: good = False
    ok += good; bad += (not good)
print(f"{sys.argv[1]}: configurations passing numerical characteristic-0 rebuild: {ok}; failed: {bad}")
