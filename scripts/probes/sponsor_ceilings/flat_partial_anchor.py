#!/usr/bin/env python3
"""Rate 1/2, level 256: flat depth-2 block family with a partial anchor at -1.

Family.  Reserved exponents 0 (anchor 1), 128 (anchor -1), 64 (common roots).  The top pair
{64, 192} contributes exactly 192.  The 18 pair-node blocks of depth 2 (16 rooted at level 2,
2 rooted at level 5) each take a state in which every root-to-bottom path sums to 3, so the leaf
vector at the anchor 1 is the constant 1 + 3 + 3 = 7 and |T| = 1 + (sum of block sizes) = 129.

Anchor -1.  Its leaf vector is fixed by the sibling differences d.  Inside a depth-2 block the
two children may differ (the grandchildren are then forced), and the roots of the two blocks
under one level-3 (resp. level-6) node may differ.  Blocks are therefore grouped in 9 sibling
pairs; Q(u, z) is the generating function of a block pair (u = size, z = cost of its three
d-values, cost(+-1) = 1, cost(+-2) = 2).  N(D_m) = sum_{c <= m} [u^128 z^c] Q^9 exactly.

Slots.  Each d-field and each parity of #{j < 128} gives one locator value at -1 inside a label
class r = sum j mod 512 (only even r occur), so K = 2 |D_m| and the gain is g = floor(2^22/K).
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: flat_partial_anchor.py")
from math import log2
from itertools import product

W2 = (1, 2, 1)
H = 2 ** 22
SIZE = 128   # block part of |T| (the top contributes 1)
MMAX = 10


def block_states():
    """depth-2 block: root p, children c1, c2, grandchildren (g11, g12), (g21, g22).
    Every path p + c + g = 3.  Returns list of (size, weight, d_children, x_root)."""
    out = []
    for xp in range(3):
        for xc1 in range(3):
            g1 = 3 - xp - xc1
            if not 0 <= g1 <= 2:
                continue
            for xc2 in range(3):
                g2 = 3 - xp - xc2
                if not 0 <= g2 <= 2:
                    continue
                size = xp + xc1 + xc2 + 2 * g1 + 2 * g2
                w = W2[xp] * W2[xc1] * W2[xc2] * W2[g1] ** 2 * W2[g2] ** 2
                out.append((size, w, xc1 - xc2, xp))
    return out


def pair_poly():
    """block pair: dict (cost, size) -> weight."""
    st = block_states()
    out = {}
    for (s1, w1, d1, r1), (s2, w2, d2, r2) in product(st, st):
        c = abs(d1) + abs(d2) + abs(r1 - r2)
        key = (c, s1 + s2)
        out[key] = out.get(key, 0) + w1 * w2
    return out


def mul(a, b):
    out = {}
    for (ca, sa), xa in a.items():
        for (cb, sb), xb in b.items():
            c, s = ca + cb, sa + sb
            if c <= MMAX and s <= SIZE:
                out[(c, s)] = out.get((c, s), 0) + xa * xb
    return out


def field_count(pairs, m):
    poly = [1]
    for _ in range(pairs):
        new = [0] * (len(poly) + 2)
        for i, c in enumerate(poly):
            new[i] += c
            new[i + 1] += 2 * c
            new[i + 2] += 2 * c
        poly = new
    return sum(poly[: m + 1])


if __name__ == "__main__":
    st = block_states()
    print("block states:", len(st), " block polynomial:",
          {s: sum(w for (ss, w, _, _) in st if ss == s) for s in sorted({x[0] for x in st})})
    Q = pair_poly()
    tot = {(0, 0): 1}
    for _ in range(9):
        tot = mul(tot, Q)
    # full family size (all costs): recompute without cost truncation
    full_q = {}
    for (c, s), w in Q.items():
        full_q[s] = full_q.get(s, 0) + w
    fp = [1]
    for _ in range(9):
        new = {}
        for i, x in enumerate(fp):
            if not x:
                continue
            for s, w in full_q.items():
                if i + s <= SIZE:
                    new[i + s] = new.get(i + s, 0) + x * w
        fp = [new.get(i, 0) for i in range(SIZE + 1)]
    full = fp[SIZE]
    print(f"flat family size: {full}  2^{log2(full):.4f}")
    need_list = 256 * (2 ** 128 - 1)
    need_mca = 256 * (2 ** 128 + 2 ** 125)
    cum = 0
    for m in range(MMAX + 1):
        cum += tot.get((m, SIZE), 0)
        nd = field_count(27, m)
        K = 2 * nd
        g = H // K
        print(f"m={m:2d} N=2^{log2(cum):.4f} list={'OK' if cum > need_list else '--'} "
              f"mca={'OK' if cum > need_mca else '--'} |D|<={nd} K={K} g={g}")
