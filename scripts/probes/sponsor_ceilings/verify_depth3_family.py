#!/usr/bin/env python3
"""Field check (F_12289) of the depth-3 flat family used for the full range p < 2^256.

Pair-node tree of mu_256 (pair-node of exponent j = {j, 256 - j}; children of {2a, -2a} are
{a, -a} and {128 - a, 128 + a}).  Lower blocks: the 8 depth-3 subtrees rooted at level 3
(exponents 8c, c odd < 16); every root-to-leaf path inside a block has multiplicity sum 4.
Upper blocks: the 2 depth-1 subtrees rooted at level 5 (exponents 32, 96); path sum 2.  The top
pair {64, 192} contributes 192 only.  Checks on random members:
  (1) L_T(1) / (omega^(sum j) (-iota)^|T|) is constant;
  (2) L_T(-1) / (omega^(sum j) (-1)^|T|) depends only on (sigma, d-vector), where sigma is the
      parity of #{j in T : j >= 128} and the d-vector lists, for each sibling block pair, all
      internal sibling differences (non-forced) of both blocks and the root difference.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import random

p = 12289
g = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) != 1 and pow(a, (p - 1) // 3, p) != 1)
omega = pow(g, (p - 1) // 512, p)
assert pow(omega, 256, p) == p - 1
zeta = omega * omega % p
iota = pow(omega, 128, p)


def children(a):
    """pair-node exponent a (rep) -> its two children reps."""
    assert a % 2 == 0
    h = a // 2
    return (h, (128 - h) % 256)


def subtree(root, depth):
    """list of levels, each a list of pair-node reps, of the depth-`depth` subtree."""
    levels = [[root]]
    for _ in range(depth):
        nxt = []
        for a in levels[-1]:
            nxt.extend(children(a))
        levels.append(nxt)
    return levels


def sample_block(root, depth, C):
    """random multiplicity assignment with every path sum C, plus orientations."""
    levels = subtree(root, depth)
    while True:
        mult = {}
        ok = True
        # assign top-down: root..level depth-1 random, bottom forced
        def rec(node, lvl, acc):
            nonlocal ok
            if lvl == depth:
                x = C - acc
                if not 0 <= x <= 2:
                    ok = False
                    return
                mult[node] = x
                return
            x = random.randrange(3)
            mult[node] = x
            for ch in children(node):
                rec(ch, lvl + 1, acc + x)
        rec(root, 0, 0)
        if ok:
            break
    chosen = []
    for node, x in mult.items():
        a, b = node % 256, (256 - node) % 256
        if x == 2:
            chosen += [a, b]
        elif x == 1:
            chosen.append(random.choice((a, b)))
    return chosen, mult, levels


lower_roots = [8 * c for c in range(1, 16, 2)]        # 8, 24, ..., 120 (reps of level-3 nodes)
upper_roots = [32, 96]
# sibling pairs: children of level-4 nodes {16m}: (8m, 128 - 8m)
lower_pairs = [(8 * c, 128 - 8 * c) for c in (1, 3, 5, 7)]
upper_pair = (32, 96)
assert sorted(sum(lower_pairs, ())) == sorted(lower_roots)


def internal_ds(mult, levels, depth):
    ds = []
    for lvl in range(depth - 1):     # parents whose children are not the bottom level
        for a in levels[lvl]:
            c1, c2 = children(a)
            ds.append(mult[c1] - mult[c2])
    return ds


def member():
    T = [192]
    info = {}
    for r in lower_roots:
        ch, mult, levels = sample_block(r, 3, 4)
        T += ch
        info[r] = (mult[r], internal_ds(mult, levels, 3))
    for r in upper_roots:
        ch, mult, levels = sample_block(r, 1, 2)
        T += ch
        info[r] = (mult[r], [])
    assert len(set(T)) == len(T)
    assert not set(T) & {0, 64, 128}
    return T, info


def dvec(info):
    out = []
    for a, b in lower_pairs + [upper_pair]:
        out.append(tuple(info[a][1]) + tuple(info[b][1]) + (info[a][0] - info[b][0],))
    return tuple(out)


def L(T, y):
    v = 1
    for j in T:
        v = v * (y - pow(zeta, j, p)) % p
    return v


random.seed(3)
base = None
seen = {}
for trial in range(3000):
    T, info = member()
    t = len(T)
    inv = pow(omega, (-sum(T)) % 512, p)
    v1 = L(T, 1) * inv % p * pow((-iota) % p, (-t) % 4, p) % p
    if base is None:
        base = v1
    assert v1 == base, "anchor 1"
    sigma = sum(1 for j in T if j >= 128) % 2
    v2 = L(T, p - 1) * inv % p * pow(p - 1, t % 2, p) % p
    key = (dvec(info), sigma)
    if key in seen:
        assert seen[key] == v2, "anchor -1"
    seen[key] = v2
print("anchor 1 constant on 3000 random members")
# targeted check: many members with one prescribed d-vector (multiplicities and orientations
# re-sampled), all must share the anchor -1 value within each sign class.
def block_with(root, xr, dc, dg1, dg2):
    """depth-3 block state with root multiplicity xr and internal differences; random choice of
    the free values, random orientations; None if impossible."""
    levels = subtree(root, 3)
    c1, c2 = children(root)
    g11, g12 = children(c1)
    g21, g22 = children(c2)
    opts = []
    for xc1 in range(3):
        xc2 = xc1 - dc
        if not 0 <= xc2 <= 2:
            continue
        for x11 in range(3):
            x12 = x11 - dg1
            if not 0 <= x12 <= 2:
                continue
            for x21 in range(3):
                x22 = x21 - dg2
                if not 0 <= x22 <= 2:
                    continue
                ok = all(0 <= 4 - xr - a - b <= 2 for a, b in ((xc1, x11), (xc1, x12), (xc2, x21), (xc2, x22)))
                if ok:
                    opts.append((xc1, xc2, x11, x12, x21, x22))
    if not opts:
        return None
    xc1, xc2, x11, x12, x21, x22 = random.choice(opts)
    mult = {root: xr, c1: xc1, c2: xc2, g11: x11, g12: x12, g21: x21, g22: x22}
    for gnode, gx, cx in ((g11, x11, xc1), (g12, x12, xc1), (g21, x21, xc2), (g22, x22, xc2)):
        for leaf in children(gnode):
            mult[leaf] = 4 - xr - cx - gx
    chosen = []
    for node, x in mult.items():
        a, b = node % 256, (256 - node) % 256
        if x == 2:
            chosen += [a, b]
        elif x == 1:
            chosen.append(random.choice((a, b)))
    return chosen

def upper_with(root, xr):
    c1, c2 = children(root)
    mult = {root: xr, c1: 2 - xr, c2: 2 - xr}
    chosen = []
    for node, x in mult.items():
        a, b = node % 256, (256 - node) % 256
        if x == 2:
            chosen += [a, b]
        elif x == 1:
            chosen.append(random.choice((a, b)))
    return chosen

checks = 0
random.seed(11)
for target in range(40):
    T0, info0 = member()
    key = dvec(info0)
    vals = {}
    for rep in range(25):
        T = [192]
        for (a, b), tup in zip(lower_pairs, key[:4]):
            dca, dg1a, dg2a, dcb, dg1b, dg2b, delta = tup
            while True:
                xa = random.randrange(3)
                xb = xa - delta
                if not 0 <= xb <= 2:
                    continue
                A = block_with(a, xa, dca, dg1a, dg2a)
                Bk = block_with(b, xb, dcb, dg1b, dg2b)
                if A is not None and Bk is not None:
                    break
            T += A + Bk
        (delta,) = key[4]
        while True:
            xa = random.randrange(3)
            xb = xa - delta
            if 0 <= xb <= 2:
                break
        T += upper_with(32, xa) + upper_with(96, xb)
        assert len(set(T)) == len(T)
        t = len(T)
        inv = pow(omega, (-sum(T)) % 512, p)
        sigma = sum(1 for j in T if j >= 128) % 2
        v2 = L(T, p - 1) * inv % p * pow(p - 1, t % 2, p) % p
        if sigma in vals:
            assert vals[sigma] == v2, "anchor -1 not determined by (d, sigma)"
            checks += 1
        vals[sigma] = v2
print("same-(d, sigma) comparisons passed:", checks)
