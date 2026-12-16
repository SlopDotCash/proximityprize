#!/usr/bin/env python3
"""Joint signed-mode populations at several anchors in mu_4 = {1, i, -1, -i}.

Quotient mu_M = <zeta>, M = 2^s.  Reserved exponents: 0, M/4, M/2, 3M/4 (the subgroup mu_4).
Ordinary exponents: the M - 4 others.  For an anchor exponent a and an ordinary j, the value
1 - zeta^(j-a) is, by the distribution relation, the product of 1 - zeta^l over the odd l with
2^v l = j - a (v = 2-adic valuation of j - a).  Modulo roots of unity, 1 - zeta^l depends on the
leaf pair {l, -l}, and the leaf pairs are multiplicatively independent in characteristic 0.
So L_T(zeta^a) is fixed (up to a root of unity) by the leaf vector

    e_a(T)(l) = #{ j in T : l or -l lies in cover(j - a) },   cover(d) = {l odd : 2^v(d) l = d}.

This script
  * computes cover() directly and checks the block structure used by the dynamic program:
    the cover of an element of depth k (j = 2^(s-k) m) at every anchor in mu_4 is the subtree of
    one of the four grandchildren of the depth-(k-2) node containing m;
  * runs a dynamic program over the binary tree of leaf pairs that counts, for uniform targets
    c_a, the number of t-subsets with e_a(T) = c_a for every anchor a in a chosen subset A;
  * (small s) compares with brute-force enumeration.

Exact mode uses Python integers (polynomials in u truncated at degree t).
"""
import sys
from itertools import combinations, product
from functools import lru_cache
from math import comb, log2


def v2(x):
    v = 0
    while x % 2 == 0:
        x //= 2
        v += 1
    return v


def cover(M, d):
    d %= M
    assert d != 0
    v = v2(d)
    # odd l mod M with 2^v l = d mod M
    k = M >> v
    m = (d >> v) % k
    return [l for l in range(1, M, 2) if l % k == m]


def leaf_pair(M, l):
    l %= M
    return min(l, M - l)


def leaf_vector(M, T, a):
    e = {}
    for j in T:
        for l in cover(M, j - a):
            p = leaf_pair(M, l)
            e[p] = e.get(p, 0) + 1
    return tuple(sorted(e.items()))


def ordinary(M):
    res = {0, M // 4, M // 2, 3 * M // 4}
    return [j for j in range(M) if j not in res]


# ---------------------------------------------------------------- block structure
def node_of_leafpair(M, l, depth):
    """mirror-pair node at given depth containing leaf pair of l: class +-l mod 2^depth."""
    r = l % (1 << depth)
    return min(r, (1 << depth) - r)


def element_depth(M, j):
    s = M.bit_length() - 1
    return s - v2(j)


def check_blocks(M, anchors):
    """For each ordinary j (depth k >= 3), the covers at the anchors are subtrees rooted at
    depth-k mirror nodes, all below the depth-(k-2) mirror node of j's odd part."""
    s = M.bit_length() - 1
    for j in ordinary(M):
        k = element_depth(M, j)
        m = j >> (s - k)
        owner = node_of_leafpair(M, m, k - 2)
        for alpha in anchors:
            a = alpha * M // 4
            cov = cover(M, j - a)
            roots = {node_of_leafpair(M, l, k) for l in cov}
            assert len(roots) == 1, (j, a, roots)
            r = roots.pop()
            assert node_of_leafpair(M, r, k - 2) == owner, (j, a)
            # the cover is the whole subtree of r (both signs)
            pairs = {leaf_pair(M, l) for l in cov}
            sub = {leaf_pair(M, l) for l in range(1, M, 2)
                   if node_of_leafpair(M, l, k) == r}
            assert pairs == sub
    return True


def block_tables(M, anchors):
    """For every mirror node P of depth d (1 <= d <= s-2) list its owned elements and, for each
    owned element and anchor, the depth-(d+2) mirror node its cover is rooted at."""
    s = M.bit_length() - 1
    blocks = {}
    for j in ordinary(M):
        k = element_depth(M, j)
        m = j >> (s - k)
        owner = (k - 2, node_of_leafpair(M, m, k - 2))
        roots = []
        for alpha in anchors:
            a = alpha * M // 4
            cov = cover(M, j - a)
            roots.append(node_of_leafpair(M, cov[0], k))
        blocks.setdefault(owner, []).append((j, tuple(roots)))
    return blocks


def children(depth, r):
    """mirror children at depth+1 of the mirror node r (mod 2^depth, r <= 2^depth - r)."""
    mod = 1 << (depth + 1)
    out = set()
    for x in (r, r + (1 << depth)):
        x %= mod
        out.add(min(x, mod - x))
    if depth == 1:  # node 1 mod 2 has children {1, 3} mod 4 = one mirror pair
        return [1]
    return sorted(out)


# ---------------------------------------------------------------- exact DP
def padd(a, b, T):
    n = min(max(len(a), len(b)), T + 1)
    out = [0] * n
    for i in range(min(len(a), n)):
        out[i] += a[i]
    for i in range(min(len(b), n)):
        out[i] += b[i]
    return out


def pmul(a, b, T):
    if not a or not b:
        return []
    n = min(len(a) + len(b) - 1, T + 1)
    out = [0] * n
    for i, x in enumerate(a):
        if not x:
            continue
        for j in range(min(len(b), n - i)):
            y = b[j]
            if y:
                out[i + j] += x * y
    return out


def pshift(a, k, T):
    if not a or k > T:
        return []
    out = [0] * min(len(a) + k, T + 1)
    for i, x in enumerate(a):
        if i + k <= T:
            out[i + k] += x
    return out


def make_dp(M, anchors, t, target):
    """Generic DP.  State at mirror node (d, r): dict child-node -> resolved total vector
    (contributions of blocks at depth <= d-1).  Returns the count polynomial at the root."""
    s = M.bit_length() - 1
    blocks = block_tables(M, anchors)
    nA = len(anchors)

    def add(v, w):
        return tuple(x + y for x, y in zip(v, w))

    zero = (0,) * nA

    @lru_cache(None)
    def f(d, r, pend):
        # pend: tuple of (child_node, resolved_vector) for both children of (d, r)
        # (resolved totals for depth-(d+1) nodes from blocks of depth <= d-1)
        for _, vec in pend:
            if any(x > y for x, y in zip(vec, target)):
                return ()
        if d == s - 1:
            # children are leaves (depth s)
            return (1,) if all(vec == target for _, vec in pend) else ()
        owned = blocks.get((d, r), [])
        # each owned element contributes, at each anchor, +1 to the depth-(d+2) node root
        grand = []
        for ch in children(d, r):
            grand.extend(children(d + 1, ch))
        out = []
        for choice in product((0, 1), repeat=len(owned)):
            contrib = {g: [0] * nA for g in grand}
            size = 0
            for (j, roots), x in zip(owned, choice):
                if x:
                    size += 1
                    for ai, root in enumerate(roots):
                        contrib[root][ai] += 1
            poly = [1]
            ok = True
            pd = dict(pend)
            for ch in children(d, r):
                base = pd[ch]
                newp = tuple((g, add(base, tuple(contrib[g]))) for g in children(d + 1, ch))
                sub = f(d + 1, ch, newp)
                if not sub:
                    ok = False
                    break
                poly = pmul(poly, list(sub), t)
            if ok:
                out = padd(out, pshift(poly, size, t), t)
        return tuple(out)

    # depth-1 node: the single class 1 mod 2; its owned elements are the depth-3 elements
    owned = blocks.get((1, 1), [])
    total = []
    for choice in product((0, 1), repeat=len(owned)):
        contrib = {g: [0] * nA for g in children(2, 1)}
        size = 0
        for (j, roots), x in zip(owned, choice):
            if x:
                size += 1
                for ai, root in enumerate(roots):
                    contrib[root][ai] += 1
        pend = tuple((g, tuple(contrib[g])) for g in children(2, 1))
        sub = f(2, 1, pend)
        if sub:
            total = padd(total, pshift(list(sub), size, t), t)
    return total[t] if len(total) > t else 0


def brute_all(M, anchors, t):
    """Histogram of (uniform target) -> number of t-subsets, by enumeration."""
    from collections import Counter
    ords = ordinary(M)
    npairs = M // 4
    pidx = {p: i for i, p in enumerate(range(1, M // 2, 2))}
    covs = {}
    for j in ords:
        covs[j] = []
        for alpha in anchors:
            a = alpha * M // 4
            covs[j].append([pidx[leaf_pair(M, l)] for l in cover(M, j - a)])
    hist = Counter()
    for T in combinations(ords, t):
        vecs = [[0] * npairs for _ in anchors]
        for j in T:
            for ai in range(len(anchors)):
                for p in covs[j][ai]:
                    vecs[ai][p] += 1
        if all(len(set(v)) == 1 for v in vecs):
            hist[tuple(v[0] for v in vecs)] += 1
    return hist


if __name__ == "__main__":
    if len(sys.argv) < 2 or (sys.argv[1] == "check" and len(sys.argv) != 2) or (sys.argv[1] != "check" and not 4 <= len(sys.argv) <= 6):
        sys.exit("usage: mu4_anchor_dp.py check | S T ANCHORS [LO [HI]]")
    if sys.argv[1] == "check":
        for s in (4, 5, 6, 7):
            M = 1 << s
            check_blocks(M, (0, 1, 2, 3))
        print("block structure verified for M = 16..128")
        for s, t in ((4, 3), (4, 4), (4, 5), (4, 6), (5, 3), (5, 4), (5, 5), (5, 6)):
            M = 1 << s
            for anchors in ((0,), (0, 2), (0, 1), (0, 1, 2), (0, 1, 2, 3)):
                hist = brute_all(M, anchors, t)
                for c in range(0, 5):
                    tgt = (c,) * len(anchors)
                    a = make_dp(M, anchors, t, tgt)
                    b = hist.get(tgt, 0)
                    assert a == b, (M, anchors, t, tgt, a, b)
                print("ok", M, t, anchors, dict(hist), flush=True)
        print("dp == brute force on small cases")
    else:
        try:
            s = int(sys.argv[1])
            t = int(sys.argv[2])
            anchors = tuple(int(x) for x in sys.argv[3].split(','))
            lo = int(sys.argv[4]) if len(sys.argv) > 4 else 0
            hi = int(sys.argv[5]) if len(sys.argv) > 5 else 2 * s
        except ValueError:
            sys.exit("usage: mu4_anchor_dp.py check | S T ANCHORS [LO [HI]]")
        if s < 2 or t < 0 or t > (1 << s) - 4 or not anchors or len(set(anchors)) != len(anchors) or any(a not in (0, 1, 2, 3) for a in anchors) or lo < 0 or hi <= lo:
            sys.exit("usage: mu4_anchor_dp.py check | S T ANCHORS [LO [HI]]")
        M = 1 << s
        print(f"M={M} t={t} anchors(alpha)={anchors}: C(M-4,t)=2^{log2(comb(M - 4, t)):.2f}")
        best = (0, None)
        for c in range(lo, hi):
            tgt = (c,) * len(anchors)
            v = make_dp(M, anchors, t, tgt)
            if v:
                print(f"  c={c}: 2^{log2(v):.3f}", flush=True)
                best = max(best, (v, c))
        if best[0]:
            print("best", best[1], f"2^{log2(best[0]):.3f}", best[0])
