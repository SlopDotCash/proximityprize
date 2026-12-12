#!/usr/bin/env python3
"""Exploration: exact populations of one-anchor and two-anchor (+1, -1) signed modes.

Setting.  Quotient mu_M = <zeta>, M = 2^s, omega of order 2M with omega^2 = zeta,
iota = omega^(M/2).  For an exponent set T (subset of Z/M minus the reserved fibres) the
locator values at the anchors 1 = zeta^0 and -1 = zeta^(M/2) are, with W(z) = iota(1/z - z),

    L_T(1)  = iota^(-t) omega^(sum j)               prod_{j in T} W(omega^{pn(j)})
    L_T(-1) = iota^(-t) omega^(Mt/2 + sum j) (-1)^#{j<M/2}  prod_{j in T} W(omega^{pn(j+M/2)})

where pn(j) is the reciprocal pair {j, M-j}.  The W values satisfy reflection and doubling
exactly, so prod W is a function of the leaf vector e(T) (multiset of odd leaf pairs below the
chosen nodes).  The pair-node tree is the binary tree headed by {M/4, 3M/4}; the shift by M/2
maps every non-top pair-node to its sibling and fixes the top.

This script counts, for uniform leaf targets, the number of t-subsets with
  (one anchor)  e_0(T) = c0 on every leaf, or
  (two anchors) e_0(T) = c0 and e_{M/2}(T) = c1 on every leaf.
Counts are exact integers (Python big ints).  The label classes (sum j mod 2M, and the parity
of #{j < M/2}) are not split here; dividing by their number gives a pigeonhole lower bound.
"""
import sys
from math import comb, log2
from functools import lru_cache

W2 = (1, 2, 1)  # weights C(2, x) for x = 0, 1, 2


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
        if x == 0 or i > T:
            continue
        for j, y in enumerate(b):
            if i + j > T:
                break
            if y:
                out[i + j] += x * y
    return out


def shift(a, k, w, T):
    if not a or k > T:
        return []
    out = [0] * min(len(a) + k, T + 1)
    for i, x in enumerate(a):
        if i + k <= T:
            out[i + k] += w * x
    return out


def one_anchor(s, t, c, top_weights=W2):
    """Number of t-subsets of Z/2^s minus {0, M/2} with constant leaf vector c at anchor 1."""
    T = t
    levels = s - 2  # pair-node levels 0..s-2, top at s-2

    @lru_cache(None)
    def g(v, lam):
        # subtree of a level-v node whose path sum (including itself) is lam
        if lam > c:
            return ()
        if v == 0:
            return (1,) if lam == c else ()
        G = Gfun(v - 1, lam)
        return tuple(pmul(list(G), list(G), T))

    @lru_cache(None)
    def Gfun(v, lam):
        # a level-v node with parent path sum lam
        out = []
        for x in range(3):
            sub = g(v, lam + x)
            if sub:
                out = padd(out, shift(list(sub), x, W2[x], T), T)
        return tuple(out)

    out = []
    for x, w in enumerate(top_weights):
        if w == 0:
            continue
        sub = g(levels, x)
        if sub:
            out = padd(out, shift(list(sub), x, w, T), T)
    return out[t] if len(out) > t else 0


def two_anchor(s, t, c0, c1, top_weights=W2):
    """t-subsets with constant leaf vectors c0 at anchor 1 and c1 at anchor -1."""
    T = t
    levels = s - 2

    @lru_cache(None)
    def S(v, A, B):
        if A > c0 or B > c1:
            return ()
        if v == 0:
            return (1,) if (A == c0 and B == c1) else ()
        return F(v - 1, A, B)

    @lru_cache(None)
    def F(v, Ap, Bp):
        # sibling pair at level v, parent path sums (Ap, Bp)
        out = []
        for x in range(3):
            for y in range(3):
                l = S(v, Ap + x, Bp + y)
                if not l:
                    continue
                r = S(v, Ap + y, Bp + x)
                if not r:
                    continue
                prod_ = pmul(list(l), list(r), T)
                out = padd(out, shift(prod_, x + y, W2[x] * W2[y], T), T)
        return tuple(out)

    out = []
    for x, w in enumerate(top_weights):
        if w == 0:
            continue
        sub = F(levels - 1, x, x)
        if sub:
            out = padd(out, shift(list(sub), x, w, T), T)
    return out[t] if len(out) > t else 0


def report(name, val, classes):
    if val:
        print(f"  {name}: 2^{log2(val):.3f}  per class 2^{log2(val / classes):.3f}")
    else:
        print(f"  {name}: 0")


if __name__ == "__main__":
    # An unknown mode used to print the header and exit 0 having counted
    # nothing; extra arguments were dropped; t outside [0, M-2] crashed
    # in comb() after the header. Refuse all of those up front.
    if len(sys.argv) not in (4, 5) or sys.argv[1] not in ("one", "two") or (
            sys.argv[1] == "one" and len(sys.argv) != 4):
        sys.exit("usage: explore_modes.py {one|two} S T [WEIGHTS]")
    mode = sys.argv[1]
    try:
        s = int(sys.argv[2])
        t = int(sys.argv[3])
    except ValueError:
        sys.exit(f"S and T must be integers, got {sys.argv[2]!r} {sys.argv[3]!r}")
    if s < 2:
        sys.exit("S must be at least 2: mu_M needs the reserved fibres 0 and M/2")
    M = 2 ** s
    if not 0 <= t <= M - 2:
        sys.exit(f"T must be between 0 and M-2={M - 2}, got {t}")
    if mode == "two" and len(sys.argv) == 5:
        try:
            _tw = tuple(int(x) for x in sys.argv[4].split(','))
        except ValueError:
            sys.exit(f"WEIGHTS must be three integers, got {sys.argv[4]!r}")
        if len(_tw) != 3 or any(w < 0 for w in _tw) or not any(_tw):
            sys.exit("WEIGHTS must be three non-negative integers, not all zero")
    print(f"M={M} t={t}: all subsets avoiding 0, M/2: 2^{log2(comb(M - 2, t)):.3f}")
    if mode == "one":
        best = (0, None)
        for c in range(0, 2 * s):
            v = one_anchor(s, t, c)
            if v:
                report(f"c={c}", v, 2 * M)
                best = max(best, (v, c))
        if best[0]:
            print("best", best[1], f"2^{log2(best[0]):.3f}")
        else:
            print("best none 0")
    elif mode == "two":
        tw = W2 if len(sys.argv) <= 4 else _tw
        best = (0, None)
        for c0 in range(0, 2 * s):
            for c1 in range(0, 2 * s):
                v = two_anchor(s, t, c0, c1, tw)
                if v:
                    report(f"c0={c0} c1={c1}", v, 4 * M)
                    best = max(best, (v, (c0, c1)))
        if best[0]:
            print("best", best[1], f"2^{log2(best[0]):.3f}")
