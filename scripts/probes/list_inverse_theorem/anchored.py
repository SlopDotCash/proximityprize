#!/usr/bin/env python3
"""Anchored product families at h = 1 (quotient level):  start from the rational (1,1) centre
w0 = X^k + c/X whose list at agreement k+1 is the product class {S : |S| = k+1, prod S = c'}.
Change w0 at a set of anchor sites y to values v_y.  A member S gains 1 at y if y not in S and
c_S(y) = v_y, and loses 1 if y in S.  We greedily / exhaustively choose anchors and values to
maximise the number of S reaching agreement k+1+g, then verify with the exact list evaluator."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: anchored.py")

import os, sys
from itertools import combinations
from collections import Counter, defaultdict
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'structured_list_profile'))
from smallq import Field, P1, word_list_fast

def setup(s, k, p=P1):
    F = Field(p, s)
    t0 = k + 1
    classes = defaultdict(list)
    for S in combinations(range(s), t0):
        classes[sum(S) % s].append(S)
    return F, classes

def codeword_and_center(F, k, S):
    # rational centre for product class of S: w0 = (X^{k+1} + Z_S(0))/X ; codeword c_S = (X^{k+1}+Z_S(0) - Z_S)/X
    p = F.p
    Z = F.locator(S)
    c0 = Z[0]
    num = [(-x) % p for x in Z]
    num[0] = (num[0] + c0) % p
    num[k + 1] = (num[k + 1] + 1) % p
    assert num[0] == 0 and num[k + 1] == 0
    return num[1:k + 1], c0

def single_anchor_profile(s, k, p=P1, verbose=True):
    F, classes = setup(s, k, p)
    best = (0,)
    for r0, Ss in classes.items():
        vals = {}
        for S in Ss:
            c, c0 = codeword_and_center(F, k, S)
            vals[S] = [F.evalp(c, F.pts[y]) for y in range(s)]
        for y in range(s):
            cnt = Counter(vals[S][y] for S in Ss if y not in S)
            v, num = cnt.most_common(1)[0]
            if num > best[0]:
                best = (num, r0, y, v, len(Ss))
    if verbose:
        print(f"s={s} k={k}: best single anchor: {best[0]} members gain 1 (class r0={best[1]}, anchor y={best[2]}, class size {best[4]})")
    return F, classes, best

def greedy_multi_anchor(s, k, g, p=P1, tries=1):
    """choose anchors greedily to maximise #{S: gains - losses >= g}; returns best count and w"""
    F, classes = setup(s, k, p)
    overall = (0, None, None, None)
    for r0, Ss in classes.items():
        info = []
        c0 = None
        for S in Ss:
            c, c0 = codeword_and_center(F, k, S)
            info.append((set(S), [F.evalp(c, F.pts[y]) for y in range(s)]))
        # w0 values
        w0 = []
        for y in range(s):
            x = F.pts[y]
            w0.append((pow(x, k, p) + c0 * pow(x, p - 2, p)) % p)
        assign = {}  # y -> value
        def score(assign):
            n = 0
            for (Sset, vals) in info:
                sc = 0
                for y, v in assign.items():
                    if y in Sset:
                        sc -= 1
                    elif vals[y] == v:
                        sc += 1
                if sc >= g:
                    n += 1
            return n
        improved = True
        cur = score(assign)
        while improved:
            improved = False
            bestmove = (cur, None, None)
            for y in range(s):
                if y in assign:
                    continue
                cnt = Counter(vals[y] for (Sset, vals) in info if y not in Sset)
                for v, _ in cnt.most_common(6):
                    a2 = dict(assign); a2[y] = v
                    sc = score(a2)
                    if sc > bestmove[0]:
                        bestmove = (sc, y, v)
            if bestmove[1] is not None:
                assign[bestmove[1]] = bestmove[2]
                cur = bestmove[0]
                improved = True
        if cur > overall[0]:
            w = list(w0)
            for y, v in assign.items():
                w[y] = v
            overall = (cur, r0, dict(assign), w)
    return F, overall

if __name__ == "__main__":
    for (s, k) in [(8, 2), (8, 4), (16, 2), (16, 4), (16, 8)]:
        single_anchor_profile(s, k)
        for g in [1, 2]:
            F, ov = greedy_multi_anchor(s, k, g)
            if ov[1] is None:
                print(f"   greedy anchors for agreement k+1+{g}: no improving anchor set"); continue
            cnt, r0, assign, w = ov
            L = word_list_fast(F, w, k, k + 1 + g)
            print(f"   greedy anchors for agreement k+1+{g} = {k+1+g}: predicted {cnt}, exact list {len(L)}; anchors {sorted(assign)}")
            sys.stdout.flush()
