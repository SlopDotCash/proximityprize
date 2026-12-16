#!/usr/bin/env python3
"""Randomised closure search for lists at agreement t = k + r on mu_s (heuristic lower bounds).

A family of agreement sets imposes linear conditions on the received word w (mod the code): for an
agreement set S (|S| = t) the r parity checks of RS_k restricted to S.  Greedy: repeatedly add the
compatible t-set whose conditions increase the rank least (ties broken at random); when the solution
space (mod the code) is one-dimensional, the list is the set of all t-sets whose conditions vanish
there.  The true list of the resulting word is then computed exactly.  Exact mod a 61-bit prime;
the best words are re-verified modulo P1 by the caller if needed.
"""

import sys as _sys

if __name__ == "__main__" and (len(_sys.argv) != 5):
    _sys.exit("usage: closure_search.py S K R TRIALS")
if __name__ == "__main__":
    try:
        _s, _k, _r, _trials = map(int, _sys.argv[1:5])
    except ValueError:
        _sys.exit("usage: closure_search.py S K R TRIALS")
    if _s < 2 or not 1 <= _k < _s or _r < 1 or _k + _r > _s or _trials < 1:
        _sys.exit("usage: closure_search.py S K R TRIALS")

import random, sys
from itertools import combinations
from smallq import Field, word_list_fast

P61 = 2305842979148922881

def parity_rows(F, S, k):
    """r = |S|-k rows: the dual-code vectors of RS_k restricted to S, as length-s vectors.
    Row j (j < r): coefficient at x in S is x^j / Z_S'(x)  (generalised RS dual)."""
    p = F.p
    t = len(S)
    rows = []
    xs = [F.pts[a] for a in S]
    dprime = []
    for i, x in enumerate(xs):
        d = 1
        for j, y in enumerate(xs):
            if i != j:
                d = d * (x - y) % p
        dprime.append(pow(d, p - 2, p))
    for j in range(t - k):
        row = [0] * F.s
        for i, a in enumerate(S):
            row[a] = pow(xs[i], j, p) * dprime[i] % p
        rows.append(row)
    return rows

class Basis:
    def __init__(self, p, n):
        self.p = p; self.n = n; self.rows = []; self.piv = []
    def reduce(self, v):
        p = self.p
        v = list(v)
        for r, c in zip(self.rows, self.piv):
            if v[c]:
                f = v[c]
                v = [(a - f * b) % p for a, b in zip(v, r)]
        return v
    def add(self, v):
        v = self.reduce(v)
        for c, x in enumerate(v):
            if x:
                inv = pow(x, self.p - 2, self.p)
                v = [a * inv % self.p for a in v]
                # eliminate from others
                newrows = []
                for r in self.rows:
                    if r[c]:
                        f = r[c]; r = [(a - f * b) % self.p for a, b in zip(r, v)]
                    newrows.append(r)
                self.rows = newrows + [v]; self.piv.append(c)
                return True
        return False
    def rank(self):
        return len(self.rows)

def kernel_vector(B, n, p, rng):
    """random vector in the right kernel of the row space (solutions w with all conditions)."""
    piv = set(B.piv)
    free = [c for c in range(n) if c not in piv]
    w = [0] * n
    for c in free:
        w[c] = rng.randrange(1, p)
    for r, c in zip(B.rows, B.piv):
        s = sum(r[j] * w[j] for j in range(n) if j != c) % p
        w[c] = (-s) % p
    return w

def search(s, k, r, trials, seed=1, p=P61, verbose=False):
    F = Field(p, s)
    t = k + r
    allS = list(combinations(range(s), t))
    rows_cache = {}
    rng = random.Random(seed)
    best = (0, None)
    for trial in range(trials):
        B = Basis(p, s)
        # the code itself: conditions vanish on RS_k, so the kernel always contains RS_k (dim k);
        # we need kernel dim >= k+1.  Max rank allowed = s - k - 1.
        members = []
        order = allS[:]
        rng.shuffle(order)
        while True:
            bestc, cands = None, []
            for S in order:
                if any(len(set(S) & set(T)) >= k for T in members):
                    continue
                if S not in rows_cache:
                    rows_cache[S] = parity_rows(F, S, k)
                # rank increase
                inc = 0
                tmp = Basis(p, s); tmp.rows = list(B.rows); tmp.piv = list(B.piv)
                for row in rows_cache[S]:
                    if tmp.add(row):
                        inc += 1
                if B.rank() + inc > s - k - 1:
                    continue
                if bestc is None or inc < bestc:
                    bestc, cands = inc, [S]
                elif inc == bestc:
                    cands.append(S)
                if bestc == 0 and len(cands) > 50:
                    break
            if not cands:
                break
            S = rng.choice(cands)
            for row in rows_cache[S]:
                B.add(row)
            members.append(S)
            if B.rank() == s - k - 1 and bestc and bestc > 0:
                pass
        w = kernel_vector(B, s, p, rng)
        L = word_list_fast(F, w, k, t)
        if len(L) > best[0]:
            best = (len(L), w, sorted(L.values(), key=sorted))
            if verbose:
                print(f"  trial {trial}: list {len(L)}  (greedy members {len(members)}, rank {B.rank()})"); sys.stdout.flush()
    return best

if __name__ == "__main__":
    s = int(sys.argv[1]); k = int(sys.argv[2]); r = int(sys.argv[3]); trials = int(sys.argv[4])
    best = search(s, k, r, trials, verbose=True)
    print(f"s={s} k={k} t={k+r}: best list found {best[0]}")
    for A in best[2]:
        print("   agreement set", sorted(A))
