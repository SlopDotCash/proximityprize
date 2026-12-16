#!/usr/bin/env python3
"""Independent verification of the k2_five configurations (mu_16, k = 2, agreement 5).

For a choice tuple (c3, c4, c5) (pencil option -1 only) rebuild the five codewords c_1 = 0, c_2 = x - 1,
c_j determined by c_j(z^{x1}) = 0, c_j(z^{x2}) = z^{x2} - 1, over (a) F_p for two primes, (b) characteristic 0
(complex numbers, z = exp(2 pi i/16), with exact-root-of-unity detection), build a centre w by choosing one
agreement class per point so that every codeword reaches 5 agreements, and compute the EXACT list of w at
agreement >= 5 (all lines through >= 5 graph points: interpolate every pair of points)."""
import sys, cmath
from itertools import combinations
from pgtools import Fld, P62, P61

S = 16

def decode(c):
    x1, r = c // 15, c % 15
    x2 = r + 1 if r >= x1 else r
    return x1, x2

def codewords_mod(F, ch):
    p = F.p
    cw = [(0, 0), ((-1) % p, 1)]
    for c in ch:
        x1, x2 = decode(c)
        X1, X2 = F.pts[x1], F.pts[x2]
        b = (X2 - 1) * F.inv(X2 - X1) % p
        a = (-b * X1) % p
        cw.append((a, b))
    return cw

def best_w(F, cw, T=5):
    p = F.p
    L = len(cw)
    classes = []
    for x in F.pts:
        d = {}
        for i, (a, b) in enumerate(cw):
            d.setdefault((a + b * x) % p, []).append(i)
        classes.append(sorted(d.items(), key=lambda kv: -len(kv[1])))
    got = [0] * L
    choice = [None] * S
    def dfs(pos):
        deficit = sum(max(0, T - g) for g in got)
        if deficit == 0:
            return True
        if pos == S:
            return False
        if deficit > sum(len(classes[q][0][1]) for q in range(pos, S)):
            return False
        for val, mem in classes[pos]:
            for i in mem: got[i] += 1
            choice[pos] = val
            if dfs(pos + 1):
                return True
            for i in mem: got[i] -= 1
        return False
    ok = dfs(0)
    if not ok:
        return None
    w = [choice[j] if choice[j] is not None else 12345 for j in range(S)]
    return w

def exact_list_lines(F, w, T=5):
    p = F.p
    found = set()
    for i, j in combinations(range(S), 2):
        xi, xj = F.pts[i], F.pts[j]
        b = (w[j] - w[i]) * F.inv(xj - xi) % p
        a = (w[i] - b * xi) % p
        agr = sum(1 for m in range(S) if (a + b * F.pts[m]) % p == w[m])
        if agr >= T:
            found.add((a, b))
    return found

def char0_check(ch):
    z = [cmath.exp(2j * cmath.pi * m / S) for m in range(S)]
    cw = [(0, 0), (-1, 1)]
    for c in ch:
        x1, x2 = decode(c)
        X1, X2 = z[x1], z[x2]
        b = (X2 - 1) / (X2 - X1)
        a = -b * X1
        cw.append((a, b))
    # pairwise agreement points and whether they are 16th roots of unity
    res = {}
    for i, j in combinations(range(5), 2):
        (ai, bi), (aj, bj) = cw[i], cw[j]
        if abs(bi - bj) < 1e-12:
            res[(i, j)] = None
            continue
        x = -(ai - aj) / (bi - bj)
        m = round(cmath.phase(x) * S / (2 * cmath.pi)) % S
        res[(i, j)] = m if abs(x - z[m]) < 1e-9 else None
    return res

if __name__ == "__main__":
    if not 2 <= len(sys.argv) <= 3:
        sys.exit("usage: verify_k2_five.py CFGFILE [NMAX]")
    if not all(x.isascii() and x.isdigit() for x in sys.argv[2:]):
        sys.exit("usage: verify_k2_five.py CFGFILE [NMAX]")
    try:
        with open(sys.argv[1], encoding="utf-8") as source:
            lines = [line.split() for line in source if line.startswith("CFG")]
    except (OSError, UnicodeError) as error:
        sys.exit(f"cannot read {sys.argv[1]}: {error}")
    try:
        nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    except ValueError:
        sys.exit("NMAX must be an integer")
    if nmax < 1:
        sys.exit("NMAX must be positive: a non-positive value verifies nothing")
    if not lines:
        sys.exit(f"{sys.argv[1]}: no CFG configurations to verify")
    configs = []
    for tokens in lines[:nmax]:
        try:
            choices = tuple(int(tok) for tok in tokens[1:4])
        except ValueError:
            choices = ()
        # k2_five3 emits -1 for non-pencil choices. A zero
        # agreement index would duplicate one of the anchors.
        if (tokens[0] != "CFG" or tokens[4:] not in ([], ["-1"])
                or len(set(choices)) != 3
                or any(not 0 <= c < 240 or 0 in decode(c) for c in choices)):
            sys.exit(f"malformed or unsupported CFG line: {' '.join(tokens)!r}")
        configs.append(choices)
    hist = {}
    for ch in configs:
        sizes = []
        for p in (P62, P61):
            F = Fld(p, S)
            cw = codewords_mod(F, ch)
            w = best_w(F, cw)
            if w is None:
                sizes.append(None)
                continue
            Lst = exact_list_lines(F, w)
            sizes.append(len(Lst))
        c0 = char0_check(ch)
        inG = sum(1 for v in c0.values() if v is not None)
        pts_in_G = sorted(v for v in c0.values() if v is not None)
        print(f"choice {ch}: exact list sizes mod (p62, p61) = {sizes}; char-0 pairwise agreement points in mu_16: {inG}/10 {pts_in_G}")
        hist[tuple(sizes)] = hist.get(tuple(sizes), 0) + 1
    print("summary:", hist)
