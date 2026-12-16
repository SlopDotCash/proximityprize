#!/usr/bin/env python3
"""For a census record: compute g_1 (minimal apolar generator) and test whether its roots are roots of
unity of order m (gcd(g_1, X^m - 1) over F_p for m <= M), and the degrees of its irreducible factors."""
import sys, json
from inv_census_lib import Census
p = 2013265921
def trim(a):
    while len(a) > 1 and a[-1] % p == 0: a.pop()
    return a
def pmod(a, b):
    a = a[:]; b = trim(b[:]); ib = pow(b[-1], p-2, p)
    while len(a) >= len(b) and any(x % p for x in a):
        a = trim(a)
        if len(a) < len(b): break
        f = a[-1] * ib % p; sh = len(a) - len(b)
        for i in range(len(b)): a[sh+i] = (a[sh+i] - f*b[i]) % p
        a = trim(a)
        if len(a) == 1 and a[0] == 0: break
    return trim(a)
def pmul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j] = (r[i+j] + x*y) % p
    return r
def pgcd(a, b):
    a, b = trim(a[:]), trim(b[:])
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, pmod(a, b)
    return a
def xpow_mod(m, g):
    res = [1]; base = [0, 1]
    while m:
        if m & 1: res = pmod(pmul(res, base), g)
        base = pmod(pmul(base, base), g); m >>= 1
    return res
def factor_degrees(g):
    # distinct-degree factorisation over F_p
    f = trim(g[:]); degs = []; i = 1
    h = [0, 1]
    while len(f) - 1 >= 2 * i:
        h = pmod(pmul(h, h), f) if False else None
        # X^{p^i} mod f
        h2 = xpow_mod(p**i, f)
        d = pgcd(f, (h2 + [0]*(2))[:max(len(h2),2)] if False else [ (h2[j] if j < len(h2) else 0) - (1 if j == 1 else 0) for j in range(max(len(h2), 2))])
        dd = len(d) - 1
        if dd > 0:
            degs.append((i, dd // i))
            # divide out
            q = f[:]
            # polynomial division f / d
            out = [0]*(len(f)-len(d)+1); r = f[:]; idn = pow(d[-1], p-2, p)
            for k in range(len(f)-len(d), -1, -1):
                c = r[k+len(d)-1] * idn % p; out[k] = c
                for j in range(len(d)): r[k+j] = (r[k+j] - c*d[j]) % p
            f = trim(out)
        i += 1
    if len(f) > 1: degs.append((len(f)-1, 1))
    return degs
if __name__ == "__main__":
    if not 5 <= len(sys.argv) <= 6:
        sys.exit("usage: inv_g1_torsion.py file.jsonl n k r [records]")
    try:
        fn, n, k, r = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
        nrec = int(sys.argv[5]) if len(sys.argv) > 5 else 3
    except ValueError:
        sys.exit("usage: inv_g1_torsion.py file.jsonl n k r [records]")
    if n < 2 or not 1 <= k < n or r < 1 or k + r > n or nrec < 1:
        sys.exit("usage: inv_g1_torsion.py file.jsonl n k r [records]")
    try:
        with open(fn, encoding="utf-8") as _source:
            if not any(line.strip() for line in _source):
                sys.exit("usage: inv_g1_torsion.py file.jsonl n k r [records] (file contains no census records)")
    except OSError as _error:
        sys.exit(f"usage: inv_g1_torsion.py file.jsonl n k r [records] (cannot read {fn}: {_error})")
    C = Census(n, k)
    recs = [json.loads(l) for l in open(fn)]
    for rec in recs[:nrec]:
        w = rec['w']
        s = C.syndrome(w); N = len(s)
        for d in range(N+1):
            rows = [[s[i+j-1] for i in range(d+1)] for j in range(1, N-d+1)]
            ker = C.kernel_mod_p(rows, d+1) if rows else [[1]+[0]*d]
            if ker: g = ker[0]; break
        g = trim(g[:])
        while g[0] == 0: g = g[1:]
        hits = []
        for m in range(1, 4097):
            xm = xpow_mod(m, g)
            xm = [ (xm[j] if j < len(xm) else 0) - (1 if j == 0 else 0) for j in range(max(len(xm),1))]
            gg = pgcd(g, xm)
            if len(gg) > 1: hits.append((m, len(gg)-1))
        prim = [h for h in hits if all(h[0] % m2 or m2 == h[0] or hit2 < h[1] for (m2, hit2) in hits)]
        print(f"L={rec['L']} d1={len(g)-1 + (rec['apolar']['mult0'])} g1 factor degrees {factor_degrees(g)}; roots of unity among roots: max degree of gcd(g1, X^m-1) for m<=4096: {max([h[1] for h in hits]+[0])}, first hits {hits[:6]}")
