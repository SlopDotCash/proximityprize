"""(d) Four full fibres and partial fibres at n = 16.
For every split pencil (A,B,C) (char-0 and accidental, all scanned primes) compute the
partition of the holes by the value of phi = Z_A/Z_B; a 4th full fibre = a hole class of size d.
For four-fibre pencils check the r = 4 Lagrange relations (I2): sum_i w_i p_j(A_i) = 0 for j < 3 e_inf,
with weights w_i = 1/prod_{l != i}(tau_i - tau_l), tau_i = prod(A_i) (Case I normalisation)."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: fourfibre16.py")

import json
from collections import Counter
from common import *
n = 16
def phi_classes(p, g, A, B, C):
    pts = [pow(g, e, p) for e in range(n)]
    ZA = poly_from_roots_p([pts[a] for a in A], p); ZB = poly_from_roots_p([pts[b] for b in B], p)
    def ev(P, x):
        r = 0
        for c in reversed(P): r = (r * x + c) % p
        return r
    used = set(A) | set(B) | set(C)
    vals = {}
    for h in range(n):
        if h in used: continue
        a, b = ev(ZA, pts[h]), ev(ZB, pts[h])
        v = 'inf' if b == 0 else a * pow(b, p - 2, p) % p
        vals.setdefault(v, []).append(h)
    return vals
def psum(p, g, S, j):
    return sum(pow(g, (j * s) % n, p) for s in S) % p
try:
    with open('scan16_a.json', encoding="utf-8") as _source:
        _scan_a = json.load(_source)
    with open('scan16_b.json', encoding="utf-8") as _source:
        _scan_b = json.load(_source)
    with open("char0_pencils16.json", encoding="utf-8") as _source:
        _raw = json.load(_source)
except (OSError, ValueError) as _error:
    _sys.exit(f"usage: fourfibre16.py (run from the directory containing scan16_a.json, scan16_b.json and char0_pencils16.json: {_error})")
if (not isinstance(_scan_a, list) or not isinstance(_scan_b, list) or not (_scan_a or _scan_b)
        or not isinstance(_raw, dict)
        or not isinstance(_raw.get("4"), list) or not _raw["4"]):
    _sys.exit("usage: fourfibre16.py (scan fixtures must be lists with rows and char0_pencils16.json must map d=4 to a non-empty list)")
rows = _scan_a + _scan_b
char0 = {int(d): [tuple(tuple(S) for S in tr) for tr in v] for d, v in _raw.items()}
P = 618970019642690137449562817  # the char-0 reference prime
gP = element_of_order(n, P)
def report(tag, p, g, d, triples):
    part = Counter(); four = []
    for (A, B, C) in triples:
        vals = phi_classes(p, g, A, B, C)
        sizes = tuple(sorted((len(v) for v in vals.values()), reverse=True))
        part[sizes] += 1
        for v, hs in vals.items():
            if len(hs) == d:
                four.append((A, B, C, tuple(hs)))
    print(f"{tag} d={d}: hole-class size profiles {dict(part)}; four-full-fibre configurations: {len(four)}")
    return four
four0 = report("char0 (p~2^89)", P, gP, 4, char0[4])
# Lagrange check for the char-0 four-fibre pencils
for (A, B, C, D) in four0[:200]:
    fibres = [A, B, C, D]
    taus = [pow(gP, sum(X) % n, P) for X in fibres]
    if len(set(taus)) < 4:
        continue
    w = []
    for i in range(4):
        den = 1
        for l in range(4):
            if l != i: den = den * (taus[i] - taus[l]) % P
        w.append(pow(den, P - 2, P))
    ok = [j for j in range(0, 16) if sum(wi * psum(P, gP, X, j) for wi, X in zip(w, fibres)) % P == 0]
    print("  four-fibre char-0", fibres, "Lagrange-vanishing frequencies:", ok)
    break
for r in rows:
    if r['d'] == 4 and r['acc_classes']:
        trip = [tuple(tuple(S) for S in c) for c in r['acc_classes']]
        report(f"accidental p={r['p']}", r['p'], r['g'], 4, trip)
    if r['d'] == 3 and r['acc_classes']:
        trip = [tuple(tuple(S) for S in c) for c in r['acc_classes']]
        report(f"accidental p={r['p']}", r['p'], r['g'], 3, trip)
