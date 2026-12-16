#!/usr/bin/env python3
"""Re-realise a list configuration over a large prime.
Input: jsonl from inv_census_run.py.  For a record with agreement sets A_1..A_L (index sets in mu_n,
indices relative to a primitive root), solve the linear system  w|_{A_i} in RS[A_i, k]  over F_Q for a
large prime Q (= 1 mod n), with the SAME index convention (z_Q^j, z_Q a primitive n-th root mod Q).
Note: the choice of primitive root is a Galois choice; the agreement-set combinatorics is only
meaningful up to the automorphism j -> a j (a odd), so we try all odd a.  Pick a random solution w,
recompute its exact list over F_Q, and report whether the configuration (with >= L members) survives.
Usage: inv_census_verify.py file.jsonl n k r [records]
"""
import sys, json, random
from itertools import combinations
from inv_lib import find_prime

def kernel(rows, ncols, Q):
    A = [list(r) for r in rows]
    piv = []
    rr = 0
    for c in range(ncols):
        pv = None
        for i in range(rr, len(A)):
            if A[i][c] % Q:
                pv = i
                break
        if pv is None:
            continue
        A[rr], A[pv] = A[pv], A[rr]
        iv = pow(A[rr][c], Q - 2, Q)
        A[rr] = [a * iv % Q for a in A[rr]]
        for i in range(len(A)):
            if i != rr and A[i][c] % Q:
                f = A[i][c]
                A[i] = [(a - f * b) % Q for a, b in zip(A[i], A[rr])]
        piv.append(c)
        rr += 1
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for f in free:
        v = [0] * ncols
        v[f] = 1
        for i, c in enumerate(piv):
            v[c] = (-A[i][f]) % Q
        basis.append(v)
    return basis

def exact_list(pts, w, k, t, Q):
    n = len(pts)
    found = {}
    for K in combinations(range(n), k):
        # interpolate on K, evaluate everywhere
        vals = []
        for x in range(n):
            s = 0
            for a in K:
                num, den = 1, 1
                for b in K:
                    if b != a:
                        num = num * (pts[x] - pts[b]) % Q
                        den = den * (pts[a] - pts[b]) % Q
                s = (s + w[a] * num * pow(den, Q - 2, Q)) % Q
            vals.append(s)
        key = tuple(vals)
        if key in found:
            continue
        agr = tuple(x for x in range(n) if vals[x] == w[x] % Q)
        found[key] = agr
    return [a for a in found.values() if len(a) >= t]

def realise(sets, n, k, t, Q, rng, target=None):
    g = 2
    while True:
        z = pow(g, (Q - 1) // n, Q)
        if pow(z, n // 2, Q) != 1:
            break
        g += 1
    best = None
    for a in range(1, n, 2):
        za = pow(z, a, Q)
        pts = [pow(za, j, Q) for j in range(n)]
        rows = []
        for A in sets:
            # dual of RS[A, k]: vectors (lambda_x x^i), i < |A|-k, lambda_x = 1/prod_{y in A, y != x}(x - y)
            lam = {}
            for x in A:
                d = 1
                for y in A:
                    if y != x:
                        d = d * (pts[x] - pts[y]) % Q
                lam[x] = pow(d, Q - 2, Q)
            for i in range(len(A) - k):
                row = [0] * n
                for x in A:
                    row[x] = lam[x] * pow(pts[x], i, Q) % Q
                rows.append(row)
        ker = kernel(rows, n, Q)
        dim = len(ker)
        if dim <= k:
            continue
        # random solution
        w = [0] * n
        for v in ker:
            c = rng.randrange(Q)
            w = [(wi + c * vi) % Q for wi, vi in zip(w, v)]
        lst = exact_list(pts, w, k, t, Q)
        res = (len(lst), dim, a)
        if best is None or res[0] > best[0]:
            best = res
        if target is not None and res[0] >= target:
            break
    return best

if __name__ == "__main__":
    if not 5 <= len(sys.argv) <= 6:
        sys.exit("usage: inv_census_verify.py file.jsonl n k r [records]")
    try:
        fn, n, k, r = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
        nrec = int(sys.argv[5]) if len(sys.argv) > 5 else 3
    except ValueError:
        sys.exit("usage: inv_census_verify.py file.jsonl n k r [records]")
    if n < 2 or not 1 <= k < n or r < 1 or k + r > n or nrec < 1:
        sys.exit("usage: inv_census_verify.py file.jsonl n k r [records]")
    try:
        with open(fn, encoding="utf-8") as _source:
            if not any(line.strip() for line in _source):
                sys.exit("usage: inv_census_verify.py file.jsonl n k r [records] (file contains no census records)")
    except OSError as _error:
        sys.exit(f"usage: inv_census_verify.py file.jsonl n k r [records] (cannot read {fn}: {_error})")
    t = k + r
    rng = random.Random(5)
    Q61 = find_prime(61, 1024)
    Q1 = (1 << 30) * ((1 << 128) + 192) + 1
    with open(fn) as f:
        recs = [json.loads(l) for l in f]
    for rec in recs[:nrec]:
        sets = [tuple(A) for A in rec['agreement_sets']]
        out = {}
        for name, Q in (("Q61", Q61), ("P1", Q1)):
            out[name] = realise(sets, n, k, t, Q, rng, target=rec['L'])
        print(f"L={rec['L']} label={rec['label']} apolar(d1={rec['apolar']['d1']}, b={rec['apolar']['b']}, Gsplit={rec['apolar']['G_split']}) "
              f"-> realised over Q61: (list, kernel dim, Galois a) = {out['Q61']}; over P1: {out['P1']}", flush=True)
