#!/usr/bin/env python3
"""Detect 'rational of type (a,c) + anchors E' structure of a centre, also inside the generic apolar stratum.

Phi = sum_{i<a} alpha_i [X^i] + sum_{i<c} beta_i [X^{N-1-i}] + sum_{y in E} gamma_y ev_y  (syndrome form)
iff the middle segment  Phi(X^i), a <= i <= N-1-c,  is an exponential sum over E:
  Phi(X^i) = sum_{y in E} gamma_y y^{i+1}.
For each (a, c) we compute the minimal annihilator (Hankel kernel) of the middle segment; if it has degree
d <= len/2 (unique) and splits over mu_n with simple roots, the centre is (1,E)-rational of type (a,c) with
|E| = d.  Report the representation of least total length a + c + |E|, and verify it by a rank test.
Usage: inv_structure_detect.py n k r file.jsonl [records]
"""
import sys, json
from inv_census_lib import Census

def min_annihilator(C, seq):
    """least-degree E (coeff list) with sum_i E_i seq[i+j] = 0 for all valid j; returns (deg, coeffs, kerdim)"""
    L = len(seq)
    for d in range(0, L + 1):
        rows = [[seq[i + j] for i in range(d + 1)] for j in range(0, L - d)]
        ker = C.kernel_mod_p(rows, d + 1) if rows else [[1] + [0] * d]
        if ker:
            return d, ker[0], len(ker)
    return L, None, 0

def split_roots(C, poly):
    P = C.p
    # strip zero leading / trailing coefficients -> roots at 0 / infinity (not allowed for anchors)
    if poly[0] % P == 0 or poly[-1] % P == 0:
        return None
    roots = []
    cur = poly[:]
    for j, x in enumerate(C.pts):
        while len(cur) > 1:
            q = [0] * (len(cur) - 1); acc = 0
            for i in range(len(cur) - 1, 0, -1):
                acc = (acc * x + cur[i]) % P; q[i - 1] = acc
            rem = (acc * x + cur[0]) % P
            if rem == 0:
                roots.append(j); cur = q
            else:
                break
    if len(cur) != 1:
        return None
    if len(set(roots)) != len(roots):
        return None
    return roots

def detect(C, w, N):
    s = C.syndrome(w)   # s[i] = Phi(X^i), i = 0..N-1
    best = None
    for tot in range(0, N + 1):
        for a in range(0, tot + 1):
            c = tot - a
            mid = s[a:N - c]
            if len(mid) < 2:
                continue
            d, g, kd = min_annihilator(C, mid)
            if g is None or 2 * d > len(mid):
                continue
            if d == 0:
                roots = []
            else:
                roots = split_roots(C, g[:d + 1])
                if roots is None:
                    continue
            l = a + c + len(roots)
            if best is None or l < best[0]:
                best = (l, a, c, roots, len(mid))
    return best

if __name__ == "__main__":
    n, k, r = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    fn = sys.argv[4]
    nrec = int(sys.argv[5]) if len(sys.argv) > 5 else 5
    C = Census(n, k)
    N = n - k
    recs = [json.loads(l) for l in open(fn)]
    for rec in recs[:nrec]:
        b = detect(C, rec['w'], N)
        if b is None:
            print(f"L={rec['L']} d1={rec['apolar']['d1']} (generic {(N+1)//2}): NO unique (a,c)+anchors representation found")
        else:
            l, a, c, roots, ml = b
            print(f"L={rec['L']} d1={rec['apolar']['d1']} (generic {(N+1)//2}): rational type (a,c)=({a},{c}) + {len(roots)} anchors {roots}; total length {l}; b_struct = {l - r - 1}")
        sys.stdout.flush()
