"""Exact checks of Lemma 1 (Case I/II, cyclotomic cross ratio), Lemma 2 (nu_+ / theta),
and Lemma 3 (generic linear shadow: no forced linear relation at frequencies 2..d-1)."""
import argparse as _argparse

if __name__ == "__main__":
    _argparse.ArgumentParser(
        allow_abbrev=False,
        description="Exact checks of Lemmas 1-3 for transfer-norm pencils on mu_16.",
        epilog="Run without arguments from the directory containing char0_pencils16.json.",
    ).parse_args()

import json, random
from common import *
from invariants import nu_plus, theta_elt
n = 16; cyc = Cyc(n)
import sys as _sys
try:
    with open("char0_pencils16.json", encoding="utf-8") as _source:
        _raw = json.load(_source)
except (OSError, ValueError) as _error:
    _sys.exit(f"usage: verify_lemmas.py (run from the directory containing char0_pencils16.json: {_error})")
if not isinstance(_raw, dict) or not _raw or any(
        not isinstance(_v, list) or not _v for _v in _raw.values()):
    _sys.exit("usage: verify_lemmas.py (char0_pencils16.json must map each d to a non-empty list)")
char0 = {int(d): [tuple(tuple(S) for S in tr) for tr in v] for d, v in _raw.items()}
# ---- Lemma 1 and 2 on all characteristic-0 pencils of mu_16
for d, L in char0.items():
    cnt = {'I': 0, 'II': 0}
    for (A, B, C) in L:
        sA, sB, sC = sum(A) % n, sum(B) % n, sum(C) % n
        case = 'I' if len({sA, sB, sC}) == 3 else ('II' if len({sA, sB, sC}) == 1 else 'mixed')
        assert case != 'mixed'
        cnt[case] += 1
        ZA, ZB, ZC = (poly_from_roots_cyc(cyc, X) for X in (A, B, C))
        if case == 'I':
            # (Z_C - Z_B)(z^sA - z^sB) == (Z_A - Z_B)(z^sC - z^sB)  coefficientwise, exactly
            lhsf = cyc.sub(cyc.mono(sA), cyc.mono(sB)); rhsf = cyc.sub(cyc.mono(sC), cyc.mono(sB))
            for i in range(d + 1):
                l = cyc.mul(cyc.sub(ZC[i], ZB[i]), lhsf); r = cyc.mul(cyc.sub(ZA[i], ZB[i]), rhsf)
                assert l == r
        assert cyc.is_zero(nu_plus(cyc, A, B, C))
        if case == 'II':
            assert cyc.is_zero(theta_elt(cyc, A, B, C))
    print(f"char-0 pencils mu_16, d={d}: {len(L)} triples, case I {cnt['I']}, case II {cnt['II']}; "
          f"alpha = (1-z^u)/(1-z^v) exactly in case I; nu_+ = 0; theta = 0 in case II: OK")
# ---- Lemma 3: generic pencils F_c = F0 + c G (deg G = d-1) over a large prime field
P = (1 << 61) - 1
def psums(coeffs_low_to_high, J):
    # power sums of the roots of a monic poly via Newton, up to J
    d = len(coeffs_low_to_high) - 1
    e = [1] + [((-1) ** k) * coeffs_low_to_high[d - k] % P for k in range(1, d + 1)]
    pw = [d % P]
    for j in range(1, J + 1):
        s = 0
        for k in range(1, j):
            if k <= d:
                s += ((-1) ** (k - 1)) * e[k] * pw[j - k]
        if j <= d:
            s += ((-1) ** (j - 1)) * j * e[j]
        pw.append(s % P)
    return pw
random.seed(1)
for d in [4, 6, 9]:
    ranks = {}
    for j in range(1, d):
        vecs = []
        cs = [random.randrange(P) for _ in range(3)]
        F0c, Gc = random.randrange(1, P), random.randrange(1, P)   # fixed constant terms
        for trial in range(6):
            F0 = [F0c] + [random.randrange(P) for _ in range(d - 1)] + [1]
            G = [Gc] + [random.randrange(P) for _ in range(d - 2)] + [random.randrange(1, P), 0]  # deg d-1
            vec = []
            for c in cs:
                Fc = [(x + c * y) % P for x, y in zip(F0, G)]
                vec.append(psums(Fc, j)[j])
            vecs.append(vec)
        # rank over F_P of the vectors (rows) after removing the Lagrange-orthogonal part
        w = [pow((cs[0]-cs[1])*(cs[0]-cs[2]), P-2, P), pow((cs[1]-cs[0])*(cs[1]-cs[2]), P-2, P), pow((cs[2]-cs[0])*(cs[2]-cs[1]), P-2, P)]
        lag = [sum(wi * vi for wi, vi in zip(w, v)) % P for v in vecs]
        # rank of vecs
        M = [v[:] for v in vecs]; rk = 0; col = 0
        rows = len(M)
        for col in range(3):
            piv = next((r for r in range(rk, rows) if M[r][col] % P), None)
            if piv is None: continue
            M[rk], M[piv] = M[piv], M[rk]
            iv = pow(M[rk][col], P - 2, P)
            for r in range(rows):
                if r != rk and M[r][col]:
                    f = M[r][col] * iv % P
                    M[r] = [(a - f * b) % P for a, b in zip(M[r], M[rk])]
            rk += 1
        ranks[j] = (rk, all(x == 0 for x in lag))
    print(f"generic unramified pencils, d={d}: j -> (rank of span of (p_j(c_i))_i over varying F0,G with fixed constant terms, Lagrange relation holds?)", ranks)
