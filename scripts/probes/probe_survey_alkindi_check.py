
import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

# Sanity check of the (reconstructed) Al Kindi list construction on a multiplicative subgroup.
# n = h*s, code dimension kappa = m*h, claim: some word has >= C(s-1, m+1)/s codewords at agreement kappa + 2h - 1.
import itertools
from math import comb
from collections import defaultdict

def polymul(a, b, p):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i+j] = (r[i+j] + x*y) % p
    return r
def polyeval(a, x, p):
    r = 0
    for c in reversed(a): r = (r*x + c) % p
    return r

def check(p, n, s, m):
    h = n // s
    g = next(g for g in range(2, p) if len({pow(g, i, p) for i in range(p-1)}) == p-1)
    w = pow(g, (p-1)//n, p)
    L = [pow(w, i, p) for i in range(n)]                    # subgroup of order n
    Q = sorted({pow(x, h, p) for x in L})                    # quotient subgroup of order s
    assert len(Q) == s
    y0 = Q[0]
    fiber = [x for x in L if pow(x, h, p) == y0]
    R = fiber[:h-1]
    ZR = [1]
    for r in R: ZR = polymul(ZR, [(-r) % p, 1], p)
    byprod = defaultdict(list)
    for S in itertools.combinations([y for y in Q if y != y0], m+1):
        P = 1
        for a in S: P = P*a % p
        byprod[P].append(S)
    P, fam = max(byprod.items(), key=lambda kv: len(kv[1]))
    kappa = m*h
    # centre: F(x) = (x^{mh} - (-1)^m P x^{-h}) * Z_R(x), as a function on L
    sign = (-1)**m % p
    def F(x): return (pow(x, m*h, p) - sign*P*pow(x, p-1-h, p)) % p * polyeval(ZR, x, p) % p
    Fv = [F(x) for x in L]
    words = set(); min_agree = n
    for S in fam:
        V = [1]
        for a in S: V = polymul(V, [(-a) % p, 1], p)        # V_S(y), degree m+1
        Wc = V[1:]                                           # W_S(y) = (V_S(y)-V_S(0))/y, degree m
        # g_S(x) = x^{mh} - W_S(x^h): polynomial in x of degree <= (m-1)h
        gS = [0]*(m*h+1)
        gS[m*h] = 1
        for j, c in enumerate(Wc): gS[j*h] = (gS[j*h] - c) % p
        assert gS[m*h] == 0
        cS = polymul(gS, ZR, p)
        while cS and cS[-1] == 0: cS.pop()
        assert len(cS) <= kappa, (len(cS), kappa)           # degree < kappa
        agree = sum(1 for x, fv in zip(L, Fv) if polyeval(cS, x, p) == fv)
        min_agree = min(min_agree, agree)
        words.add(tuple(cS))
    print(f"p={p} n={n} s={s} h={h} m={m}: kappa={kappa}, claimed agreement {kappa+2*h-1}, min agreement found {min_agree}, "
          f"#distinct codewords {len(words)}, bound C(s-1,m+1)/s = {comb(s-1,m+1)/s:.2f}")

check(17, 16, 8, 2)
check(17, 16, 8, 4)
check(97, 32, 16, 4)
check(97, 32, 8, 2)
check(193, 64, 16, 8)
check(257, 256, 16, 4)
