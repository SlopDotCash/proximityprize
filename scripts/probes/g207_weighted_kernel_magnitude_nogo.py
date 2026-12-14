"""
Verify the exact integer inequalities for G207 magnitude no-go and print the exact
constants to embed in Lean. Also re-verify A_r via the identity and independent recompute.

Certificate guards go through `require`, not bare `assert`: `assert`
statements are compiled out by `python -O` / `-OO`, so a broken cell would
otherwise print wrong constants with exit 0. The headline inequalities and
injectivity flags are likewise required, not merely printed.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import math
from fractions import Fraction

def require(condition, detail):
    """Certificate checks must survive python -O and PYTHONOPTIMIZE."""
    if not condition:
        raise AssertionError(detail)

def factor(n):
    out = []; d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out

def primitive_root(p):
    fs = factor(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fs):
            return g
    raise ValueError(p)

def subgroup(p, n):
    z = pow(primitive_root(p), (p - 1) // n, p)
    G = []; x = 1
    for _ in range(n):
        G.append(x); x = x * z % p
    require(x == 1 and len(set(G)) == n, (p, n, x, len(set(G))))
    return G

def subset_hist(G, p, R):
    dp = [[0] * p for _ in range(R + 1)]
    dp[0][0] = 1
    used = 0
    for x in G:
        used += 1
        for k in range(min(R, used), 0, -1):
            prev = dp[k - 1]; cur = dp[k]
            for t in range(p):
                v = prev[t]
                if v:
                    cur[(t + x) % p] += v
    for k in range(R + 1):
        require(sum(dp[k]) == math.comb(len(G), k), (k, sum(dp[k])))
    return dp

def circ_corr(a, b, p):
    c = [0] * p
    for s in range(p):
        av = a[s]
        if av:
            for u in range(p):
                bv = b[u]
                if bv:
                    c[(s - u) % p] += av * bv
    require(sum(c) == sum(a) * sum(b), (sum(c), sum(a), sum(b)))
    return c

def cell(p, n, rs=(5, 6)):
    G = subgroup(p, n)
    require(2 not in G, f"degenerate cell p={p}, n={n}: 2 in G")
    img = [pow((2 - u) % p, n, p) for u in G]
    inj = (len(set(img)) == n)
    W = [0] * p
    for y in G:
        for z in G:
            W[(2 * y - z) % p] += 1
    dp = subset_hist(G, p, max(rs))
    QW = sum((p * W[t] - n * n) ** 2 for t in range(p))
    out = {}
    for r in rs:
        R = circ_corr(dp[r], dp[r - 1], p)
        Cr = math.comb(n, r) * math.comb(n, r - 1)
        C12 = sum(W[t] * R[t] for t in range(p))
        A = p * C12 - n * n * Cr
        # Centering: R has total mass Cr, so the mean of p*R[t] over the p
        # residues is Cr (NOT n^2*Cr).  An earlier revision centered at n^2*Cr,
        # which inflates QR by exactly p*((n^2-1)*Cr)^2 (audit finding L102).
        require(sum(R) == Cr, (p, r, sum(R), Cr))
        cen = [p * R[t] - Cr for t in range(p)]
        require(sum(cen) == 0, (p, r, sum(cen)))
        QR = sum(c * c for c in cen)
        # Independent variance identity: QR = p^3*sum R^2 - p^2*Cr^2 ... scaled:
        # sum (pR-Cr)^2 = p^2*sum R^2 - 2p*Cr*Cr + p*Cr^2 = p^2*sum R^2 - p*Cr^2.
        require(QR == p * p * sum(x * x for x in R) - p * Cr * Cr, (p, r, QR))
        # The W side is centered at n^2 = mean of p*W[t] (total mass n^2).
        require(sum(W) == n * n, (p, sum(W), n))
        # Covariance identity: A = sum_t (pW-n^2)(pR-Cr) / p.
        cov = sum((p * W[t] - n * n) * cen[t] for t in range(p))
        require(cov == p * A, (p, r, cov, A))
        out[r] = (A, QW, QR)
    return inj, out

n = 8
# chosen witnesses:
#  I1=449 (inj), N1=41 (noninj): M5(I1) > M5(N1)   -> suppression refuted
#  I2=113 (inj), N2=73 (noninj): M5(I2) < M5(N2)   -> reverse separation refuted (overlap)
cells = {}
for p in (449, 41, 113, 73):
    cells[p] = cell(p, n)

def show(p):
    inj, out = cells[p]
    A5, QW, QR5 = out[5]
    A6, _, QR6 = out[6]
    print(f"p={p} inj={inj}  A5={A5} A6={A6}  QW={QW} QR5={QR5} QR6={QR6}")
    return inj, out

print("=== witness cells ===")
for p in (449, 41, 113, 73):
    show(p)

def M2exact(p, out, r):
    # exact rational M_r^2 = rho_r^2 * q = A_r^2 * q^3 / (Q_W * Q_R),
    # with Q_W = sum (qW - n^2)^2 and Q_R = sum (qR - Cr)^2 (both centered at
    # their true means).
    A, QW, QR = out[r]
    return Fraction(A * A * p ** 3, QW * QR)

i1 = cells[449][1]; n1 = cells[41][1]
i2 = cells[113][1]; n2 = cells[73][1]

# Cross-multiplied integer inequality for M5^2(a) > M5^2(b):
#   Aa^2 * pa^3 * QWb * QRb  >  Ab^2 * pb^3 * QWa * QRa
def cross_gt(pa, oa, pb, ob, r):
    Aa, QWa, QRa = oa[r]
    Ab, QWb, QRb = ob[r]
    L = Aa * Aa * pa ** 3 * QWb * QRb
    Rr = Ab * Ab * pb ** 3 * QWa * QRa
    return L, Rr, L > Rr

print("\n=== inequality 1: M5^2(inj 449) > M5^2(noninj 41)  [suppression refuted] ===")
L, R, ok = cross_gt(449, i1, 41, n1, 5)
print(f"LHS={L}\nRHS={R}\nLHS>RHS: {ok}")
print(f"  floats: M5^2(449)={float(M2exact(449,i1,5)):.6f}  M5^2(41)={float(M2exact(41,n1,5)):.6f}")
require(ok, f"inequality 1 failed: LHS={L} RHS={R}")

print("\n=== inequality 2: M5^2(inj 113) < M5^2(noninj 73)  [reverse separation refuted / overlap] ===")
L, R, ok = cross_gt(73, n2, 113, i2, 5)  # M5^2(73) > M5^2(113)
print(f"LHS(73)={L}\nRHS(113)={R}\nM5^2(73)>M5^2(113): {ok}")
print(f"  floats: M5^2(113)={float(M2exact(113,i2,5)):.6f}  M5^2(73)={float(M2exact(73,n2,5)):.6f}")
require(ok, f"inequality 2 failed: LHS(73)={L} RHS(113)={R}")

print("\n=== injectivity flags (for the record) ===")
for p in (449, 113):
    print(f"  p={p}: phi2 injective = {cells[p][0]}")
for p in (41, 73):
    print(f"  p={p}: phi2 injective = {cells[p][0]}")
require(cells[449][0] and cells[113][0], "witness cells 449/113 must be injective")
require(not cells[41][0] and not cells[73][0], "witness cells 41/73 must be non-injective")
