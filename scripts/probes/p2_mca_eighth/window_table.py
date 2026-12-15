r"""Exact integer bookkeeping for the second-prime rate-1/8 MCA window [5k, 81k/16].

n = 2^30, k = 2^27, d = k - 1, budget B = 2^31.  At e = 5k + j errors put t = n - e and
P(D) = 1 + floor(e / D) (largest population of a head of fresh-site deficit D).

Planar quartet (no collinear triple) with sorted deficits (1,1,1,q): its cores satisfy
  I = sum |C_i| >= 4t - 3 - q,   and I <= n + Q(W),
where Q(W) is the meeting excess of the polynomial quartet.  Its labels are at most
3 P(1) + P(q).  So it can overrun only if 3 P(1) + P(q) + R > B (R = allowance for all
other factors) and Q(W) >= 4t - 3 - q - n.  Writing s = n + 4d - I for the core slack,
s <= 4j + q - 1.

3+1 (three collinear heads with coprime pencil P'/Q' of degree m', direction degree r >= 1,
common factor degree g <= d - r - m', transverse head):
  I <= n + d + r + rho + 2 g <= n + 3d - r + beta,   beta = rho - 2 m'
(rho = grid points on the three fibres).  An overrun with deficits (1,1,1,q) needs
  beta >= 4t - 3 - q - n - 3d + r  =  k - 4j - q + r.

Saturated quartet of degree D on mu_M pulled back by x -> x^(n/M), sheared by X and twisted by
a common locator of R = k - 2 - D n/M sites (PlanarQuartetMass.mass): excess
  Q = 4 D n/M + 3 R,   first overrun count  n - 1 - floor((n + Q) / 4)  (if labels suffice).

usage: python3 window_table.py
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
n = 2**30
k = 2**27
d = k - 1
B = 2**31
R_ALLOW = 20607410 + 335   # allowance for all other factors at 5k (eighth-rich-head-safety.md)


def P(e, D):
    return 1 + e // D


def qmax(e, allowance=R_ALLOW):
    q = 1
    best = 0
    while q <= 64:
        if 3 * P(e, 1) + P(e, q) + allowance > B:
            best = q
        q += 1
    return best


print("window:", 5 * k, 81 * k // 16, "width", 81 * k // 16 - 5 * k, "= n/128:", n // 128)
print()
print(" j      e            t           qmax  quartet: Q(W) >=   slack s <=   3+1: beta >= (q=1)")
for j in [0, 1, 2, 3, 4, 8, 16, 100, 1000, 10**5, 10**6, 2**22, 2**23 - 1]:
    e = 5 * k + j
    t = n - e
    qm = qmax(e)
    Qneed = 4 * t - 3 - qm - n
    s_max = 4 * j + qm - 1
    beta_need = k - 4 * j - 1 + 1
    print(f"{j:8d} {e:12d} {t:12d} {qm:5d} {Qneed:16d} {s_max:12d} {beta_need:14d}")

print()
print("pullback attacks (saturated quartet of degree D on mu_M, shear + twist):")
for (M, D) in [(16, 3), (32, 3), (32, 6), (64, 7), (64, 6), (128, 13), (128, 14), (128, 15)]:
    Dn = D * (n // M)
    if Dn > k - 2:
        print(f"  mu_{M} D={D}: degree {Dn} > k-2, not admissible")
        continue
    Rt = k - 2 - Dn
    Q = 4 * Dn + 3 * Rt
    e = n - 1 - (n + Q) // 4
    print(f"  mu_{M} D={D}: production degree {Dn}, twist {Rt}, excess {Q}, first overrun <= {e}")

print()
print("incumbent 3+1 (cubic pencil at ratio 3/32): I = n + 15k/4 - 4 =", n + 15 * k // 4 - 4,
      "-> e =", n - 1 - (n + 15 * k // 4 - 4) // 4)
print("planar cubic quartet at ratio 3/32: I = n + 15k/4 - 6 =", n + 15 * k // 4 - 6,
      "-> e =", n - 1 - (n + 15 * k // 4 - 6) // 4)
print("saturated quartet at degree k-1: I = n + 4d =", n + 4 * d, "-> e =", n - 1 - (n + 4 * d) // 4)
print("saturated quartet at degree k-2 (shear): I = n + 4(k-2) =", n + 4 * (k - 2),
      "-> e =", n - 1 - (n + 4 * (k - 2)) // 4)
# deficient-head check at the top of the window
e = 81 * k // 16 - 1
print()
print("top of window e = 81k/16 - 1 =", e, ": qmax =", qmax(e, 2416639 + 335),
      "; 3+1 needs I >= 4t - 3 - q =", 4 * (n - e) - 3, "- q, available n + 15k/4 - 4 =",
      n + 15 * k // 4 - 4)
