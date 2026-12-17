#!/usr/bin/env python3
"""Lane 21: first-failure CEILINGS by field class at n = 2^30, tolerance 2^-128, all four rates.

Classes (ABF26 scope: |F| < 2^256, a smooth domain of length 2^30 must exist, so 2^30 | |F| - 1):
  (a) prime fields F_p, 2^30 | p - 1;
  (b) extension fields F = K^e whose domain mu_{2^30} lies in a proper subfield K (K = F_p with
      2^30 | p - 1, or K = F_{p^2} for p = 2^31 - 1);
  (c) extension fields whose domain lies in no proper subfield (e.g. BabyBear^8).
For class (b) the base-list ceilings apply: (A1) CS25 Theorem 3 = ABF26 Theorem 4.18 (MCA) and (B)
Elias single-term volume + ABF26 Lemma 2.21 (list), both evaluated with alphabet |K|, certified by
interval arithmetic (functions imported from s16_l21_certified_ceilings.py). Every field also
inherits the field-generic Lean ceilings of main (SponsorPaddedDeepMca.production /
McaPoleProduction.production_all): 520,093,680 / 792,723,457 / 926,941,185 / 1,000,341,505.
The printed value per class-(b) field is min(field-generic, CS25) for MCA.
Field sizes with floor(|F|/2^128) = 0 are excluded (degenerate: any single bad scalar fails).
"""
import math, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from s16_l21_certified_ceilings import first_t, margin_A1, margin_B

GENERIC = {2: 520093680, 4: 792723457, 8: 926941185, 16: 1000341505}
n = 2 ** 30


def is_prime(m):
    if m < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if m % sp == 0:
            return m == sp
    d, s = m - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        x = pow(a, d, m)
        if x in (1, m - 1):
            continue
        for _ in range(s - 1):
            x = x * x % m
            if x == m - 1:
                break
        else:
            return False
    return True


def first_prime_1mod(bits):
    c = (2 ** bits) // 2 ** 30 + 1
    while not is_prime(c * 2 ** 30 + 1):
        c += 1
    return c * 2 ** 30 + 1


P0 = 3 * 2 ** 30 + 1
GOLD = 2 ** 64 - 2 ** 32 + 1
M31 = 2 ** 31 - 1
P80 = first_prime_1mod(80)
P127 = first_prime_1mod(126)
assert P0 == first_prime_1mod(31)
print(f"base primes: p0 = {P0} (smallest prime = 1 mod 2^30), Goldilocks, "
      f"p80 = {P80} (2^{math.log2(P80):.3f}), p127 = {P127} (2^{math.log2(P127):.3f}); "
      f"M31^2 as base field K (|K| = (2^31-1)^2, 2-adicity 32)")

rows = []
for e in (5, 6, 7, 8):
    rows.append((f"F_p0^{e}", P0, e))
for e in (3, 4):
    rows.append((f"Goldilocks^{e}", GOLD, e))
for e in (2, 3):
    rows.append((f"F_p80^{e}", P80, e))
rows.append(("F_p127^2", P127, 2))
for e in (3, 4):
    rows.append((f"M31^{2*e} (K = M31^2)", M31 ** 2, e))

print(f"{'field (class b)':24s} {'log2|F|':>8s}  rate  {'CS25 MCA (A1)':>14s} {'Elias list (B)':>15s} "
      f"{'generic MCA':>12s}  {'MCA ceiling = min':>18s}")
for name, q, e in rows:
    assert q ** e < 2 ** 256 and q ** e // 2 ** 128 >= 1, name
    for d in (2, 4, 8, 16):
        k = n // d
        a1 = first_t(lambda t: margin_A1(q, e, n, k, t), 1, n - k - 1)
        b = first_t(lambda t: margin_B(q, e, n, k, t), 1, n - k)
        a1v = a1[0] if a1 else None
        best = min(GENERIC[d], a1v) if a1v else GENERIC[d]
        tag = "CS25" if a1v and a1v < GENERIC[d] else "generic"
        print(f"{name:24s} {e*math.log2(q):8.2f}  1/{d:<3d} {a1v:>14,d} {b[0]:>15,d} {GENERIC[d]:>12,d}  "
              f"{best:>12,d} ({tag})")


# ---------------------------------------------------------------------------------------------
# Field-generic published FLOORS (any finite field F, any L, RS[F, L, k]); evaluated here, not new:
#   (U) ABF26 Thm 4.9.1 = BCIKS20 Thm 1.4: eps_mca <= n/|F| for delta < (1-rho)/2.
#   (J) ABF26 Thm 4.12 = BCHKS25 Thm 4.6: for delta < 1 - sqrt(rho+) - eta, rho+ = rho + 1/n,
#       eps_mca <= (1/|F|) * [ (2(m+1/2)^5 + 3(m+1/2) delta rho+) / (3 rho+^{3/2}) * n
#                              + (m+1/2)/rho+^{1/2} ],  m = max(ceil(sqrt(rho+)/(2 eta)), 3).
# Printed: the largest error count t certified safe (first failure >= t+1). Interval arithmetic.
from mpmath import iv
iv.prec = 200


def floor_U(F, k):
    if iv.mpf(n) / F > iv.mpf(2) ** -128:
        return None
    # delta < (1-rho)/2  <=>  2t < n-k
    return (n - k - 1) // 2


def floor_J(F, k):
    rp = iv.mpf(k) / n + iv.mpf(1) / n
    sq = iv.sqrt(rp)

    def at(m):
        dmax = 1 - sq - sq / (2 * m)
        mh = iv.mpf(m) + iv.mpf(0.5)
        eps = ((2 * mh ** 5 + 3 * mh * dmax * rp) / (3 * rp ** iv.mpf(1.5)) * n + mh / sq) / F
        return eps.b <= iv.mpf(2) ** -128, dmax

    if not at(3)[0]:
        return None
    lo, hi = 3, 2 ** 40          # eps is increasing in m: largest m with eps <= 2^-128
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if at(mid)[0]:
            lo = mid
        else:
            hi = mid - 1
    dmax = at(lo)[1]
    t = int(mp_floor((n * dmax).a))
    if iv.mpf(t) >= n * dmax:  # strict inequality t/n < dmax
        t -= 1
    return (t, lo)


def mp_floor(x):
    import math as _m
    return _m.floor(float(x)) if abs(float(x)) < 2 ** 52 else int(x)


print()
print("Field-generic published floors (largest certified-safe error count; first failure >= t+1)")
print(f"{'field':24s} {'log2|F|':>8s}  rate  {'UDR (Thm 4.9.1)':>16s} {'Johnson-range (Thm 4.12)':>28s}")
floor_rows = [(nm, q ** e) for nm, q, e in rows] + [
    ("prime ~2^158 (budget 2^30)", 2 ** 158), ("prime ~2^190", 2 ** 190), ("prime ~2^255", 2 ** 255)]
for name, F in floor_rows:
    for d in (2, 4, 8, 16):
        k = n // d
        u = floor_U(F, k)
        j = floor_J(F, k)
        us = f"{u:,d}" if u is not None else "none"
        js = f"{j[0]:,d} (m={j[1]})" if j else "none"
        print(f"{name:24s} {math.log2(F):8.2f}  1/{d:<3d} {us:>16s} {js:>28s}")
