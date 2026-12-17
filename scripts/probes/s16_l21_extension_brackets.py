#!/usr/bin/env python3
"""Lane 21 (swarm 2026-12-16): production ceilings for RS codes over an extension field
F = F_{p^e} whose smooth domain L = mu_n lies in the BASE field F_p.

Exact log2 arithmetic (lgamma) for two published lower bounds that only see the base field:

  (B) list ceiling.  ABF26 Lemma 2.21 ([BCFW25] D.3) + Lemma 3.7 ([Eli57]):
      |Lambda(C_F^{=m}, delta)| >= |Lambda(C_F, delta)| = |Lambda(C_B^{=e}, delta)|
                                >= |Lambda(C_B, delta)| >= C(n,t) (p-1)^t / p^(n-k),  t = floor(delta n).
      The grand-LD threshold fails once this exceeds eps* |F| = 2^-128 p^e.

  (A) CA/MCA ceiling.  [CS25] Theorem 3 (= ABF26 Theorem 4.18), with f = t errors:
      eps_ca(C_F, t/n) >= 1 - p^e p^(n-t-k) g(t(n-t)/p) / C(n,t),
      g(x) = e^x (x <= 3/2), e^(2 sqrt x)/sqrt(2 pi floor(sqrt x)) (x > 3/2).
      eps_mca >= eps_ca for lines, so the grand-MCA threshold fails once the subtracted term
      is < 1 - 2^-128 (we require log2(term) < -1, i.e. eps_ca >= 1/2, a safe margin; the
      first failing t moves by at most one unit if the margin is changed).

Johnson radius 1 - sqrt(rho) is the proven floor in both cases (BCHKS25 Thm 4.12 needs
|F| >= poly(n)/eps*, satisfied by every row below).

Sanity row: ABF26 Section 6.4 KoalaBear sextic, n = 2^21, rho = 1/2: the paper's Table 6
reports delta* = 0.468 (s = 1) and Table 4 reports 0.468.
"""
from math import lgamma, log, log2, sqrt, floor, pi, exp

LN2 = log(2.0)


def log2binom(n, t):
    return (lgamma(n + 1) - lgamma(t + 1) - lgamma(n - t + 1)) / LN2


def log2g(x):
    if x <= 1.5:
        return x / LN2
    s = floor(sqrt(x))
    return (2 * sqrt(x)) / LN2 - 0.5 * log2(2 * pi * s)


def first_t(pred, lo, hi):
    """smallest t in [lo,hi] with pred(t) true, assuming monotone (False..False True..True)."""
    if not pred(hi):
        return None
    while lo < hi:
        mid = (lo + hi) // 2
        if pred(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def elias_list_log2(p, n, k, t):
    return log2binom(n, t) + t * log2(p - 1) - (n - k) * log2(p)


def cs25_term_log2(p, e, n, k, t):
    return e * log2(p) + (n - t - k) * log2(p) + log2g(t * (n - t) / p) - log2binom(n, t)


def row(name, p, e, n, rho, eps_log2=-128):
    k = int(rho * n)
    lF = e * log2(p)
    # (B): list > 2^eps * |F|
    tB = first_t(lambda t: elias_list_log2(p, n, k, t) > eps_log2 + lF, 0, n - k)
    # (A): CS25 subtracted term < 1/2  (so eps_ca >= 1/2 >= 2^-128)
    tA = first_t(lambda t: cs25_term_log2(p, e, n, k, t) < -1, 0, n - k - 1)
    J = 1 - sqrt(rho)
    out = (f"{name:38s} log2|F|={lF:7.2f} n=2^{log2(n):.0f} rho=1/{round(1/rho):<2d} "
           f"Johnson={J:.5f} ")
    out += f"(B)ceiling t={tB} d={tB/n:.6f} " if tB is not None else "(B)ceiling none "
    out += f"(A)ceiling t={tA} d={tA/n:.6f} " if tA is not None else "(A)ceiling none "
    out += f"cap-gap(A)={(1-rho)-(tA/n if tA else 0):.6f} 1/log2p={1/log2(p):.6f}"
    print(out)


if __name__ == "__main__":
    BABY = 2**31 - 2**27 + 1      # 15*2^27+1, 2-adicity 27
    KOALA = 2**31 - 2**24 + 1     # 127*2^24+1, 2-adicity 24
    GOLD = 2**64 - 2**32 + 1      # 2-adicity 32
    print("# sanity: ABF26 Section 6.4 (KoalaBear sextic, n=2^21, rho=1/2): paper Table 4 and Table 6 give 0.468")
    row("KoalaBear^6 n=2^21 (ABF26 sanity)", KOALA, 6, 2**21, 0.5)
    print("# production-shape rows")
    for rho in (0.5, 0.25, 0.125, 0.0625):
        row("Goldilocks^3 n=2^30", GOLD, 3, 2**30, rho)
        row("Goldilocks^4 n=2^30", GOLD, 4, 2**30, rho)
        row("BabyBear^5 n=2^27", BABY, 5, 2**27, rho)
        row("BabyBear^8 n=2^27", BABY, 8, 2**27, rho)
        row("KoalaBear^8 n=2^24", KOALA, 8, 2**24, rho)
    P3 = 3 * 2**30 + 1            # 3221225473, prime, 2-adicity 30: mu_{2^30} has index 3 in F_p^x
    print("# n = 2^30 over a base field: the only base primes below 2^40 with 2^30 | p-1 and p < 40*2^30 is 3*2^30+1")
    for rho in (0.5, 0.25, 0.125, 0.0625):
        for e in (5, 6, 7):
            row(f"(3*2^30+1)^{e} n=2^30", P3, e, 2**30, rho)
    print("# Task 2: classical bound |eta_b| <= ((m-1)sqrt(p)+1)/m for the index-m subgroup of F_p^x (in-tree eta_constIndex_norm_le)")
    for name, p, n in (("Goldilocks n=2^30", GOLD, 2**30), ("Goldilocks n=2^32", GOLD, 2**32),
                       ("BabyBear n=2^27", BABY, 2**27), ("KoalaBear n=2^24", KOALA, 2**24),
                       ("3*2^30+1 n=2^30", P3, 2**30)):
        m = (p - 1) // n
        M = ((m - 1) * sqrt(p) + 1) / m
        tgt = sqrt(2 * n * log(m))
        print(f"  {name:22s} m={m:<12d} log2 n={log2(n):5.2f} log2 M_classical={log2(M):6.2f} "
              f"M/n={M/n:.3e} M/sqrt(2 n ln m)={M/tgt:.4f} nontrivial={'yes' if M < n else 'NO'}")
    print("# prime-field comparison (README brackets, n=2^30, |F| ~ 2^158..2^256 prime):")
    print("#   rho=1/2 [344548886, 520093677]/2^30 = [%.6f, %.6f]" % (344548886/2**30, 520093677/2**30))
    print("#   rho=1/4 [588098623, 792723457]/2^30 = [%.6f, %.6f]" % (588098623/2**30, 792723457/2**30))
    print("#   rho=1/8 [751506825, 926941185]/2^30 = [%.6f, %.6f]" % (751506825/2**30, 926941185/2**30))
    print("#   rho=1/16 [859957825, 1000341505]/2^30 = [%.6f, %.6f]" % (859957825/2**30, 1000341505/2**30))
    print("# what the same two bounds give for a PRIME field F = B (e=1), n=2^30:")
    for lp, P in ((158, 2**158), (256, 2**256 - 2**32)):
        row(f"prime ~2^{lp} (e=1) n=2^30", P, 1, 2**30, 0.5)
