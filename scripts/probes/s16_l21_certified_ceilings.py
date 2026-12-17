#!/usr/bin/env python3
"""Lane 21: CERTIFIED first-failure ceilings for RS[F_{p^e}, mu_n, k] with mu_n inside F_p, and the
prime-field comparison rows, at tolerance 2^-128.

Every comparison is decided with rigorous interval arithmetic (mpmath.iv, 300-bit endpoints) and
Robbins' two-sided Stirling bound
    (m+1/2) ln m - m + ln sqrt(2 pi) + 1/(12m+1) < ln m! < (m+1/2) ln m - m + ln sqrt(2 pi) + 1/(12m),
so ln C(n,t) is enclosed in an interval of width < 1e-8. All other quantities (p, e, n, k, the integer
budget B = floor(p^e / 2^128)) are exact integers. For each criterion we report the least t at which
the criterion certifiably holds AND certify that it fails at t-1 (the criteria are monotone in t on the
range used). A row is printed only if both signs are certified (|margin| > interval width).

Criteria (each is an evaluation of a published or elementary bound, not a new bound):
  (B)   ABF26 Lemma 3.7 [Eli57] single-term volume + Lemma 2.21 [BCFW25 D.3]:
        list(C_F^{=m}, t/n) >= C(n,t)(p-1)^t / p^(n-k)  >  p^e / 2^128.
  (A1)  CS25 Theorem 3 = ABF26 Theorem 4.18:  eps_ca >= 1 - p^e p^(n-t-k) g(t(n-t)/p) / C(n,t) > 2^-128,
        g(x) = e^x (x <= 3/2), e^(2 sqrt x)/sqrt(2 pi floor(sqrt x)) (x > 3/2).
  (A2)  pole line + averaging (the argument formalised in _S16L21PoleLineCeiling.lean): some base word has
        >= C(n,t)(p-1)^t / p^(n-k-1) list members in RS[F_p, mu_n, k+1] at exactly t errors; if that exceeds
        B = floor(p^e/2^128) and k*C(B+1,2) < p^e - n, a pole a off the domain separates B+1 labels, and
        eps_mca > 2^-128.  Criterion: C(n,t)(p-1)^t > B * p^(n-k-1).
"""
from mpmath import iv, mp
import math

iv.prec = 300
mp.prec = 300
LN2PI_HALF = iv.log(2 * iv.pi) / 2


def lnfact(m):
    if m == 0:
        return iv.mpf(0)
    M = iv.mpf(m)
    base = (M + iv.mpf(0.5)) * iv.log(M) - M + LN2PI_HALF
    lo = iv.mpf(1) / (12 * M + 1)
    hi = iv.mpf(1) / (12 * M)
    return base + iv.mpf([lo.a, hi.b])


def lnC(n, t):
    return lnfact(n) - lnfact(t) - lnfact(n - t)


def sign(x):
    """+1 / -1 if certified, 0 if the interval straddles 0."""
    if x.a > 0:
        return 1
    if x.b < 0:
        return -1
    return 0


def margin_B(p, e, n, k, t):
    return lnC(n, t) + t * iv.log(iv.mpf(p - 1)) + 128 * iv.log(iv.mpf(2)) - (e + n - k) * iv.log(iv.mpf(p))


def margin_A2(p, e, n, k, t):
    B = p ** e // 2 ** 128
    return lnC(n, t) + t * iv.log(iv.mpf(p - 1)) - iv.log(iv.mpf(B)) - (n - k - 1) * iv.log(iv.mpf(p))


def lng(t, n, p):
    x = iv.mpf(t) * (n - t) / p
    if x.b <= 1.5:
        return x
    if x.a > 1.5:
        s = math.isqrt(t * (n - t) // p)  # floor(sqrt(x)) exactly: floor(sqrt(floor(x))) = floor(sqrt(x))
        return 2 * iv.sqrt(x) - iv.log(2 * iv.pi * s) / 2
    raise ValueError("x straddles 3/2")


def margin_A1(p, e, n, k, t):
    # need ln T < ln(1 - 2^-128); return ln(1-2^-128) - ln T  (> 0 means criterion holds)
    lnT = (e + n - t - k) * iv.log(iv.mpf(p)) + lng(t, n, p) - lnC(n, t)
    return iv.log(1 - iv.mpf(2) ** -128) - lnT


def first_t(margin, lo, hi):
    def holds(t):
        s = sign(margin(t))
        if s == 0:
            raise ValueError(f"uncertified at t={t}")
        return s > 0
    if not holds(hi):
        return None
    while lo < hi:
        mid = (lo + hi) // 2
        if holds(mid):
            hi = mid
        else:
            lo = mid + 1
    assert holds(lo) and not holds(lo - 1)
    return lo, margin(lo), margin(lo - 1)


def fmt(res):
    if res is None:
        return "none"
    t, m1, m0 = res
    return f"{t:>13,d} (margin at t: +{float(m1.a):.3g} nats, at t-1: {float(m0.b):.3g})"


def rows():
    GOLD = 2 ** 64 - 2 ** 32 + 1
    P3 = 3 * 2 ** 30 + 1
    BABY = 2 ** 31 - 2 ** 27 + 1
    KOALA = 2 ** 31 - 2 ** 24 + 1
    out = []
    out.append(("KoalaBear^6 n=2^21 (ABF26 Sec 6.4 sanity)", KOALA, 6, 2 ** 21, [2]))
    for e in (5, 6, 7):
        out.append((f"(3*2^30+1)^{e} n=2^30", P3, e, 2 ** 30, [2, 4, 8, 16]))
    for e in (3, 4):
        out.append((f"Goldilocks^{e} n=2^30", GOLD, e, 2 ** 30, [2, 4, 8, 16]))
    out.append(("BabyBear^8 n=2^27", BABY, 8, 2 ** 27, [2, 4, 8, 16]))
    out.append(("KoalaBear^8 n=2^24", KOALA, 8, 2 ** 24, [2, 4, 8, 16]))
    return out


if __name__ == "__main__":
    print(__doc__.split("\n")[0])
    for name, p, e, n, dens in rows():
        for d in dens:
            k = n // d
            print(f"## {name}  rate 1/{d}  k={k}  log2|F|={e*math.log2(p):.2f}  B=floor(|F|/2^128)=2^{math.log2(max(1,p**e//2**128)):.2f}")
            print("   (B)  list,  Elias:          ", fmt(first_t(lambda t: margin_B(p, e, n, k, t), 1, n - k)))
            print("   (A1) MCA,   CS25 Thm 3:     ", fmt(first_t(lambda t: margin_A1(p, e, n, k, t), 1, n - k - 1)))
            Bud = p ** e // 2 ** 128
            coll_ok = k * (Bud + 1) * Bud // 2 < p ** e - n
            print("   (A2) MCA,   pole+averaging: ", fmt(first_t(lambda t: margin_A2(p, e, n, k, t), 1, n - k - 1)),
                  f" [label-separation k*C(B+1,2) < |F|-n: {coll_ok}]")
