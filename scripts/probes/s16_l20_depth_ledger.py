#!/usr/bin/env python3
"""Lane 20 (swarm 2026-12-16), task 2: the depth ledger for the prime-averaged bound.

Production point: n = 2^30, r = 110 (the moment depth of the decoder ladder).
Decoder (G98, `card_collisionSector_le_canonical`):

    depthFiber_s <= T_s * C(r,s)^2 * (r-s)! * n^(r-s),        T_s = addREnergy s (mu_n).

So the raw-cardinality obligation at depth s with a share `f` of the Wick budget (2r-1)!! n^r is

    T_s <= f * A_s,     A_s := (2r-1)!! n^s / (C(r,s)^2 (r-s)!) = c_s n^s.

T_s = W_s + E_s(p) with W_s <= (2s-1)!! n^s the characteristic-zero count and E_s(p) the number
of exceptional tuples.  Heuristically E_s(p) ~ n^{2s}/p.

Averaged bound (Lean: `_S16L20SharpAveragedLedger.sum_excess_le`; exact data:
`s16_l20_mechanism_exact.py`): for every finite set S of primes p >= P splitting mu_n,

    sum_{p in S} E_s(p) * log2(P) <= n^{2s} * L_s,       L_s = log2(2s)   [proved]
                                                         L_s = log2(2s)/2 [Jensen, analysis]
                                                         L_s = m(x_1+..+x_2s)/ln 2 [n -> inf]

hence   #{p in S : E_s(p) > f A_s - W_s} <= n^{2s} L_s / (log2(P) (f A_s - W_s)).

This script prints, for P = 2^158, 2^192, 2^224, 2^256 and each depth s, log2 of:
  A_s, the heuristic E_s, the bad-prime count bound, the number of primes = 1 (mod n) in
  [P, 2P) by the prime number theorem for progressions (an estimate, not a proved count at this
  height), and the resulting proportion.  All big numbers are exact integers; only the final
  log2 is floating point.
"""
import math
from fractions import Fraction

N_LOG = 30
n = 1 << N_LOG
r = 110


def dfact(k):
    out = 1
    while k > 1:
        out *= k
        k -= 2
    return out


WICK_C = dfact(2 * r - 1)          # (2r-1)!!


def lg(x):
    """log2 of a positive int or Fraction"""
    if isinstance(x, Fraction):
        return lg(x.numerator) - lg(x.denominator)
    return math.log2(x) if x.bit_length() < 1000 else (x.bit_length() - 900) + math.log2(x >> (x.bit_length() - 900))


def c(s):
    return Fraction(WICK_C, math.comb(r, s) ** 2 * math.factorial(r - s))


# Mahler measures m(x_1+...+x_N) (nats), from s16_l20_mechanism_exact.py / mpmath
MAHLER = {4: 0.426278, 6: 0.627317, 8: 0.7652, 10: 0.875329, 12: 0.964376, 14: 1.039935, 16: 1.105565}


def mahler(N):
    return MAHLER.get(N, 0.5 * (math.log(N) - 0.5772156649) + 0.25 / N)


def main():
    out = []

    def P(*a):
        s = " ".join(str(x) for x in a)
        print(s)
        out.append(s)

    P("# s16_l20_depth_ledger: n = 2^30, r = 110, Wick = 219!! n^110, log2(219!!) = %.3f" % lg(WICK_C))
    P("# A_s = c_s n^s is the largest T_s that fits the WHOLE Wick budget at depth s (lane 07: A_5 = 2^235.822)")
    P("%3s %10s %10s %12s" % ("s", "log2 c_s", "log2 A_s", "log2 W_s<="))
    for s in range(1, 16):
        P("%3d %10.3f %10.3f %12.3f" % (s, lg(c(s)), lg(c(s)) + N_LOG * s, lg(dfact(2 * s - 1)) + N_LOG * s))
    assert abs(lg(c(5)) + 150 - 235.822) < 1e-3

    for PL in (158, 192, 224, 256):
        # primes = 1 mod n in [P, 2P): PNT in progressions, phi(n) = 2^29 (estimate)
        lnP = PL * math.log(2)
        pi_est = PL - 29 - math.log2(lnP + 0.37)   # log2( P / (phi(n) (ln P + 0.37)) )
        P("\n## P = 2^%d   (beta = log p / log n = %.2f);  log2 #primes = 1 (mod n) in [P,2P) ~ %.2f (PNT estimate)"
          % (PL, PL / N_LOG, pi_est))
        P("# columns (all log2): heur = n^{2s}/P; slack = A_s / max(heur, W_s);")
        P("#   bad_* = bound on #{p >= P : T_s > A_s} with L = log2(2s) [proved], Jensen, Mahler;")
        P("#   prop_* = bad_* - log2 #primes.   intree = FS14 `badPrime_capG` at the same threshold.")
        P("%3s %9s %9s %9s %9s %9s %9s %9s %9s %9s  %s" %
          ("s", "A_s", "heur", "slack", "bad_prov", "prop_prov", "prop_Jen", "prop_Mah", "intree", "prop_int", "verdict"))
        first_fail = None
        first_truth_fail = None
        for s in range(2, 16):
            A = c(s) * n ** s
            Wb = dfact(2 * s - 1) * n ** s
            heur = Fraction(n ** (2 * s), 1 << PL)
            thr = A - Wb
            assert thr > 0
            base = Fraction(n ** (2 * s)) / (PL * thr)        # n^{2s} / (log2 P * T)
            L_prov = math.log2(2 * s)
            L_jen = L_prov / 2
            L_mah = mahler(2 * s) / math.log(2)
            bad = {k: lg(base) + math.log2(L) for k, L in (("prov", L_prov), ("jen", L_jen), ("mah", L_mah))}
            b = max(1, math.ceil(math.log2(2 * s)))
            intree = lg(Fraction(n ** (2 * s) * ((N_LOG + b) * n // PL)) / thr)
            truth_ok = heur + Wb <= A
            ok = bad["prov"] < pi_est
            if not ok and first_fail is None:
                first_fail = s
            if not truth_ok and first_truth_fail is None:
                first_truth_fail = s
            verdict = ("averaging works" if ok else "averaging FAILS") + ("" if truth_ok else "; heuristic truth exceeds raw budget")
            P("%3d %9.2f %9.2f %9.2f %9.2f %9.2f %9.2f %9.2f %9.2f %9.2f  %s" %
              (s, lg(A), lg(heur), lg(A) - max(lg(heur), lg(Wb)), bad["prov"], bad["prov"] - pi_est,
               bad["jen"] - pi_est, bad["mah"] - pi_est, intree, intree - pi_est, verdict))
        P("# first depth where the proved averaged bound is vacuous: %s; first depth where the heuristic"
          " value n^{2s}/P itself exceeds the whole raw budget: %s" % (first_fail, first_truth_fail))

    # shares used by the Lean corollary
    P("\n## shares used in `_S16L20DepthFiveSixAlmostAllPrimes.lean` (P = 2^158)")
    for s, t, cnum, dnum in ((5, 219, 3, 10), (6, 256, 5, 18)):
        A = c(s) * n ** s
        Wb = dfact(2 * s - 1) * n ** s
        P("depth %d: threshold E_s >= 2^%d; (2s)^%d = %d <= 2^%d = %d: %s" %
          (s, t, cnum, (2 * s) ** cnum, dnum, 2 ** dnum, (2 * s) ** cnum <= 2 ** dnum))
        share = Fraction(Wb + (1 << t)) / A
        P("   (W_s + 2^%d)/A_s = 2^%.3f  (share of the Wick budget used at this depth)" % (t, lg(share)))
        badcount = Fraction(dnum * n ** (2 * s), cnum * 158 * (1 << t))
        P("   bad primes >= 2^158:  <= d n^{2s} / (c * 158 * 2^t) = 2^%.3f" % lg(badcount))

    with open(__file__.replace("s16_l20_depth_ledger.py", "_out_s16_l20_depth_ledger.txt"), "w") as f:
        f.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
