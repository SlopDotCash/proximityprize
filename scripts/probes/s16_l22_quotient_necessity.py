#!/usr/bin/env python3
"""Lane 22 (swarm 2026-12-16): where does a list bound force a subset-sum (additive) statement?

Lean (`_S16L22NecessityAudit.lean`, `card_sumFibre_pullback_le`, `card_equalSumPairs_le_of_listBound`):
for RS[mu_n, k] with k = m*d (d = 2^b), a list bound B at e = n - k - d errors forces

    every subset-sum fibre of the (m+1)-subsets of mu_{n/d} has at most B elements,       (*)

hence the subset-sum energy of those subsets is at most B * C(n/d, m+1).  This script evaluates (*)
at n = 2^30, the four prize rates and the budgets of the repository's bracket tables
(docs/research/proximity-gap/full-prize-review.md), and classifies every d:

  vacuous     C(n', m+1) <= B: (*) holds for every set of that size, it says nothing;
  ceiling     F0 > B: already in characteristic zero a fibre exceeds B, so the list bound FAILS
              at e (the characteristic-p fibre contains the characteristic-zero one);
  provable    F0 <= B < C(n', m+1) and log2 p > (n'/4) log2(2n'): (*) is forced and nontrivial,
              but it is TRUE: no mod-p accident exists above the norm bound, so the fibres are the
              characteristic-zero ones (Lam-Leung for 2-power roots of unity);
  arithmetic  F0 <= B < C(n', m+1) and p below the norm bound: (*) is a genuine statement about
              mod-p accidents among short sums of n'-th roots of unity.

F0(n', t) = max over s1 = t mod 2 of C(n'/2 - s1, (t - s1)/2) (attained at s1 = t mod 2) is the
largest characteristic-zero fibre (verified against brute force for n' <= 16 below, and against F_p for large p by
s16_l22_subset_sum_accidents.cpp).

Pure standard library.  Usage: python3 s16_l22_quotient_necessity.py
"""
import itertools
import math
from collections import Counter

LOGN = 30
N = 1 << LOGN


def F0(np_, t):
    h = np_ // 2
    best = 0
    for s1 in range(t % 2, min(t, h) + 1, 2):
        b = (t - s1) // 2
        if b <= h - s1:
            best = max(best, math.comb(h - s1, b))
    return best


def brute_F0(np_):
    """Characteristic-zero fibres via exact coordinates in Z[z]/(z^{n'/2}+1)."""
    h = np_ // 2
    vec = []
    for i in range(np_):
        v = [0] * h
        if i < h:
            v[i] = 1
        else:
            v[i - h] = -1
        vec.append(v)
    best = Counter()
    fib = Counter()
    for mask in range(1 << np_):
        s = [0] * h
        t = 0
        for i in range(np_):
            if mask >> i & 1:
                t += 1
                for j in range(h):
                    s[j] += vec[i][j]
        fib[(t, tuple(s))] += 1
    for (t, _), c in fib.items():
        best[t] = max(best[t], c)
    return [best[t] for t in range(np_ + 1)]


def log2comb(a, b):
    if b < 0 or b > a:
        return float('-inf')
    return (math.lgamma(a + 1) - math.lgamma(b + 1) - math.lgamma(a - b + 1)) / math.log(2)


def log2F0(np_, t):
    """The binomial C(h - s1, (t - s1)/2) decreases in s1, so the maximum is at s1 = t mod 2."""
    s1 = t % 2
    return log2comb(np_ // 2 - s1, (t - s1) // 2)


for _np in (4, 8, 16, 32, 64, 128):
    for _t in range(_np + 1):
        assert abs(log2F0(_np, _t) - math.log2(F0(_np, _t))) < 1e-9, (_np, _t)


# first failing error counts [lower, upper] from full-prize-review.md (list decoding and MCA)
REGIMES = [
    ('first designated prime, B = 2^30', 30.0, 158.0,
     {2: (323411038, 494925579), 4: (555017149, 763363329), 8: (713716191, 918552552), 16: (822217802, 989855731)},
     {2: (268435457, 313174699), 4: (447392428, 480946859), 8: (536870912, 536870912), 16: (536870912, 536870912)}),
    ('second designated prime, B = 2^31', 31.0, 159.0,
     {2: (323411038, 494927053), 4: (555017149, 771741023), 8: (713716191, 918552569), 16: (822217802, 989855740)},
     {2: (314030001, 369098752), 4: (536020001, 553648128), 8: (671088640, 679477248), 16: (715827882, 715827882)}),
    ('sponsor regime, BLS12-381 prime, B = 2^126.86', 126.86, 254.86,
     {2: (344871287, 524287996), 4: (591291302, 794820609), 8: (753992956, 931135489), 16: (860761349, 1002438657)},
     {2: (332964310, 520093680), 4: (574553031, 792723457), 8: (737616471, 926941185), 16: (846304255, 1000341505)}),
    ('sponsor regime, p just below 2^256, B = 2^127.99', 127.99, 255.99,
     {2: (344871287, 524287996), 4: (591291302, 794820609), 8: (753992956, 931135489), 16: (860761349, 1002438657)},
     {2: (332964310, 520093680), 4: (574553031, 792723457), 8: (737616471, 926941185), 16: (846304255, 1000341505)}),
]


def where(e, br):
    lo, hi = br
    if e < lo:
        return 'below floor'
    if e < hi:
        return 'INSIDE'
    return 'at/above ceiling'


print('== check: characteristic-zero maximal fibre formula against brute force ==')
for np_ in (4, 8, 16):
    bf = brute_F0(np_)
    fm = [F0(np_, t) for t in range(np_ + 1)]
    print('  n\' = %2d  brute %s  formula %s  %s' % (np_, bf, fm, 'equal' if bf == fm else 'MISMATCH'))
print()
summary = Counter()
for name, logB, logp, lst, mca in REGIMES:
    print('== %s (log2 p ~ %.2f) ==' % (name, logp))
    print('  %-5s %-6s %-6s %-12s %-6s %-9s %-9s %-9s %-11s %-17s %-17s' % (
        'rate', 'log2d', "n'", 'e', 't', 'log2 C', 'log2 F0', 'acc-free', 'class', 'list bracket', 'MCA bracket'))
    for inv in (2, 4, 8, 16):
        k = N // inv
        for b in range(1, LOGN):
            d = 1 << b
            if k % d:
                continue
            m = k // d
            np_ = N // d
            t = m + 1
            if t > np_:
                continue
            e = N - k - d
            lc = log2comb(np_, t)
            lf = log2F0(np_, t)
            accfree = (np_ / 4) * math.log2(2 * np_)
            if lc <= logB:
                cls = 'vacuous'
            elif lf > logB:
                cls = 'ceiling'
            elif logp > accfree:
                cls = 'provable'
            else:
                cls = 'arithmetic'
            wl = where(e, lst[inv])
            wm = where(e, mca[inv])
            summary[(cls, wl)] += 1
            if (cls == 'vacuous' and np_ < 8) or (cls == 'ceiling' and np_ > 1024):
                continue
            print('  1/%-3d %-6d %-6d %-12d %-6d %-9.1f %-9.1f %-9.1f %-11s %-17s %-17s' % (
                inv, b, np_, e, t, lc, lf, accfree, cls, wl, wm))
    print()
print('== summary over all regimes, rates and d: (class, position of e in the list bracket) -> count ==')
for key in sorted(summary):
    print('  %-12s %-17s %d' % (key[0], key[1], summary[key]))
print()
print('Reading: a list bound at a radius INSIDE or below the bracket forces a nontrivial subset-sum')
print('statement only in the classes provable / arithmetic.  Omitted rows: vacuous with n\' < 8, ceiling with n\' > 1024.')
nontriv_inside = sum(c for (cls, w), c in summary.items() if cls in ('provable', 'arithmetic') and w != 'at/above ceiling')
print('Rows where the forced statement is nontrivial AND e lies inside or below the list bracket: %d' % nontriv_inside)
