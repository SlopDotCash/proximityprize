#!/usr/bin/env python3
"""Lane 22 (swarm 2026-12-16): analysis of the exact small-case sweeps.

Reads the outputs of s16_l22_small_cases.cpp for n = 16 (list-decoding cells of RS[F_p, mu_16, k]
at e errors, all primes p = 1 mod 16 below 100,000 plus a log-spaced sample up to 2^30) and asks
one question: are the primes at which the CODING side is exceptional (list size above its
characteristic-zero value, or more maximal-list configurations than in characteristic zero) the
primes at which the ARITHMETIC side is exceptional (additive energy E_r(mu_16) above its
characteristic-zero value, i.e. an accidental additive relation of length 2r)?

Pure standard library.  Usage:  python3 s16_l22_analyse_small_cases.py [directory with outputs]
"""
import math
import os
import sys

D = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))


def load(name):
    rows = {}
    path = os.path.join(D, name)
    if not os.path.exists(path):
        return None
    for line in open(path):
        if line.startswith('#') or not line.strip():
            continue
        f = line.split()
        rows[f[0]] = f
    return rows


def lchoose(n, k):
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)


def fisher_two_sided(a, b, c, d):
    """Two-sided Fisher exact p-value for the table [[a, b], [c, d]]."""
    r1, r2, c1, n = a + b, c + d, a + c, a + b + c + d
    def lp(x):
        return lchoose(r1, x) + lchoose(r2, c1 - x) - lchoose(n, c1)
    lo, hi = max(0, c1 - r2), min(r1, c1)
    p0 = lp(a)
    return min(1.0, sum(math.exp(lp(x)) for x in range(lo, hi + 1) if lp(x) <= p0 + 1e-12))


main = load('_out_s16_l22_small_cases_n16_k8_e5.txt')      # carries E2..E5 and maxEta
cells = [
    ('n=16 k=8  e=5 (rate 1/2, agreement k+3)', '_out_s16_l22_small_cases_n16_k8_e5.txt'),
    ('n=16 k=10 e=4 (rate 5/8, agreement k+2)', '_out_s16_l22_small_cases_n16_k10_e4.txt'),
    ('n=16 k=6  e=6 (rate 3/8, agreement k+4)', '_out_s16_l22_small_cases_n16_k6_e6.txt'),
    ('n=16 k=12 e=3 (rate 3/4, agreement k+1)', '_out_s16_l22_small_cases_n16_k12_e3.txt'),
]
primes = sorted((int(p) for p in main), key=int)
EX = {r: {p: int(main[str(p)][4 + r - 1]) for p in primes} for r in (2, 3, 4, 5)}   # E_r - E_r^0
ETA = {p: float(main[str(p)][9]) for p in primes}

print('== arithmetic side: accidental additive relations on mu_16 (E_r(p) > E_r(char 0)) ==')
print('primes swept: %d (all p = 1 mod 16 below 100000: %d; log-spaced sample above: %d)'
      % (len(primes), sum(p < 100000 for p in primes), sum(p >= 100000 for p in primes)))
for r in (2, 3, 4, 5):
    acc = [p for p in primes if EX[r][p]]
    print('  depth r=%d: %4d accident primes, largest %d%s' % (
        r, len(acc), acc[-1], '' if len(acc) > 12 else '   all: ' + ' '.join(map(str, acc))))

for title, fn in cells:
    rows = load(fn)
    if rows is None:
        print('\n== %s: output missing ==' % title)
        continue
    ps = sorted((int(p) for p in rows), key=int)
    L = {p: int(rows[str(p)][1]) for p in ps}
    W = {p: int(rows[str(p)][2]) for p in ps}
    DG = {p: int(rows[str(p)][3]) for p in ps}
    big = ps[-1]
    L0, W0, D0 = L[big], W[big], DG[big]
    print('\n== %s ==' % title)
    print('primes done: %d (largest %d).  Large-p (characteristic-zero) values: L=%d, W=%d, degenerate=%d'
          % (len(ps), big, L0, W0, D0))
    hist = {}
    for p in ps:
        hist.setdefault(L[p], []).append(p)
    for l in sorted(hist):
        v = hist[l]
        print('  L=%d at %d primes%s' % (l, len(v), '' if len(v) > 12 else ': ' + ' '.join(map(str, v))))
    wacc = [p for p in ps if W[p] != W0]
    dacc = [p for p in ps if DG[p] != D0]
    print('  W != W(char 0) at %d primes, largest %d' % (len(wacc), wacc[-1] if wacc else 0))
    print('  degenerate != char-0 value at %d primes, largest %d' % (len(dacc), dacc[-1] if dacc else 0))
    if W0 == 0:
        # at agreement k+1 the base tuple already has full rank: W is not informative; use `degenerate`
        code_acc = set(dacc)
        label = 'degenerate-count accident'
    else:
        code_acc = set(wacc)
        label = 'configuration accident (W excess)'
    lex = set(p for p in ps if L[p] != L0)
    # event-level comparison with additive accidents, inside windows of p (removes the common 1/p trend)
    print('  coding event = %s; arithmetic event = E_r excess.  Table rows: [both, coding only, arith only, neither]' % label)
    for lo, hi in ((0, 400), (400, 1000), (1000, 3000), (3000, 10000), (10000, 100000), (100000, 2 ** 30)):
        win = [p for p in ps if lo <= p < hi]
        if not win:
            continue
        out = '    p in [%d,%d): %4d primes, coding events %3d' % (lo, hi, len(win), sum(p in code_acc for p in win))
        for r in (2, 3, 4):
            a = sum(1 for p in win if p in code_acc and EX[r][p])
            b = sum(1 for p in win if p in code_acc and not EX[r][p])
            c = sum(1 for p in win if p not in code_acc and EX[r][p])
            d = sum(1 for p in win if p not in code_acc and not EX[r][p])
            out += ' | r=%d [%d,%d,%d,%d] Fisher p=%.3f' % (r, a, b, c, d, fisher_two_sided(a, b, c, d))
        print(out)
    if lex:
        print('  list-size exceptions (L != %d): %s' % (L0, ' '.join(
            '%d(L=%d; E2x=%d E3x=%d)' % (p, L[p], EX[2][p], EX[3][p]) for p in sorted(lex))))
        e2 = [p for p in ps if EX[2][p]]
        print('  primes with an E_2 accident: %s  -> list-size exceptional among them: %s' % (
            ' '.join(map(str, e2)), ' '.join(str(p) for p in e2 if p in lex) or 'none'))
        e3 = [p for p in ps if EX[3][p]]
        print('  primes with an E_3 accident: %d, of which list-size exceptional: %d' % (len(e3), sum(p in lex for p in e3)))
    else:
        print('  no list-size exception at any prime (L is constant)')
    # coding accidents with NO additive accident at depth <= 3, and the converse, explicit witnesses
    only_code = [p for p in sorted(code_acc) if not EX[2][p] and not EX[3][p]]
    only_arith = [p for p in ps if (EX[2][p] or EX[3][p]) and p not in code_acc]
    print('  witnesses: coding accident with E_2 = E_3 = char-0 value: %s' % (' '.join(map(str, only_code[:12])) or 'none'))
    print('  witnesses: E_2 or E_3 accident with no coding accident: %d primes, e.g. %s' % (
        len(only_arith), ' '.join(map(str, only_arith[:12])) or 'none'))

print('\n== Gauss periods: max_b |eta_b| / sqrt(n) on mu_16 (exact, all frequencies) against the list size (k=8, e=5) ==')
for lo, hi in ((0, 100), (100, 400), (400, 1000), (1000, 3000), (3000, 10000), (10000, 30000), (30000, 100000),
               (100000, 10 ** 6), (10 ** 6, 2 * 10 ** 7)):
    win = [p for p in primes if lo <= p < hi and not math.isnan(ETA[p])]
    if not win:
        continue
    et = [ETA[p] for p in win]
    Ls = sorted(set(int(main[str(p)][1]) for p in win))
    print('  p in [%d,%d): %4d primes  max|eta|/sqrt(n): min %.3f mean %.3f max %.3f   list sizes seen: %s' % (
        lo, hi, len(win), min(et), sum(et) / len(et), max(et), Ls))
print('  (trivial bound: |eta| <= n, i.e. ratio <= sqrt(n) = 4.  For fixed n the ratio tends to 4 as p grows,')
print('   while the list size falls to its characteristic-zero value: the two sides move in opposite directions.)')

ext = os.path.join(D, '_out_s16_l22_small_cases_n16_extension_fields.txt')
if os.path.exists(ext):
    print('\n== base change: the same codes over F_{p^2} (argument "px"), list data against the prime-field rows ==')
    cell = None
    agree = tot = 0
    triv = 0
    for line in open(ext):
        if line.startswith('# n='):
            f = line.split()
            cell = (f[1], f[2], f[3])
            continue
        if line.startswith('#') or not line.strip():
            continue
        f = line.split()
        if not f[0].endswith('x'):
            continue
        p = f[0][:-1]
        fn = '_out_s16_l22_small_cases_n16_%s_%s.txt' % (cell[1].replace('=', ''), cell[2].replace('=', ''))
        base = load(fn)
        inbase = (int(p) - 1) % 16 == 0
        if abs(float(f[-1]) - 4.0) < 1e-9:
            triv += 1
        if inbase and base and p in base:
            tot += 1
            same = base[p][1:4] == f[1:4]
            agree += same
            if not same:
                print('  MISMATCH %s %s: base %s ext %s' % (cell, p, base[p][1:4], f[1:4]))
    print('  rows with mu_16 inside F_p compared with the prime-field sweep: %d, identical (L, W, degenerate): %d' % (tot, agree))
    print('  rows over F_{p^2} with max|eta| = n exactly (no cancellation at all): %d' % triv)
