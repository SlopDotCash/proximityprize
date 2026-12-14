"""Test conjecture DHCL against every exact MCA first-failure value collected from the tree.
Each record: (label, n, k or list of k, B-range (lo,hi) or single, exact rule, source).
'exact' is a function B -> e* (None = all radii safe), or a constant.
Range records are tested at both endpoints, at all integer points if the range is short, and
at 20000 random interior points otherwise.  Prints a markdown table.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: test_table.py")

import random
from math import comb
from dhcl import dhcl, dhcl_lp

n30 = 2 ** 30
R = []
FILTERS = {}
def rec(label, n, ks, Brange, exact, src, note='', filt=None):
    R.append((label, n, ks if isinstance(ks, (list, tuple)) else [ks], Brange, exact, src, note))
    if filt is not None:
        FILTERS[label] = filt

h = n30 // 4
# ---------------- length 2^30 ----------------
rec('A1 all rates, B<=n/4-1', n30, [n30 // 2, n30 // 4, n30 // 8, n30 // 16], (1, 268435455), lambda B: B,
    'ApolarSpikeBudgetRange (L)')
rec('A2 B=n/4 (k<=n/2-1: rates<=1/4)', n30, [n30 // 4, n30 // 8, n30 // 16], (268435456, 268435456), lambda B: B,
    'PROGRESS "two quarter-length budgets" (L)')
rec('A2b B=n/4+1 (rates<=1/4)', n30, [n30 // 4, n30 // 8, n30 // 16], (268435457, 268435457), lambda B: B,
    'same (L)')
rec('A3 rate 1/2, B in [n/4+2, n/2+1]', n30, n30 // 2, (268435458, 536870913), lambda B: 268435456,
    'SharpApolarMCA (L)')
rec('A3 rate 1/4, same budgets', n30, n30 // 4, (268435458, 536870913), lambda B: min(B, 402653184), 'SharpApolarMCA (L)')
rec('A3 rate 1/8, same budgets', n30, n30 // 8, (268435458, 536870913), lambda B: min(B, 469762048), 'SharpApolarMCA (L)')
rec('A3 rate 1/16, same budgets', n30, n30 // 16, (268435458, 536870913), lambda B: min(B, 503316480), 'SharpApolarMCA (L)')
rec('A4 boundary prime 68719477285*2^120+1 (B=268435458)', n30, n30 // 2, (268435458, 268435458), lambda B: 268435456, 'SharpApolarMCA (L)')
rec('A4b same prime, rates 1/4..1/16', n30, [n30 // 4, n30 // 8, n30 // 16], (268435458, 268435458), lambda B: 268435458, 'BoundaryLowerRates (L)')
rec('A5 p=9134...6161 (B=268435458), k<=2^28', n30, [n30 // 4, n30 // 8, n30 // 16], (268435458, 268435458), lambda B: 268435458, 'PROGRESS 2026-11-21 (L)')
rec('A6 p=1370...5041 (B=402653184), rate 1/2', n30, n30 // 2, (402653184, 402653184), lambda B: 268435456, 'QuarterBudgetFourRates (L)')
rec('A6b same prime, k<=2^28', n30, [n30 // 4, n30 // 8, n30 // 16], (402653184, 402653184), lambda B: 402653184, 'QuarterBudgetFourRates (L)')
rec('A7 p=11*2^125+1 (B=1)', n30, [n30 // 2, n30 // 4, n30 // 8, n30 // 16], (1, 1), lambda B: 1, 'RankProductionDomain (L)')
rec('A8 rate 1/16, B<=1,295,252,617', n30, n30 // 16, (1, 1295252617), lambda B: min(B, max(503316480, B // 2)), '_TwoLineSpikeThreshold (L)')
rec('A9 two-head window rate 1/4', n30, n30 // 4, (1, 894784855), lambda B: min(B, max(402653184, B // 2)), 'three-rates-two-head-window (W/L)')
rec('A9 two-head window rate 1/8', n30, n30 // 8, (1, 1163220311), lambda B: min(B, max(469762048, B // 2)), 'three-rates-two-head-window (W/L)')
rec('A9 two-head window rate 1/16', n30, n30 // 16, (1, 1297438039), lambda B: min(B, max(503316480, B // 2)), 'three-rates-two-head-window (W/L)')
rec('A10 rate 1/8, B in [939524096,1147429993]', n30, n30 // 8, (939524096, 1147429993), lambda B: B // 2, 'QuadraticTwoHeadThreshold (L)')
rec('A11 rate 1/16, B in [1.22e9, 1,297,438,041]', n30, n30 // 16, (1220000002, 1297438041), lambda B: B // 2, 'PROGRESS exact two-head window (L)')
rec('A12 rate 1/16, B in [1,565,873,494, 2^31]', n30, n30 // 16, (1565873494, 2 ** 31), lambda B: max(671088640, B // 3), 'ThreeHeadThresholdCurve (L)')
rec('A13 rate<=1/16 dims, B in [2,013,265,923, 2^31]', n30, [2 ** 26, 2 ** 25, 67108863], (2013265923, 2 ** 31),
    lambda B: B // 3, 'DimensionThreeHeadWindow (L)', 'only B with 3(n-j)<=n+2k, k>=max(2,ceil((2n-3j)/2))',
    filt=lambda B, k: 3 * (n30 - B // 3) <= n30 + 2 * k)
rec('A14 quartic ext. B=2,039,086,914, k in [54198367,2^26]', n30, [54198367, 60000000, 2 ** 26], (2039086914, 2039086914),
    lambda B: 679695638, 'QuarticFieldProductionThreshold (L)')
rec('A15 P2 rate 1/16 (B=2^31), 2<=k<=2^26', n30, [2, 1000, 2 ** 20, 2 ** 26], (2 ** 31, 2 ** 31), lambda B: 715827882,
    'TerminalDimensionThreshold (L)')
rec('A16 P1 rates 1/8, 1/16 (B=2^30)', n30, [n30 // 8, n30 // 16], (2 ** 30, 2 ** 30), lambda B: 536870912, 'production evaluator (L)')
rec('A17 B=2,102,772,736, rate 1/16', n30, n30 // 16, (2102772736, 2102772736), lambda B: 700924245, 'full-prize-review (L)')
rec('A18 rate 1/8 LinearFieldTwoLinePhase', n30, n30 // 8, (939524096, 1040187393), lambda B: B // 2, 'LinearFieldTwoLinePhase (L)')
# ---------------- small lengths ----------------
def octagon(B):
    if B == 0: return 0
    if B == 1: return 1
    if B <= 5: return 2
    if B <= 55: return 3
    return None
rec('B1 octagon n=8 rate 1/2 (large char, b=6)', 8, 4, (0, 64), octagon, 'octagon-mca-threshold (L/W)')
rec('B1c octagon chars 3,17,31 (b=7): B=6 -> 2', 8, 4, (6, 6), lambda B: 2, 'octagon-mca-threshold', 'small characteristic')
rec('C1 n=16 budget 3 (all rates)', 16, [8, 4, 2, 1], (3, 3), lambda B: 3, 'sixteen-all-rate-thresholds (C/W)')
rec('C2 n=16 GF(17^32) B=6, rate 1/2', 16, 8, (6, 6), lambda B: 4, 'sixteen-prime-subfield-thresholds')
rec('C2b n=16 GF(17^32) B=6, rates 1/4..1/16', 16, [4, 2, 1], (6, 6), lambda B: 6, 'sixteen-prime-subfield-thresholds')
rec('C3 n=16 k=2 B=111 (Johnson-equality prime)', 16, 2, (111, 111), lambda B: 12, 'JohnsonMcaRealization (L)')
rec('C4 n=16 budget two, all k with k+3<=n', 16, [1, 2, 4, 8, 13], (2, 2), lambda B: 2, 'BudgetTwoMcaBoundary (L)')
rec('D1 n=32 B in [3928630,10518299] rate 1/2', 32, 16, (3928630, 10518299), lambda B: 14, 'FourRateBudget32 (L)', 'B > n^2')
rec('D1b n=32 same, rate 1/4', 32, 8, (3928630, 10518299), lambda B: 23, 'FourRateBudget32 (L)', 'B > n^2')
rec('D1c n=32 same, rates 1/8,1/16 safe', 32, [4, 2], (3928630, 10518299), lambda B: None, 'FourRateBudget32 (L)', 'B > n^2')
rec('E1 n=64 rate 1/8, B in [612012989,2366768981]', 64, 8, (612012989, 2366768981), lambda B: 54, 'BoundaryListMcaSeparation (L)', 'B > n^2')
rec('E2 n=64 rate 1/16 budget 3', 64, 4, (3, 3), lambda B: 3, 'cubic-list-padding (W)')
rec('F1 n=128 B in [1.0994e34,1.7587e35] rate 1/2', 128, 64,
    (10994250290001056506599803605439163, 175865058349821587478617952204192862), lambda B: 62, 'FourRateSmoothMca128 (L)', 'B > n^2')
rec('F1b n=128 same, rates 1/4..1/16 safe', 128, [32, 16, 8],
    (10994250290001056506599803605439163, 175865058349821587478617952204192862), lambda B: None, 'FourRateSmoothMca128 (L)', 'B > n^2')
rec('G1 n=8192 rate 1/16 budget 3', 8192, 512, (3, 3), lambda B: 3, 'norm-one-elliptic-list (L)')
rec('G2 n=16384 rate 1/16 budget 3', 16384, 1024, (3, 3), lambda B: 3, 'two-norm-cosets-list (L)')

def sample_points(lo, hi, rng):
    if hi - lo <= 2000:
        return list(range(lo, hi + 1))
    pts = {lo, hi, lo + 1, hi - 1}
    for _ in range(20000):
        pts.add(rng.randint(lo, hi))
    return sorted(pts)

def main():
    rng = random.Random(7)
    rows = []
    total_pts = 0
    for (label, n, ks, (lo, hi), exact, src, note) in R:
        for k in ks:
            pts = sample_points(lo, hi, rng)
            if label in FILTERS:
                pts = [B for B in pts if FILTERS[label](B, k)]
            bad = []
            fams = set()
            for B in pts:
                ex = exact(B)
                e, which, F = (dhcl_lp(n, k, B) if n >= 1024 else dhcl(n, k, B))
                fams.update(which)
                if e != ex:
                    bad.append((B, ex, e, which))
            total_pts += len(pts)
            status = 'match' if not bad else f'MISMATCH ({len(bad)}/{len(pts)})'
            first_bad = '' if not bad else f'e.g. B={bad[0][0]}: exact {bad[0][1]}, DHCL {bad[0][2]} via {bad[0][3]}'
            rows.append((label, n, k, f'{lo}..{hi}' if lo != hi else str(lo), len(pts), '+'.join(sorted(fams)), status, first_bad, src, note))
    print('| Record | n | k | B | points | DHCL family | result | detail | source | note |')
    print('|---|---:|---:|---|---:|---|---|---|---|---|')
    for r in rows:
        print('| ' + ' | '.join(str(x) for x in r) + ' |')
    print(f'\nTotal budget points tested: {total_pts}')

if __name__ == '__main__':
    main()
