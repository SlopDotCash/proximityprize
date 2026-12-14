"""Bracket consistency: where the tree only proves an interval for e*, DHCL must lie inside it.
Also prints DHCL predictions for a few budgets without tree values."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: test_brackets.py")

import random
from dhcl import dhcl_lp

n = 2 ** 30
rng = random.Random(3)
rows = []
def chk(label, k, Bs, lo_f, hi_f, src):
    bad = 0
    ex = None
    for B in Bs:
        e, w, F = dhcl_lp(n, k, B)
        lo, hi = lo_f(B), hi_f(B)
        if not (lo <= e <= hi):
            bad += 1
            ex = (B, e, lo, hi)
    rows.append((label, k, len(Bs), 'inside' if bad == 0 else f'OUTSIDE {bad}', ex, src))

def pts(a, b, m=400):
    s = {a, b}
    for _ in range(m):
        s.add(rng.randint(a, b))
    return sorted(s)

k16 = n // 16
chk('rate 1/16, B in [1,454,025,385, 1,565,873,493]: {671088639, 671088640}', k16, pts(1454025385, 1565873493),
    lambda B: 671088639, lambda B: 671088640, 'ThreeHeadDeficitWindow (L)')
chk('rate 1/16, B=1.4e9: [671088637, 671088640]', k16, [1400000000], lambda B: 671088637, lambda B: 671088640, 'rate-sixteenth plateau table')
chk('rate 1/16, B=1.35e9: [671088612, 671088640]', k16, [1350000000], lambda B: 671088612, lambda B: 671088640, 'same')
chk('rate 1/16, B=1,342,177,280: [671078064, 671088640]', k16, [1342177280], lambda B: 671078064, lambda B: 671088640, 'same')
chk('rate 1/16, B=1.33e9: [664999976, 665000000]', k16, [1330000000], lambda B: 664999976, lambda B: 665000000, 'same')
chk('rate 1/16, B in [1,220,000,050, 1,332,920,935]: [B/2-24, B/2]', k16, pts(1220000050, 1332920935),
    lambda B: B // 2 - 24, lambda B: B // 2, 'DegreeTenDeficitWindow (L)')
chk('rate 1/16, B in [1,220,000,060, 1,334,507,755]: [B/2-29, B/2]', k16, pts(1220000060, 1334507755),
    lambda B: B // 2 - 29, lambda B: B // 2, 'DegreeTenDeficitWindow (L)')
for k in (2, 1000, 71582790):
    chk(f'P2 (B=2^31) dimension {k}: [715827881, 715827882] through k<=71,582,790', k, [2 ** 31],
        lambda B: 715827881, lambda B: 715827882, 'three-head-marked-fibers')
for k in (73688168, 76695848):
    chk(f'P2 dimension {k}: [715827878, 715827882]', k, [2 ** 31], lambda B: 715827878, lambda B: 715827882, 'three-head-successor-incidence')
cells = [(2, 2 ** 30, 268435457, 313174699), (4, 2 ** 30, 447392428, 480946859), (2, 2 ** 31, 313250001, 380283564),
         (4, 2 ** 31, 534425001, 553648129), (8, 2 ** 31, 671088640, 679477248)]
for c, B, lo, hi in cells:
    chk(f'benchmark cell rate 1/{c}, B={B}: [{lo}, {hi}]', n // c, [B], lambda B, lo=lo: lo, lambda B, hi=hi: hi, 'full-prize-review table')
# exact M value: P1 rate 1/4, M(447,392,427) = 894,784,856  <=>  e*(894,784,855) <= 447,392,427 < e*(894,784,856)
e1, _, _ = dhcl_lp(n, n // 4, 894784855); e2, _, _ = dhcl_lp(n, n // 4, 894784856)
rows.append(('P1 rate 1/4 M(447392427)=894784856', n // 4, 2, 'consistent' if (e1 <= 447392427 < e2) else 'INCONSISTENT', (e1, e2), 'quarter rate exact count'))

print('| Check | k | points | result | example | source |')
print('|---|---:|---:|---|---|---|')
for r in rows:
    print('| ' + ' | '.join(str(x) for x in r) + ' |')

print('\nPredictions without tree values:')
for label, k, B in [('rate 1/2, B=2h+2', n // 2, n // 2 + 2), ('rate 1/2, B=4h-1', n // 2, n - 1),
                    ('rate 1/8, p=459*2^150+1 (B=1925185536)', n // 8, 1925185536),
                    ('rate 1/4, B=3n/2', n // 4, 3 * n // 2), ('rate 1/8, B=3n/2', n // 8, 3 * n // 2),
                    ('rate 1/2, B=3n/2', n // 2, 3 * n // 2), ('rate 1/16, B=1.5e9', n // 16, 1500000000)]:
    e, w, F = dhcl_lp(n, k, B)
    print(f'  {label}: DHCL e* = {e} via {w}')
