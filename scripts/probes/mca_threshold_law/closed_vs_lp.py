"""Compare closed-form family thresholds (dhcl.families) with the exact LP thresholds
(conjecture.lp_family_threshold / T31_threshold) over a grid of budgets at n = 2^30."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: closed_vs_lp.py")

import sys
from conjecture import lp_family_threshold, T31_threshold
from dhcl import families

n = 2 ** 30
grid = [n // 4 + 2, n // 2, 3 * n // 4, n, 5 * n // 4, 3 * n // 2, 7 * n // 4, 2 * n]
todo = {2: ['S4', 'L6'], 4: ['T3', 'Q4', 'L6'], 8: ['T3', 'Q4', 'T31'], 16: ['T3', 'Q4', 'T31']}
for c, names in todo.items():
    k = n // c
    for B in grid:
        F = families(n, k, B)
        out = []
        for name in names:
            if name == 'T31':
                lp = T31_threshold(n, k, B)
            else:
                lp = lp_family_threshold(name, n, k, B, extra_dilations=0)
            cf = F.get(name)
            out.append(f'{name}: LP {lp} CF {cf} {"=" if lp == cf else "DIFF"}')
        print(f'rate 1/{c} B={B}: ' + ' | '.join(out), flush=True)
