"""Summary tables for the report: n = 16 scans and n = 32 runs."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: summary_tables.py")

import json, glob, math
from collections import Counter, defaultdict
from common import *
from invariants import invariants
n = 16; cyc = Cyc(n)
try:
    with open('scan16_a.json', encoding="utf-8") as _source:
        _scan_a = json.load(_source)
    with open('scan16_b.json', encoding="utf-8") as _source:
        _scan_b = json.load(_source)
except (OSError, ValueError) as _error:
    _sys.exit(f"usage: summary_tables.py (run from the directory containing scan16_a.json and scan16_b.json: {_error})")
if not isinstance(_scan_a, list) or not isinstance(_scan_b, list) or not (_scan_a or _scan_b):
    _sys.exit("usage: summary_tables.py (scan16_a.json and scan16_b.json must be lists with rows between them)")
_inv_files = sorted(glob.glob('out32/p*_d5_inv.json'))
if not _inv_files:
    _sys.exit("usage: summary_tables.py (no out32/p*_d5_inv.json files: nothing to summarise for n=32)")
rows = _scan_a + _scan_b
print("n=16 accidental classes (mod dihedral):")
print("p d classes caseI caseII ramified J(nu)={+-1}&vp=2 (caseI) theta: J={+-1} / theta=0 (caseII) T={+-1}")
for r in rows:
    if not r['acc_classes']: continue
    p, d, g = r['p'], r['d'], r['g']
    c = Counter()
    for cl in r['acc_classes']:
        A, B, C = [tuple(S) for S in cl]
        inv = invariants(p, n, g, A, B, C, cyc)
        c[inv['case']] += 1
        if (inv['e0'], inv['einf']) != (1, 1): c['ram'] += 1
        if inv['case'] == 'I' and inv['J_nu'] == [1, n-1] and inv['vp_N_nu'] == 2: c['nuok'] += 1
        if inv['case'] == 'II':
            if inv['theta_zero_char0']: c['th0'] += 1
            elif inv['J_theta'] == [1, n-1]: c['thok'] += 1
        if inv['T'] == [1, n-1]: c['Tok'] += 1
    print(p, d, len(r['acc_classes']), c['I'], c['II'], c['ram'], c['nuok'], f"{c['thok']}/{c['th0']}", c['Tok'])
print()
print("n=32 runs:")
for fn in _inv_files:
    rr = json.load(open(fn))
    c = Counter()
    for x in rr:
        c[x['case']] += 1
        if (x['e0'], x['einf']) != (1, 1): c['ram'] += 1
        if x['case'] == 'I':
            c['J=+-1' if x['J_nu'] == [1, 31] else 'J>+-1'] += 1
            c['vp=2' if x['vp_N_nu'] == 2 else 'vp>2'] += 1
        if x['case'] == 'II':
            c['th0' if x['theta_zero_char0'] else ('thJ=+-1' if x['J_theta'] == [1, 31] else 'thJ>+-1')] += 1
        if x['T'] == [1, 31]: c['T=+-1'] += 1
    print(fn, len(rr), dict(c))
