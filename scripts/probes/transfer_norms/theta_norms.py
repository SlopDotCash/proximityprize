"""v_p(N(theta)) for accidental Case-II pencils (n = 16 scans and n = 32 runs)."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: theta_norms.py")

import json, glob
import sys as _sys
try:
    with open('scan16_a.json', encoding="utf-8") as _source:
        _scan_a = json.load(_source)
    with open('scan16_b.json', encoding="utf-8") as _source:
        _scan_b = json.load(_source)
except (OSError, ValueError) as _error:
    _sys.exit(f"usage: theta_norms.py (run from the directory containing scan16_a.json and scan16_b.json: {_error})")
_inv_files = sorted(glob.glob('out32/p*_d5_inv.json'))
if (not isinstance(_scan_a, list) or not isinstance(_scan_b, list) or not (_scan_a or _scan_b)
        or not _inv_files):
    _sys.exit("usage: theta_norms.py (scan fixtures must be lists with rows and out32/p*_d5_inv.json files must exist)")
from collections import Counter
from common import *
from invariants import invariants, theta_elt, vp
out = Counter()
cyc16 = Cyc(16)
for r in _scan_a + _scan_b:
    for cl in r['acc_classes']:
        A, B, C = [tuple(S) for S in cl]
        inv = invariants(r['p'], 16, r['g'], A, B, C, cyc16, want_T=False)
        if inv['case'] != 'II' or inv['theta_zero_char0']: continue
        N = cyc16.norm(theta_elt(cyc16, A, B, C))
        out[(16, r['p'], vp(abs(N), r['p']))] += 1
cyc32 = Cyc(32)
for fn in _inv_files:
    p = int(fn.split('/p')[1].split('_')[0])
    for x in json.load(open(fn)):
        if x['case'] != 'II' or x['theta_zero_char0']: continue
        A, B, C = [tuple(S) for S in x['cls']]
        N = cyc32.norm(theta_elt(cyc32, A, B, C))
        out[(32, p, vp(abs(N), p))] += 1
for k, v in sorted(out.items()): print("n=%d p=%d v_p(N(theta))=%s" % k, "->", v)
