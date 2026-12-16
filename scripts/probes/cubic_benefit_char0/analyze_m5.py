
if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: analyze_m5.py")
    try:
        with open('g32.txt', encoding="utf-8") as _source:
            _g = int(_source.read())
        with open('runs/f32_m5_r13.txt', encoding="utf-8") as _source:
            _rows = [_line for _line in _source if _line.strip()]
    except (OSError, ValueError) as _error:
        _sys.exit(f"usage: analyze_m5.py (run from the directory containing g32.txt and runs/f32_m5_r13.txt: {_error})")
    if not _rows:
        _sys.exit("usage: analyze_m5.py (runs/f32_m5_r13.txt contains no census rows)")

import sys, json, collections
from cb_lib import *
from post import process
from symm import stabilizer
n=32; m=5; p=2013265921; g=int(open('g32.txt').read())
out = process(n, m, p, g, ['runs/f32_m5_r13.txt'], verbose=False)
for mr in sorted(out):
    lst=[z for z in out[mr] if z[1]]
    cnt=collections.Counter(z[0] for z in lst)
    print("m'",mr,"r distribution",dict(cnt))
    for r in sorted(cnt, reverse=True)[:1]:
        sel=[z for z in lst if z[0]==r]
        prof=collections.Counter(tuple(len(s) for s in z[2]) for z in sel)
        print("  r",r,"profiles",dict(prof))
        stabs=collections.Counter()
        for z in sel:
            st=stabilizer([list(s) for s in z[2]], n)
            key=tuple(sorted((t,b) for t,b,_ in st))
            stabs[len(st)]+=1
        print("  stabilizer orders",dict(stabs))
        # which stabilizer elements
        kinds=collections.Counter()
        for z in sel:
            st=stabilizer([list(s) for s in z[2]], n)
            for t,b,perm in st:
                if (t,b)!=(1,0): kinds[(t, b%2==0, perm)]+=1
        print("  nontrivial stabilizer elements (t, b even?, perm):", dict(kinds))
        json.dump([[list(s) for s in z[2]] for z in sel], open(f'ext_n32_m{mr}_r{r}.json','w'))
