import sys, json, collections
from cb_lib import *
from post import process
from symm import stabilizer
def run(n, m, files, p=2013265921):
    g = primitive_nth_root(n, p)
    out = process(n, m, p, g, files, verbose=False)
    for mr in sorted(out):
        lst = [z for z in out[mr] if z[1]]
        byr = collections.defaultdict(list)
        for z in lst: byr[z[0]].append(z)
        for r in sorted(byr, reverse=True):
            sel = byr[r]
            stab = collections.Counter()
            sig = 0
            for z in sel:
                st = stabilizer([list(s) for s in z[2]], n)
                stab[len(st)] += 1
                if any(t == 1 + n // 2 and b % 2 == 0 for t, b, perm in st):
                    sig += 1
            prof = collections.Counter(tuple(len(s) for s in z[2]) for z in sel)
            print(f"n={n} m'={mr} r={r}: {len(sel)} classes; profiles {dict(prof)}; stabilizer orders {dict(stab)}; with sigma-type element (t=1+n/2, b even): {sig}")
if __name__ == "__main__":
    n, m = int(sys.argv[1]), int(sys.argv[2])
    run(n, m, sys.argv[3:])
