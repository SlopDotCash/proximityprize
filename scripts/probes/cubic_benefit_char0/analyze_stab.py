import sys, json, collections
from post import validate_map_inputs

if __name__ == "__main__":
    _args = validate_map_inputs(sys.argv[1:], "analyze_stab.py")

from cb_lib import *
from post import process
from symm import stabilizer
def run(n, m, files, p=2013265921):
    g = primitive_nth_root(n, p)
    try:
        out = process(n, m, p, g, files, verbose=False)
    except (OSError, ValueError) as error:
        sys.exit(str(error))
    reported = 0
    lines = []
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
            lines.append(f"n={n} m'={mr} r={r}: {len(sel)} classes; profiles {dict(prof)}; stabilizer orders {dict(stab)}; with sigma-type element (t=1+n/2, b even): {sig}")
            reported += len(sel)
    if not reported:
        sys.exit(f"n={n} m={m}: no certified configurations in {files}")
    for line in lines:
        print(line)
if __name__ == "__main__":
    run(*_args)
