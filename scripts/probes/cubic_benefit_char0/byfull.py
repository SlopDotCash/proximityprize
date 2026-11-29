import sys, json, collections
from cb_lib import *
from post import process
def table(n, runs, p=2013265921):
    g = primitive_nth_root(n, p)
    best = collections.defaultdict(dict)
    for m, files in runs:
        out = process(n, m, p, g, files, verbose=False)
        for mr, lst in out.items():
            for r, ok, key in lst:
                if not ok: continue
                nf = sum(1 for s in key if len(s) == mr)
                cur = best[mr].get(nf, (0, None))
                if r > cur[0]:
                    best[mr][nf] = (r, [list(s) for s in key])
    for mr in sorted(best):
        row = {nf: best[mr][nf][0] for nf in sorted(best[mr])}
        print(f"n={n} m={mr}: best r by number of full fibres {row}")
    return best
if __name__ == "__main__":
    n = int(sys.argv[1])
    pref = sys.argv[2]
    ms = [int(x) for x in sys.argv[3].split(',')]
    table(n, [(m, [f"runs/{pref}{m}.txt"]) for m in ms])
