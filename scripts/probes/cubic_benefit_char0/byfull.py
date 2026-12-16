import sys, json, collections, os
from cb_lib import *
from post import process
def table(n, runs, p=2013265921):
    g = primitive_nth_root(n, p)
    best = collections.defaultdict(dict)
    for m, files in runs:
        try:
            out = process(n, m, p, g, files, verbose=False)
        except (OSError, ValueError) as error:
            sys.exit(str(error))
        certified = 0
        for mr, lst in out.items():
            for r, ok, key in lst:
                if not ok: continue
                certified += 1
                nf = sum(1 for s in key if len(s) == mr)
                cur = best[mr].get(nf, (0, None))
                if r > cur[0]:
                    best[mr][nf] = (r, [list(s) for s in key])
        if not certified:
            sys.exit(f"n={n} m={m}: no certified configurations in {files}")
    for mr in sorted(best):
        row = {nf: best[mr][nf][0] for nf in sorted(best[mr])}
        print(f"n={n} m={mr}: best r by number of full fibres {row}")
    return best
if __name__ == "__main__":
    # Refuse parameters under which the table would be empty or bogus:
    # no/extra arguments, a non-power-of-two n (the fixed prime
    # 2013265921 = 15*2^27+1 has no root of order n > 2^27), duplicate
    # or negative degrees, and missing/empty run files -- all checked
    # before any table row prints.
    if len(sys.argv) != 4:
        sys.exit("usage: byfull.py n pref m1[,m2,...]")
    try:
        n = int(sys.argv[1])
        ms = [int(x) for x in sys.argv[3].split(',')]
    except ValueError:
        sys.exit(f"n and degrees must be integers, got {sys.argv[1:]!r}")
    if n < 2 or n > 2**27 or n & (n - 1):
        sys.exit(f"n must be a power of two in [2, 2^27], got {n}")
    if any(m < 0 for m in ms) or len(set(ms)) != len(ms):
        sys.exit(f"degrees must be non-negative and distinct, got {ms}")
    pref = sys.argv[2]
    if not pref or pref in (".", "..") or "/" in pref or "\\" in pref:
        print("usage: byfull.py n pref m1[,m2,...] (pref is a run-file name prefix under runs/, without path separators)", file=sys.stderr)
        sys.exit(2)
    for m in ms:
        path = f"runs/{pref}{m}.txt"
        if not os.path.isfile(path) or not os.path.getsize(path):
            sys.exit(f"input file is missing or empty: {path}")
    table(n, [(m, [f"runs/{pref}{m}.txt"]) for m in ms])
