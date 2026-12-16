"""Check the partial-fibre parity inequality (section 5.1) on certified configurations:
for every ordering (S1, S2, S3) of the fibres and both parity classes C (even/odd exponents) of
test points: with h = 1_S1 - 1_S2, w(a) = h(a) - h(a + n/2) on the other class, deg Phi =
(1/2) sum |w|, u = m - |S1|, v = m - |S2|:
     |S3 cap C| <= deg Phi + u + v    or    deg Phi <= u + v."""
import sys, itertools
from cb_lib import *
from post import process

def check(n, m, files):
    p = 2013265921; g = primitive_nth_root(n, p)
    out = process(n, m, p, g, files, verbose=False)
    tot = bad = tight = 0
    for mr, lst in out.items():
        for r, ok, key in lst:
            if not ok: continue
            fib = [set(s) for s in key]
            for perm in itertools.permutations(range(3)):
                S1, S2, S3 = (fib[i] for i in perm)
                u, v = mr - len(S1), mr - len(S2)
                for par in (0, 1):
                    other = [a for a in range(n) if a % 2 != par]
                    h = lambda a: (a in S1) - (a in S2)
                    degPhi = sum(abs(h(a) - h((a + n // 2) % n)) for a in other) // 2
                    c = sum(1 for x in S3 if x % 2 == par)
                    tot += 1
                    if not (c <= degPhi + u + v or degPhi <= u + v):
                        bad += 1
                        print("VIOLATION", n, mr, key, perm, par, c, degPhi, u, v)
                    elif c == degPhi + u + v:
                        tight += 1
    if tot == 0:
        sys.exit(f"n={n} run m={m}: no certified configurations checked; refusing a vacuous pass")
    print(f"n={n} run m={m}: {tot} (configuration, ordering, parity) checks, violations {bad}, tight {tight}")
    if bad:
        sys.exit(1)

if __name__ == "__main__":
    if len(sys.argv) < 4:
        sys.exit("usage: check_partial_parity.py n m FILE [FILE ...]")
    if not all(x.isascii() and x.isdigit() for x in sys.argv[1:3]):
        sys.exit("usage: check_partial_parity.py n m FILE [FILE ...]")
    try:
        n, m = int(sys.argv[1]), int(sys.argv[2])
    except ValueError:
        sys.exit("n and m must be integers")
    if n < 2 or n > 2**27 or n & (n - 1):
        sys.exit("n must be a power of two in [2, 2^27] dividing the search prime minus 1")
    if m < 1:
        sys.exit("m must be positive")
    import os
    for f in sys.argv[3:]:
        if not os.path.isfile(f):
            sys.exit(f"not a file: {f}")
    try:
        check(n, m, sys.argv[3:])
    except (OSError, ValueError) as error:
        sys.exit(f"invalid parity run: {error}")
