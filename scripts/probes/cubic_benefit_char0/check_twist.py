"""Check the twist inequalities of section 4.2/5.1 on every certified configuration:
 for alpha in the semilinear group (i -> t i + b), either alpha maps every fibre to itself, or
 sum_i |S_i cap alpha(S_i)| <= 2m.  Special cases: negation (phi >= beta + 2 when not even,
 using the odd polynomial Omega: <= 2m - 2), sigma (phi_O >= beta), sigma*tau (phi_E >= beta)."""
import sys, json
from cb_lib import *
from post import process

def check(n, m, files):
    p = 2013265921; g = primitive_nth_root(n, p)
    out = process(n, m, p, g, files, verbose=False)
    bad = 0; tot = 0; tight = 0
    for mr, lst in out.items():
        for r, ok, key in lst:
            if not ok: continue
            tot += 1
            fib = [set(s) for s in key]
            for t in range(1, n, 2):
                for b in range(n):
                    img = [set((t * i + b) % n for i in F) for F in fib]
                    if all(I == F for I, F in zip(img, fib)):
                        continue
                    inter = sum(len(F & I) for F, I in zip(fib, img))
                    bound = 2 * mr - (2 if (t == 1 and b == n // 2) else 0)
                    if inter > bound:
                        bad += 1
                        print("VIOLATION", n, mr, key, t, b, inter, bound)
                    elif inter == bound:
                        tight += 1
    print(f"n={n} m-run={m}: {tot} certified classes, all alpha checked; violations {bad}; tight cases {tight}")

if __name__ == "__main__":
    # Refuse a check that cannot see anything: no input file printed
    # "violations 0" for zero certified classes, and an n that is not
    # a power of two dividing p-1 = 15*2^27 tracebacked on an assert
    # in primitive_nth_root.
    if len(sys.argv) < 4:
        sys.exit("usage: check_twist.py n m file1 [file2 ...]")
    if not all(x.isascii() and x.isdigit() for x in sys.argv[1:3]):
        sys.exit("usage: check_twist.py n m file1 [file2 ...]")
    try:
        n = int(sys.argv[1]); m = int(sys.argv[2])
    except ValueError:
        sys.exit(f"n and m must be integers, got {sys.argv[1:3]!r}")
    if n < 4 or n & (n - 1) or n > 2 ** 27:
        sys.exit(f"n must be a power of two in [4, 2^27], got {n}")
    if m < 0:
        sys.exit(f"m must be non-negative, got {m}")
    import os
    for fn in sys.argv[3:]:
        if not os.path.isfile(fn):
            sys.exit(f"cannot read input file: {fn}")
    try:
        check(n, m, sys.argv[3:])
    except (OSError, ValueError) as error:
        sys.exit(str(error))
