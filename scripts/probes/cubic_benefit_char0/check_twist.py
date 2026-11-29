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
    n = int(sys.argv[1]); m = int(sys.argv[2])
    check(n, m, sys.argv[3:])
