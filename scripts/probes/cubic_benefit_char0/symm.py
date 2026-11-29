"""Symmetry groups of configurations: affine maps i -> t i + b (t odd) mapping the unordered
fibre triple to itself (fibres may be permuted)."""
import sys, json
from cb_lib import *

def stabilizer(config, n):
    fib = [frozenset(F) for F in config]
    out = []
    for t in range(1, n, 2):
        for b in range(n):
            img = [frozenset((t * i + b) % n for i in F) for F in fib]
            perm = []
            ok = True
            for I in img:
                if I in fib:
                    perm.append(fib.index(I))
                else:
                    ok = False
                    break
            if ok:
                out.append((t, b, tuple(perm)))
    return out

if __name__ == "__main__":
    n = int(sys.argv[1])
    configs = json.loads(sys.argv[2])
    for c in configs:
        st = stabilizer(c, n)
        print(c, "stabilizer order", len(st), st[:12])
