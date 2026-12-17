"""Symmetry groups of configurations: affine maps i -> t i + b (t a unit modulo n) mapping the unordered
fibre triple to itself (fibres may be permuted)."""
import sys, json
from math import gcd

def stabilizer(config, n):
    fib = [frozenset(F) for F in config]
    out = []
    for t in range(1, n):
        if gcd(t, n) != 1:
            continue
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
    if len(sys.argv) != 3:
        sys.exit("usage: symm.py n CONFIGS_JSON")
    try:
        n = int(sys.argv[1])
        configs = json.loads(sys.argv[2])
    except (ValueError, RecursionError) as e:
        sys.exit(f"invalid argument: {e}")
    if n < 2:
        sys.exit("n must be at least 2")
    if not isinstance(configs, list) or not configs:
        sys.exit("configs must be a non-empty JSON list")
    for c in configs:
        if not isinstance(c, list) or len(c) != 3:
            sys.exit("each configuration must have exactly three fibres")
        for fibre in c:
            if (not isinstance(fibre, list)
                    or any(not isinstance(i, int) or isinstance(i, bool)
                           or not 0 <= i < n for i in fibre)
                    or len(set(fibre)) != len(fibre)):
                sys.exit(f"fibre must be distinct exponents in [0, {n}): {fibre!r}")
        if len(set(map(frozenset, c))) != 3:
            sys.exit("the three fibres must be distinct")
    for c in configs:
        st = stabilizer(c, n)
        print(c, "stabilizer order", len(st), st[:12])
