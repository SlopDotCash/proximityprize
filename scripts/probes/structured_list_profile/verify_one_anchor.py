#!/usr/bin/env python3
"""End-to-end check of the one-anchor (K = 1) construction at small size.
n = s*h, k = (|T|-1)*h; T ranges over |T|-subsets of quotient exponents avoiding 0 and s/2 (fibres +-1);
H vanishes on h-1 sites of the fibre -1; the whole fibre +1 gets the value of one signed mode.
We count every candidate codeword f_T that agrees with the centre on >= (|T|+2)h - 1 + h sites, and
compare with the mode population predicted by the in-tree counter."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: verify_one_anchor.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")

import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent)); sys.dont_write_bytecode = True
from probe_oriented_fiber_lists import oriented_counter
from probe_reciprocal_fiber_lists import signature_of
from itertools import combinations
from collections import Counter

def check(s, size, h, p):
    n = s * h
    assert (p - 1) % n == 0
    g = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) != 1)
    w = pow(g, (p - 1) // n, p)           # order n
    xs = [pow(w, i, p) for i in range(n)]
    u = pow(w, h, p)                       # order s, quotient generator: x^h = u^{i mod s}
    lab = lambda i: i % s                  # x_i^h = w^{ih} = u^i
    # predicted populations: signed mode = (signature, exponent sum mod 2s)
    modes = Counter()
    for T in combinations([j for j in range(1, s) if j != s // 2], size):
        modes[(signature_of(set(T), s), sum(T) % (2 * s))] += 1
    (sig, esum), pop = modes.most_common(1)[0]
    r0 = esum % s
    # H: vanish on h-1 sites of fibre -1 (label s/2)
    fib_minus = [i for i in range(n) if lab(i) == s // 2]
    fib_plus = [i for i in range(n) if lab(i) == 0]
    Hroots = fib_minus[:h - 1]
    def Hval(x):
        v = 1
        for i in Hroots:
            v = v * (x - xs[i]) % p
        return v
    def L(T, y):
        v = 1
        for j in T:
            v = v * (y - pow(u, j, p)) % p
        return v
    Tmode = [T for T in combinations([j for j in range(1, s) if j != s // 2], size)
             if signature_of(set(T), s) == sig and sum(T) % (2 * s) == esum]
    assert len(Tmode) == pop
    c = L(Tmode[0], 0)
    vmode = L(Tmode[0], 1)
    assert all(L(T, 1) == vmode for T in Tmode), "mode does not fix L_T(1)"
    def centre(i):
        x = xs[i]; y = pow(x, h, p)
        if i in Hroots:
            return 0
        if lab(i) == 0:
            return Hval(x) * ((1 + c - vmode) % p) % p
        return Hval(x) * ((pow(y, size, p) + c) % p) * pow(y, p - 2, p) % p
    cen = [centre(i) for i in range(n)]
    def fT(T, i):
        x = xs[i]; y = pow(x, h, p)
        return Hval(x) * ((pow(y, size, p) + c - L(T, y)) % p) * pow(y, p - 2, p) % p
    need = (size + 2) * h - 1
    good = 0
    for T in combinations([j for j in range(1, s) if j != s // 2], size):
        if L(T, 0) != c:
            continue
        agr = sum(1 for i in range(n) if fT(T, i) == cen[i])
        if agr >= need:
            good += 1
    k = (size - 1) * h
    print(f"s={s} |T|={size} h={h} n={n} k={k} p={p}: predicted mode population {pop}, "
          f"codewords with >= {need} = k+3h-1 agreements: {good}  (errors <= {n-need})")
    sys.stdout.flush()
    return pop, good

if __name__ == "__main__":
    check(16, 9, 2, 97)     # rate 1/2
    check(16, 9, 3, 97)     # h = 3 not a power of two, but the identity only needs mu_s; n = 48 | 96
    check(16, 5, 2, 97)     # rate 1/4 (|T| = m+1 = 5, k = 4h)
    check(16, 5, 3, 97)     # rate 1/4, h = 3
