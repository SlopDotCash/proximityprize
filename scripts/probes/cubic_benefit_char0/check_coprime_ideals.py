"""Lemma 9.2 (iii) at the level of prime ideals: for every non-ramified one-full (5,4,4) class of
mu_32 whose extra roots b, g have rational denominators sharing a prime p, check that no prime
ideal above p makes both b and g infinite.  Degree-1 primes (p = 1 mod 32): evaluate at each of
the 16 roots of z^16 + 1 mod p.  Higher residue degree: work in F_p[z]/(f) for each irreducible
factor f of z^16 + 1 mod p (factor found by gcd with z^(p^d) - z).
usage: python3 check_coprime_ideals.py
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: check_coprime_ideals.py")

from math import gcd
from fractions import Fraction
from cb_lib import primitive_nth_root
from post import process
from check_modq import exact_elements, den_lcm, N_, H
from explore_pi import zpow

def pmod_poly(a, f, p):
    a = [x % p for x in a]
    while len(a) >= len(f):
        if a[-1] == 0:
            a.pop(); continue
        c = a[-1] * pow(f[-1], p - 2, p) % p
        sh = len(a) - len(f)
        for i, y in enumerate(f):
            a[sh + i] = (a[sh + i] - c * y) % p
        a.pop()
    while a and a[-1] == 0:
        a.pop()
    return a

def pmul(a, b, p):
    out = [0] * (len(a) + len(b) - 1) if a and b else []
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % p
    return out

def pgcd(a, b, p):
    while b:
        a, b = b, pmod_poly(a, b, p)
    if a:
        inv = pow(a[-1], p - 2, p); a = [x * inv % p for x in a]
    return a

def ppow_mod(base, e, f, p):
    r = [1]; base = pmod_poly(base, f, p)
    while e:
        if e & 1: r = pmod_poly(pmul(r, base, p), f, p)
        base = pmod_poly(pmul(base, base, p), f, p); e >>= 1
    return r

def factors_cyclo(p):
    """irreducible factors of z^H + 1 over F_p (equal degree d = ord of p mod 2H)"""
    f = [1] + [0] * (H - 1) + [1]
    d = 1
    while pow(p, d, N_) != 1: d += 1
    # equal-degree factorisation by random splitting (Cantor-Zassenhaus), p odd
    import random
    facs, todo = [], [f]
    while todo:
        g = todo.pop()
        if len(g) - 1 == d:
            facs.append(g); continue
        while True:
            a = [random.randrange(p) for _ in range(len(g) - 1)]
            t = ppow_mod(a, (p ** d - 1) // 2, g, p)
            t = t[:] if t else [0]
            t[0] = (t[0] - 1) % p
            h = pgcd(g, pmod_poly(t, g, p) or [0], p) if any(t) else []
            if h and 1 < len(h) < len(g):
                q = g[:]  # divide g by h
                quo = []
                rem = g[:]
                # polynomial division
                dq = [0] * (len(g) - len(h) + 1)
                while len(rem) >= len(h) and any(rem):
                    c = rem[-1] * pow(h[-1], p - 2, p) % p
                    sh = len(rem) - len(h); dq[sh] = c
                    for i, y in enumerate(h): rem[sh + i] = (rem[sh + i] - c * y) % p
                    while rem and rem[-1] == 0: rem.pop()
                todo += [h, dq]
                break
    return facs, d

def infinite_at(el, p, f):
    """el (rational coords) infinite at the prime (p, f(z))?  el = el0 / p^e with el0 p-integral"""
    e = 0
    while any(c.denominator % p ** (e + 1) == 0 for c in el): e += 1
    if e == 0: return False
    el0 = [c * p ** e for c in el]
    v = [(c.numerator % p) * pow(c.denominator % p, p - 2, p) % p for c in el0]
    return bool(pmod_poly(v, f, p))

def main():
    n, m, P = 32, 5, 2013265921
    g = primitive_nth_root(n, P)
    out = process(n, m, P, g, ["runs/k32_m5_r13.txt"], verbose=False)
    cls = [z for z in out[5] if z[1] and tuple(len(s) for s in z[2]) == (5, 4, 4)]
    checked = viol = 0
    for r, ok, (S1, S2, S3) in cls:
        try:
            b, gg, lam, mu = exact_elements(list(S1), list(S2), list(S3))
        except AssertionError:
            continue
        if any(all(Fraction(x) == y for x, y in zip(zpow(j), el)) for el in (b, gg) for j in range(N_)):
            continue
        common = gcd(den_lcm(b), den_lcm(gg))
        if common == 1:
            continue
        for p in [q for q in range(3, common + 1, 2) if common % q == 0 and all(q % d for d in range(3, int(q**0.5)+1, 2))]:
            facs, d = factors_cyclo(p)
            both = [i for i, f in enumerate(facs) if infinite_at(b, p, f) and infinite_at(gg, p, f)]
            ib = [i for i, f in enumerate(facs) if infinite_at(b, p, f)]
            ig = [i for i, f in enumerate(facs) if infinite_at(gg, p, f)]
            checked += 1
            viol += bool(both)
            print(f"{list(S1)} {list(S2)} {list(S3)}: common rational prime {p} (residue degree {d}, "
                  f"{len(facs)} primes): b infinite at {ib}, g infinite at {ig}, both at {both}")
    print(f"checked {checked} shared rational primes, violations of (iii): {viol}")

if __name__ == "__main__":
    main()
