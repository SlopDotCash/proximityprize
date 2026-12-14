"""Structure of the extra root b of a defect-1 fibre adjacent to a full fibre (one-full (5,4,4)
classes on mu_32, K = Q(zeta_32), class number 1).

Facts used (PROVED in the report, section 9.2): N(b) = 1 and |sigma(b)| = 1 for every embedding,
the denominator ideal of b is a single prime q (here), and b is not a unit.  Hence
(b) = conj(q)/q, and with q = (pi) principal, b = eps * conj(pi)/pi with eps a unit of absolute
value 1 at every embedding, i.e. a root of unity zeta^k.  This script finds such pi exactly:
LLL on the ideal lattice q (power-basis coordinates are orthogonal for the canonical norm in a
2-power cyclotomic field), picks a short vector of norm +-q, and verifies b * pi = zeta^k conj(pi)
exactly.  It then lists X(b) = {x in mu_32 : x - b lies in the coset of the S-units (S = {2})
containing the test points}, i.e. the x with  x pi - zeta^k conj(pi)  an S-unit (norm +-2^e).
usage: python3 explore_pi.py
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: explore_pi.py")

import json, os
from fractions import Fraction
from check_modq import exact_elements, norm, den_lcm, roots_mod, N_, H

def mul(a, b):
    """product in Z[z]/(z^H + 1), coefficient lists"""
    out = [0] * H
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y == 0:
                continue
            k = i + j
            if k < H:
                out[k] += x * y
            else:
                out[k - H] -= x * y
    return out

def conj(a):
    """complex conjugation z -> z^{-1} = -z^{H-1}"""
    out = [0] * H
    out[0] = a[0]
    for i in range(1, H):
        out[H - i] -= a[i]
    return out

def zpow(k):
    k %= N_
    out = [0] * H
    if k < H:
        out[k] = 1
    else:
        out[k - H] = -1
    return out

def lll(B, delta=Fraction(3, 4)):
    B = [list(map(int, r)) for r in B]
    n = len(B)
    def dot(u, v):
        return sum(x * y for x, y in zip(u, v))
    def gs(B):
        Bs = []
        mu = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            v = [Fraction(x) for x in B[i]]
            for j in range(i):
                mu[i][j] = Fraction(dot(B[i], Bs[j])) / dot(Bs[j], Bs[j]) if any(Bs[j]) else Fraction(0)
                v = [a - mu[i][j] * b for a, b in zip(v, Bs[j])]
            Bs.append(v)
        return Bs, mu
    Bs, mu = gs(B)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                B[k] = [a - q * b for a, b in zip(B[k], B[j])]
                Bs, mu = gs(B)
        if dot(Bs[k], Bs[k]) >= (delta - mu[k][k - 1] ** 2) * dot(Bs[k - 1], Bs[k - 1]):
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bs, mu = gs(B)
            k = max(k - 1, 1)
    return B

def is_two_power(x):
    x = abs(x)
    if x == 0 or x.denominator != 1:
        return x != 0 and x.numerator == 1 and (x.denominator & (x.denominator - 1)) == 0
    v = x.numerator
    return v & (v - 1) == 0

def main():
    cfgs = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sel544.json')))
    for S1, S2, S3 in cfgs:
        b, g, lam, mu = exact_elements(S1, S2, S3)
        print(f"config {S1} {S2} {S3}")
        for name, el in (("b", b), ("g", g)):
            q = den_lcm(el)
            if (q - 1) % N_ != 0:
                print(f"  {name}: denominator {q} has residue degree > 1, skipped")
                continue
            # the prime at which el is infinite
            for w in roots_mod(q, N_):
                el0 = [c * q for c in el]
                val = sum((c.numerator % q) * pow(c.denominator, q - 2, q) * pow(w, j, q) for j, c in enumerate(el0)) % q
                if val != 0:
                    break
            basis = [[q] + [0] * (H - 1)] + [[(-pow(w, i, q)) % q if j == 0 else (1 if j == i else 0) for j in range(H)] for i in range(1, H)]
            red = lll(basis)
            # find a vector of norm +-q among reduced vectors and short combinations
            cands = sorted(red, key=lambda v: sum(x * x for x in v))
            found = None
            for v in cands:
                Nv = norm([Fraction(x) for x in v])
                if abs(Nv) == q:
                    found = v
                    break
            if found is None:
                for i in range(len(cands)):
                    for j in range(i + 1, len(cands)):
                        for s in (1, -1):
                            v = [x + s * y for x, y in zip(cands[i], cands[j])]
                            if abs(norm([Fraction(x) for x in v])) == q:
                                found = v; break
                        if found: break
                    if found: break
            if found is None:
                print(f"  {name}: no generator found among short vectors")
                continue
            pi = found
            # b * pi == zeta^k conj(pi) ?
            bpi = mul([Fraction(c) for c in el], [Fraction(x) for x in pi])
            cp = conj(pi)
            ks = [k for k in range(N_) if all(Fraction(x) == y for x, y in zip(mul(zpow(k), cp), bpi))]
            nz = sum(1 for x in pi if x)
            print(f"  {name}: denominator {q}; generator pi of the prime (||pi||^2 = {sum(x*x for x in pi)}, "
                  f"{nz} nonzero coefficients) = {pi}")
            print(f"     {name} * pi = zeta^k * conj(pi) for k in {ks}")
            if ks:
                k = ks[0]
                X = []
                for x in range(N_):
                    val = [a - c for a, c in zip(mul(zpow(x), pi), mul(zpow(k), cp))]
                    Nv = norm([Fraction(c) for c in val])
                    if Nv != 0 and is_two_power(Nv):
                        X.append(x)
                tag = {name: "test fibre"}
                test = S3 if name == "b" else S2
                print(f"     X({name}) = {{x : x pi - zeta^k conj(pi) is an S-unit}} = {X} ({len(X)} points); "
                      f"contains the test fibre {sorted(test)}: {set(test) <= set(X)}")

if __name__ == "__main__":
    main()
