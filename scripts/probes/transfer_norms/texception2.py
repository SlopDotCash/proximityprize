"""Is kE the image of E under a Moebius map over F_97 (which would explain k in T)?"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: texception2.py")

import itertools
n, p = 32, 97
g = None
for h in range(2, p):
    gg = pow(h, (p-1)//n, p)
    if pow(gg, n//2, p) != 1: g = gg; break
pt = lambda e: pow(g, e, p)
inv = lambda x: pow(x, p-2, p)
def mobius_from(z, w):
    # Moebius map sending z1,z2,z3 -> w1,w2,w3 via cross ratios; return function
    z1, z2, z3 = z; w1, w2, w3 = w
    def cr(a, b, c, x):  # (x-a)(b-c)/((x-c)(b-a))
        return (x - a) * (b - c) % p, (x - c) * (b - a) % p
    def M(x):
        # solve cr(w;y) = cr(z;x) for y
        nu, de = cr(z1, z2, z3, x)
        if de == 0: return None
        t = nu * inv(de) % p
        # (y-w1)(w2-w3) = t (y-w3)(w2-w1)  ->  y [(w2-w3) - t(w2-w1)] = w1(w2-w3) - t w3 (w2-w1)
        a = ((w2 - w3) - t * (w2 - w1)) % p
        b = (w1 * (w2 - w3) - t * w3 * (w2 - w1)) % p
        if a == 0: return None
        return b * inv(a) % p
    return M
E = ((0, 1, 2, 13, 17, 21), (3, 5, 18, 19, 23, 25), (9, 11, 15, 16, 29, 31)); k = 3
kE = tuple(tuple(sorted(k*e % n for e in S)) for S in E)
found = 0
for perm in itertools.permutations(range(3)):
    tgt = [kE[i] for i in perm]
    A = [pt(e) for e in E[0]]
    for imgs in itertools.permutations([pt(e) for e in tgt[0]], 3):
        M = mobius_from(A[:3], imgs)
        ok = True
        for X, Y in zip(E, tgt):
            Ys = set(pt(e) for e in Y)
            for e in X:
                y = M(pt(e))
                if y not in Ys: ok = False; break
            if not ok: break
        if ok: found += 1; print("Moebius map found for fibre order", perm)
print("Moebius maps E -> 3E found:", found)
