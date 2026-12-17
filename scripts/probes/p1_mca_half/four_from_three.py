#!/usr/bin/env python3
"""From three-full-fibre pencil hits, detect four-full-fibre pencils (M_31 = n-4 configs).

A HIT line "HIT a1 a2 a3 maskZ maskP maskV" names three disjoint full fibres of one degree-m
pencil on mu_n over F_p.  A four-fibre pencil is a pencil line carrying >= 4 full fibres.  We
group hits by their pencil line (canonical direction of L_Z - L_P plus the Pluecker moment),
collect all fibres on each line, and report lines with >= 4 pairwise-disjoint full fibres.

usage: four_from_three.py N M P HITFILE [HITFILE ...]
Exact integer arithmetic over F_p.
"""
import sys, itertools

def primitive_nth_root(n, p):
    # element of exact order n in F_p (n a power of two dividing p-1)
    if (p - 1) % n:
        sys.exit(f"n={n} does not divide p-1 for p={p}")
    for g in range(2, p):
        z = pow(g, (p - 1) // n, p)
        if pow(z, n // 2, p) != 1:
            return z
    sys.exit("no generator")

def main():
    if len(sys.argv) < 5:
        sys.exit(__doc__)
    N, M, P = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    z = primitive_nth_root(N, P)
    pts = [pow(z, i, P) for i in range(N)]
    def loc(S):
        r = [1]
        for i in S:
            s = pts[i]; nr = [0]*(len(r)+1)
            for j, c in enumerate(r):
                nr[j] = (nr[j]-s*c) % P; nr[j+1] = (nr[j+1]+c) % P
            r = nr
        return tuple(r[:M])
    def canon(v):
        for x in v:
            if x % P:
                inv = pow(x % P, P-2, P); return tuple((c*inv) % P for c in v)
        return tuple(0 for _ in v)
    def cross(a, b):
        # generalized: use the full pairwise minor vector as a moment fingerprint
        return tuple((a[i]*b[j]-a[j]*b[i]) % P for i in range(len(a)) for j in range(i+1, len(a)))
    def bits(h):
        x = int(h, 16); return frozenset(i for i in range(N) if x >> i & 1)
    lines = {}
    for fn in sys.argv[4:]:
        for line in open(fn):
            if not line.startswith("HIT"):
                continue
            _, a1, a2, a3, mZ, mP, mV = line.split()
            Z, Pp, V = bits(mZ), bits(mP), bits(mV)
            LZ, LP, LV = loc(sorted(Z)), loc(sorted(Pp)), loc(sorted(V))
            d = canon(tuple((a-b) % P for a, b in zip(LZ, LP)))
            if all(x == 0 for x in d):
                continue
            mom = cross(LP, d)
            key = (d, mom)
            lines.setdefault(key, set()).update([Z, Pp, V])
    four = []
    for key, fibres in lines.items():
        fl = list(fibres)
        if len(fl) < 4:
            continue
        for quad in itertools.combinations(fl, 4):
            flat = set()
            ok = True
            for s in quad:
                if flat & s:
                    ok = False; break
                flat |= s
            if ok:
                four.append(quad)
    print(f"n={N} m={M} p={P}: distinct pencil lines carrying a reported fibre: {len(lines)}; "
          f"lines with >=4 fibres total: {sum(1 for v in lines.values() if len(v) >= 4)}; "
          f"FOUR-disjoint-fibre pencils: {len(four)}")
    for q in four[:3]:
        print("   ", [sorted(s) for s in q])

if __name__ == "__main__":
    main()
