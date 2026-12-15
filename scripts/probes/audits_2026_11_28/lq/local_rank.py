# Independent check of the local-rank formula C(r,h): dimension of the image of polynomials
# U^i S^j V^k (k <= h) under (U,S,V) -> (u, u z, z + u z1), truncated mod u^r, as polynomials in z,z1.
# Rank computed exactly modulo a large prime (and the formula from the notes is compared).
import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from math import comb
P = (1 << 61) - 1
def C_formula(r, h):
    return (h+1)*r*(r+1)//2 - sum(max(0, 2*l+1-r)*max(0, l+h+1-r) for l in range(r))
def C_brute(r, h):
    # columns: monomials u^a z^b z1^c with a<r ; rows: images of U^i S^j V^k
    index = {}
    rows = []
    for i in range(r):
        for j in range(r - i):
            for k in range(h + 1):
                vec = {}
                for l in range(k + 1):
                    a = i + j + l
                    if a >= r:
                        break
                    key = (a, j + k - l, l)
                    vec[key] = (vec.get(key, 0) + comb(k, l)) % P
                if vec:
                    rows.append(vec)
    # Gaussian elimination mod P on sparse dict rows
    pivots = {}
    rank = 0
    for vec in rows:
        v = dict(vec)
        while v:
            key = max(v)
            if key in pivots:
                pv = pivots[key]
                c = v[key]
                for kk, val in pv.items():
                    v[kk] = (v.get(kk, 0) - c * val) % P
                    if v[kk] == 0:
                        del v[kk]
            else:
                inv = pow(v[key], P - 2, P)
                pivots[key] = {kk: val * inv % P for kk, val in v.items()}
                rank += 1
                break
    return rank
bad = 0
for r in range(1, 13):
    for h in range(0, 9):
        a, b = C_formula(r, h), C_brute(r, h)
        if a != b:
            bad += 1
            print("MISMATCH r=%d h=%d formula=%d brute=%d" % (r, h, a, b))
print("checked r<=12, h<=8; mismatches:", bad)
