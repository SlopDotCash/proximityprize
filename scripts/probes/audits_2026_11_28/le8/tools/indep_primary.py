import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(
        description="Independent primary-order surplus check for the le8 audit (n=2^30, d=n/8-1)."
    , allow_abbrev=False).parse_args()
from math import comb
n = 2**30; d = n//8 - 1
def N(w, h):
    # number of monomials X^a Y^b V^c with a + d b + (d-1) c < w, c <= h (direct sum over b, c)
    tot = 0
    for c in range(h + 1):
        room = w - (d - 1) * c
        b = 0
        while room - d * b > 0:
            tot += room - d * b
            b += 1
    return tot
def C(r, h):
    return (h + 1) * r * (r + 1) // 2 - sum(max(0, 2*b + 1 - r) * max(0, b + h + 1 - r) for b in range(r))
for label, t, r0 in (('P1 (273/800)', -((-273*n)//800), 9), ('P2 (679/2000)', -((-679*n)//2000), 10)):
    P = r0 * t
    surplus = N(P, 4) - n * C(r0, 4)
    b = (P - 1)//(d - 1)
    print(label, 't', t, 'errors', n - t, 'primary order', r0, 'surplus', surplus, 'total jet degree b', b)
