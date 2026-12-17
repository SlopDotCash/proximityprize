"""The two accidental n=32, d=6, p=97 pencils with T != {+-1}: structure of kE."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: texception.py")

from common import *
from invariants import invariants, pencil_coeffs, solve_alpha
n, p = 32, 97
g = None
for h in range(2, p):
    gg = pow(h, (p-1)//n, p)
    if pow(gg, n//2, p) != 1: g = gg; break
cyc = Cyc(n)
for E, k in [(((0, 1, 2, 13, 17, 21), (3, 5, 18, 19, 23, 25), (9, 11, 15, 16, 29, 31)), 3),
             (((0, 1, 4, 7, 8, 20), (2, 14, 17, 24, 28, 30), (6, 10, 12, 16, 23, 26)), 11)]:
    kE = tuple(tuple(sorted(k*e % n for e in S)) for S in E)
    print("E  =", E, " canon", dihedral_canon(E, n))
    print("kE =", kE, " canon", dihedral_canon(kE, n), " same class:", dihedral_canon(E, n) == dihedral_canon(kE, n))
    for X in (E, kE):
        inv = invariants(p, n, g, *X, cyc, want_T=False)
        print("   alpha", inv['alpha'], "sums", inv['sums'], "e0,einf", inv['e0'], inv['einf'], "small rational alpha:", inv['small_rational_alpha'])
    # how do the point sets relate?  overlap of fibres of E and kE
    print("   overlaps |X cap Y|:", [[len(set(X) & set(Y)) for Y in kE] for X in E])
