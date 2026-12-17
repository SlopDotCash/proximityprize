"""alpha (Z_C = alpha Z_A + (1-alpha) Z_B) for characteristic-0 pencils on mu_16, by case:
is it a small rational?  is it real?  (computed at the big reference prime, exact via Z[zeta])."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: caseII_alpha.py")

import json
from collections import Counter
from common import *
from invariants import pencil_coeffs, solve_alpha
n = 16; cyc = Cyc(n)
P = 618970019642690137449562817; g = element_of_order(n, P)
char0 = {int(d): [tuple(tuple(S) for S in tr) for tr in v] for d, v in json.load(open("char0_pencils16.json")).items()}
for d in [2, 3, 4]:
    cnt = Counter()
    for (A, B, C) in char0[d]:
        s = {sum(A) % n, sum(B) % n, sum(C) % n}
        case = 'I' if len(s) == 3 else 'II'
        pts, ZA, ZB, ZC = pencil_coeffs(P, n, g, A, B, C)
        al = solve_alpha(ZA, ZB, ZC, P)
        rat = None
        for den in range(1, 9):
            num = al * den % P
            if num > P // 2: num -= P
            if abs(num) <= 8: rat = f"{num}/{den}"; break
        # real?  alpha real iff alpha is fixed by sigma_{-1}: compare with alpha of the reflected pencil, conjugated
        cnt[(case, rat)] += 1
    print(d, dict(cnt))
