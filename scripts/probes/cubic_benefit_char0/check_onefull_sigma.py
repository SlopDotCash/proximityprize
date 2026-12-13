"""One-full sigma-descent lemma (report 9.9) on the 48 non-ramified one-full (5,4,4) classes of
mu_32 and all their rotations.

Setting of 9.2: A1 full, A2 + b, A3 + g.  For x in A3 with even exponent, sigma (zeta -> -zeta)
fixes x, and rho = Z_A1/Z_A2 = lam (x - b) there, so
    rho(x) / sigma(rho(x)) = prod_{a odd} (x - a)^{v(a)}  =  (lam/sigma(lam)) (x - b)/(x - sigma b),
with v(a) = h(a) - h(a + n/2), h = 1_A1 - 1_A2.
Lemma: if sigma(b) = b and A3 has >= 3 even points, the left side is constant on them, so by the
in-tree parity lemma v = 0: A1 and A2 are antipodal on the odd class.  (Symmetrically with A2 as
test fibre: sigma(g) = g and >= 3 even points of A2 force A1, A3 antipodal on the odd class.)
If sigma(b) != b the left side is a non-constant Moebius function of x on the test points and the
multiplicative argument gives nothing.
The script tests the lemma and records how often sigma(b) = b.  A rotation by zeta^c multiplies b
by zeta^c; sigma(zeta^c b) = (-1)^c zeta^c sigma(b).
usage: python3 check_onefull_sigma.py
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: check_onefull_sigma.py")

import collections
from fractions import Fraction
from cb_lib import primitive_nth_root
from post import process
from check_modq import exact_elements, N_, H
from explore_pi import zpow, mul


def sigma(el):
    # zeta^j -> (-1)^j zeta^j on coordinates
    return [c if j % 2 == 0 else -c for j, c in enumerate(el)]


def main():
    n, m, P = 32, 5, 2013265921
    g = primitive_nth_root(n, P)
    out = process(n, m, P, g, ["runs/k32_m5_r13.txt"], verbose=False)
    cls = [z for z in out[5] if z[1] and tuple(len(s) for s in z[2]) == (5, 4, 4)]
    st = collections.Counter()
    for r, ok, (S1, S2, S3) in cls:
        S1, S2, S3 = list(S1), list(S2), list(S3)
        try:
            b, gg, lam, mu = exact_elements(S1, S2, S3)
        except AssertionError:
            continue
        if any(all(Fraction(x) == y for x, y in zip(zpow(j), el)) for el in (b, gg) for j in range(N_)):
            continue
        st["classes"] += 1
        for c in range(n):
            # rotated configuration: exponents + c, extra roots times zeta^c
            R1, R2, R3 = ([(x + c) % n for x in S] for S in (S1, S2, S3))
            bc = mul(zpow(c), b)
            gc = mul(zpow(c), gg)
            for root, test, pair in ((bc, R3, (R1, R2)), (gc, R2, (R1, R3))):
                fixed = all(x == y for x, y in zip(sigma(root), root))
                ev = sum(1 for x in test if x % 2 == 0)
                hA = set(pair[0]); hB = set(pair[1])
                anti = all((((a + n // 2) % n in hA) == (a in hA)) and (((a + n // 2) % n in hB) == (a in hB))
                           for a in range(1, n, 2))
                st["rotated root/test pairs"] += 1
                if fixed:
                    st["sigma(root) = root"] += 1
                    if ev >= 3:
                        st["hypothesis (fixed, >=3 even test points)"] += 1
                        if not anti:
                            st["VIOLATION"] += 1
                        else:
                            st["conclusion holds"] += 1
                else:
                    if ev >= 3:
                        st["not fixed, >=3 even test points"] += 1
                        if anti:
                            st["  ... yet antipodal on odd class"] += 1
    print(dict(st))


if __name__ == "__main__":
    main()
