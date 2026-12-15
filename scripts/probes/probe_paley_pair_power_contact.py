#!/usr/bin/env python3
"""Independent arithmetic checks of the pair-power contact formulas."""
import argparse
from itertools import combinations
from math import comb, prod
from random import Random


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    rng = Random(7106)
    rows = jets = matches = extremizers = 0
    for p in (11, 13, 17, 19, 23, 29, 31, 37, 43, 53, 71, 101, 157, 257):
        d = (p - 1) // 2
        D = [comb(d, i) % p for i in range(d + 1)]
        for m in range(4, min(d, 12) + 1):
            for h in range(0, m-1, 2):
                # Nonzero squares force a genuine matching shift at zero.
                A = rng.sample(sorted({x*x % p for x in range(1, p)}), m)
                w = {a: pow(prod(a-b for b in A if b != a), -1, p) for a in A}
                H = m - 2 - h
                R = [[rng.randrange(p) for _ in range(H+1)] for _ in range(H+1)]
                R[0][0] = 1

                def eval_r(a, b):
                    return sum(R[i][j] * (a**i*b**j + a**j*b**i)
                               for i in range(H+1) for j in range(i+1)) * pow(2, -1, p) % p

                c = {(a, b): w[a]*w[b]*(a-b)**h*eval_r(a,b) % p
                     for a, b in combinations(A, 2)}
                if not any(c.values()):
                    raise AssertionError('array reconstruction')
                scalar = pow(8, -1, p)
                for j in range(0, h, 2):
                    scalar = scalar * (j+1)**2 * pow((j+2)*(j+4), -1, p) % p
                assert scalar
                # For h=0 with nonzero row sums use the direct first jet.
                if not h:
                    if m % 2 == 0:
                        # Make R(t,t)=P(t) via symmetric polarization.
                        def eval_r(a, b):
                            return (prod(a-x for x in A[:m//2])*prod(b-x for x in A[m//2:])
                                    + prod(b-x for x in A[:m//2])*prod(a-x for x in A[m//2:])) % p
                        c = {(a,b): w[a]*w[b]*eval_r(a,b) % p for a,b in c}
                        assert any(c.values())
                    else:
                        continue
                order = h+3 if h+2 < 2*(m//2) else h+2
                for t in [x for x in range(p) if x not in A][:7]:
                    z = {a: pow(t-a, -1, p) for a in A}
                    data = [[D[i] * pow(z[a], i, p) % p for i in range(order+1)] for a in A]
                    data = dict(zip(A, data))
                    total = [sum(val * sum(data[a][i]*data[b][j-i] for i in range(j+1))
                                 for (a,b),val in c.items()) % p for j in range(order+1)]
                    assert not any(total[:h+2])
                    assert total[h+2] == scalar*eval_r(t,t)*prod(z.values())**2 % p
                    if order == h+3:
                        deriv = sum(val * sum(data[a][i]*data[b][h+2-i]*
                                              (-i*z[a]-(h+2-i)*z[b]) for i in range(h+3))
                                    for (a,b),val in c.items())
                        assert (total[-1]*2*(h+2)-(h+3)*deriv) % p == 0
                        jets += 1
                    jets += h+3
                    if len({pow(t-a, d, p) for a in A}) == 1:
                        matches += 1
                        actual = [sum(val * sum(D[i]*D[j-i]*pow(t-a,d-i,p)*pow(t-b,d-j+i,p)
                                                for i in range(j+1)) for (a,b),val in c.items()) % p
                                  for j in range(order+1)]
                        assert actual == total
                if h == m-2:
                    top = [sum(val * sum(D[i]*D[j-i]*(-a)**i*(-b)**(j-i)
                                         for i in range(j+1)) for (a,b),val in c.items()) % p
                           for j in range(m+1)]
                    assert not any(top[:-1]) and top[-1] == scalar
                    extremizers += 1
                rows += 1
    print(f'{rows} coefficient arrays, {jets} jet checks, '
          f'{matches} genuine matching shifts, {extremizers} leading coefficients')


if __name__ == '__main__':
    main()
