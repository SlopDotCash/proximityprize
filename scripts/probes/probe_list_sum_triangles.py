#!/usr/bin/env python3
"""Exact sizes and field sanity checks for the triangle reconstruction."""
from fractions import Fraction
from math import comb

P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P >> 128
U33 = 2748060743418748785683452687


def require(cond):
    if not cond:
        raise ArithmeticError("triangle certificate failed")


def sizes():
    for n in range(254, 380):
        # Choose 26 labels outside three disjoint pairs, then the last three.
        require(2 * (254 - 6 - 26) - n > 3)
        for r in range(1, n + 1):
            if n % r or r & (r - 1):
                continue
            # r is the size of the 2-torsion group.
            require(n // r <= 4 or 508 - n - r >= 6)
        require(508 - n >= 129)
        require(3 * 254 - 2 * n >= 4)
        require(254 - 2 > 257 + n - 2 * 254 + 4)
    require(244 * 129 > 379 * 19 and 109 * 20 > 2 * 379)
    print("Partial translations and trace comparison verified through order 379")


def products():
    for m in range(254, 257):
        k = m - 129
        # k is a lower bound on the number of disjoint pairs for each product.
        miss = sum(2**i * comb(k, i) * comb(m-2*k, 30-i) for i in range(31))
        support = 256 * (1 - Fraction(miss, comb(m, 30)))
        require(support > 218)
        require(2 * (m - 30) - 256 > 3)
        require(2 * (219 - (256 - m + 33 + 1)) > m - 33)
        print(m, "labels, mean pair-product support >", support * 1000 // 1, "/ 1000")
    require(2**22 * U33 * 10000 < B)
    print("Single-reference palette bound", 2**22 * U33, "< B/10000")


def trace():
    # Independent finite test. At a simple root, the trace is twice the
    # sum of reciprocal differences. Test all labels outside the two ends.
    z = pow(7, (P-1)//1024, P)
    require(pow(z, 512, P) == P-1)
    for sign in (1, -1, 0):
        if sign:
            labels = {(pow(z, i, P)+pow(z, -i, P)) % P
                      for i in range(int(sign < 0), 1024, 2)}
        else:
            labels = {pow(z, i, P) for i in range(0, 1024, 4)}
        require(len(labels) == 256 + int(sign == 1))
        inverses = {}
        for x in labels:
            if sign and x in {2, P-2}:
                continue
            value = 0
            for y in labels - {x}:
                d = (x-y) % P
                if d not in inverses:
                    inverses[d] = pow(d, -1, P)
                value += 2 * inverses[d]
            if sign:
                require((value * (x*x-4) - sign*x) % P == 0)
            else:
                require((value*x-255) % P == 0)
        print("BLS trace verified for sign", sign, "on", len(labels), "labels")


if __name__ == "__main__":
    sizes()
    products()
    trace()
