#!/usr/bin/env python3
"""Deterministic integer replay of the random restrictions in list-dense-checks.md."""

from math import comb

B = 154095187621958656428822154526901524485


def check(ok):
    if not ok:
        raise ArithmeticError("density check failed")


def main():
    h = 2**22
    d = h//51
    check(d == 82241 and 51*d <= h < 51*(d+1))
    check(49*d == 4029809)
    check(34*B*76 > comb(256, 33))
    for i in range(50):
        check(9**49 <= 9**(49-i)+8*9**48*i)
    mass = sum(comb(49, i)*8**i*comb(256-i, 33) for i in range(50))
    check(mass == 32300357492640322690159099812061352309022194767452850832942174644068666657901183664184)
    check(1000*mass < 969*34*B*9**48)
    # All smaller lengths have smaller normalized upper bounds.
    for s in range(33, 257):
        for i in range(50):
            check(comb(max(s-i, 0), 33)*comb(256, 33)
                  <= comb(256-i, 33)*comb(s, 33))
    print("Upper / lower for 49 measurements", mass/(34*B*9**48))
    print("Miss allowance", d, "common support strictly below", 49*d)

    # Coordinate-counting improvement with the degree-33 Veronese embedding.
    def dimension(s, k):
        return 2*comb(s-k, 33)+k*comb(s-k, 32)

    for s in range(76, 256):
        check((dimension(s, 43)+dimension(s, 44))*comb(256, 33)
              < 2*34*B*comb(s, 33))
    check(dimension(256, 44) < 34*B)
    check(2*h//91 == 92182 and 44*(2*h//91) == 4056008)
    print("Monomial test permits", 2*h//91, "misses per selector")

    # Lower-population example with a private label per message.
    check(comb(37, 33) > 256*216)
    check(37+217+2 == 256 and h < 217*19329 <= 2*h)
    print("Private-label example exceeds h by", 217*19329-h)


if __name__ == "__main__":
    main()
