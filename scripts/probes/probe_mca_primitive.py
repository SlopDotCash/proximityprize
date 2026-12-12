#!/usr/bin/env python3
"""Check the local tree inequalities and incidence costs for mca-primitive.md."""

from fractions import Fraction as Q
from math import comb

from probe_mu64_unit_lattice import require

M = 2**22
N = 256*M
G = 2452
H = 34000
B = 154095187621958656428822154526901524485
C = 106673471897867527514560635575389998208
P = 2155615762788610795634894015020657
FULL, TWO, SIX, EIGHT, REG = (v*10**33 for v in [418, 209, 53, 27, 33])


def block(a, b, delta):
    """Twice the deviation is the exponent. Omit a and b roots."""
    return {i+j-2: comb(2-a, i)*comb(2-b, j)
            for i in range(3-a) for j in range(3-b) if i-j == delta}


def check_blocks():
    balanced = block(0, 0, 0)
    require(balanced == {-2: 1, 0: 4, 2: 1}, "balanced block")
    for a in range(3):
        for b in range(3):
            for delta in range(-2, 3):
                row = block(a, b, delta)
                if not row or (a+b == 0 and delta == 0):
                    continue
                # Unmarked unit imbalance needs no penalty here.
                if a+b == 0 or len(row) == 1:
                    weights = {i: Q(t, 4) for i, t in row.items()}
                else:
                    require(len(row) == 2, "two consecutive terms")
                    i, j = sorted(row)
                    require(j-i == 2, "block spacing")
                    weights = {i: Q(4*row[i]-row[j], 15), j: Q(4*row[j]-row[i], 15)}
                require(min(weights.values()) >= 0, "nonnegative shifts")
                require(sum(weights.values())**2*2**(a+b) <= 1, "omission penalty")
                for i, t in row.items():
                    require(t <= sum(w*balanced.get(i-j, 0) for j, w in weights.items()),
                            "coefficient comparison")
    for a in range(3):
        for parity in range(2):
            ways = sum(comb(2-a, j) for j in range(parity, 3-a, 2))
            require(ways**2*2**a <= 4, "central penalty")
    print("Block majorants and the two central parities passed")


def check_caps():
    for marks, cap in [(0, FULL), (2, TWO), (6, SIX), (8, EIGHT)]:
        cost = Q(2*C, 512*2**(marks//2))+2**64*2*3**7*17**8+Q(8*C, 2**24)
        require(cost < cap, f"{marks} omissions")
        require((2*M+1)*2**85 < cap, "inactive derivative")
    require(FULL < 2**120 and 2*P < SIX, "other projections")
    print("Rounded locator caps passed")


def check_incidence():
    require((120+1)*H < M+143360, "regular concentration")
    require((122+1)*H < M, "canceled concentration")
    require(FULL*G <= REG*(H-G) and EIGHT <= REG, "charges")
    require(2*(2*M)*(N-2*M)+4*(2*M)+8 < 2**54, "specialization")
    require(M//G == 1710, "star")
    loss = M**2+8
    costs = {
        "regular": Q(2*M*REG, G)+loss,
        "mixed": Q(M*REG, G)+2*FULL+256*Q(5*TWO, 3)+loss,
        "one endpoint": 256*2*TWO+loss,
        "one pole": (M//G)*SIX+(M//(H+G))*FULL+loss,
        "moving": 4*256*P+2*(4*5**31*3**32+4*2**120+8*2**85*N)+264,
        "moving with one pole": 4*256*P+loss+4*P*(M//G),
    }
    for name, value in costs.items():
        require(100*value < 96*B, name)
        print(name, "upper bound", int(value))


if __name__ == "__main__":
    check_blocks()
    check_caps()
    check_incidence()
