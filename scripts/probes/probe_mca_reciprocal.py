#!/usr/bin/env python3
"""Exact arithmetic for mca-reciprocal.md. No masks are enumerated."""

from math import comb

from probe_mu64_unit_lattice import require

P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
M = 2**22
H = 128*M
G = 2452
A = 132*M+G
B = P // 2**128


def cap(r, s):
    return comb(r+s, r)


def reduced(r, s):
    return cap(r, s) - cap(r-1, s-1)


def check_periods():
    require(2**254 < P < 2**255 and (P-1) % (2*H) == 0, "grid")
    for exponent in range(1, H.bit_length()):
        half = 1 << (exponent-1)
        missing = half*(exponent-1)//508
        if exponent <= 7:
            require(missing == 0, "short periods")
        elif exponent == 8:
            require(missing == 1, "period 256")
        else:
            require(1+half-missing > 129, "long periods")
    for w in range(1, 130):
        d = 1
        while d <= w:
            if w % d == 0:
                require(w == 128 or w+d <= (128 if w < 128 else 130),
                        "stabilizer room")
            d *= 2


def check_pascal():
    for r in range(1, 131):
        require(reduced(r, 1) == r, "pencil")
        for s in range(1, 132-r):
            require(reduced(r, s) >= max(cap(r-1, s), cap(r, s-1)), "smaller child")
            if min(r, s) >= 2:
                require(reduced(r, s) == reduced(r-1, s) + reduced(r, s-1),
                        "Pascal discount")
    largest = max(reduced(r, 131-r) for r in range(1, 131))
    require(largest < B and comb(131, 65)-comb(129, 61) < B, "incompatible")
    print("Maximum discounted count at total 131", largest)


def check_lifts():
    require(comb(130, 65) < B < comb(255, 132), "ordinary and folded counts")
    require(36*G < M, "clearing the fixed factors")
    for q, loss in [(M, 5), (2*M, 3)]:
        require(A % q == G and (2*H-A)//q < H//q, "degrees")
        require(A//q-H//q+1 == loss, "kernel")
        for u in range(1, 134-loss):
            v = 133-loss-u
            if v == 0 or cap(u+loss-1, v-1) <= B:
                continue
            require(62 <= u+loss-1 <= 69 and u <= 67 and v <= 70, "window")
            require(u//loss <= 22 and v//2 <= 35, "common factors")
            require((u+v)//2 + loss-2 <= 67, "other classes")
    bound = comb(130, 65) + comb(129, 64) + 2**55 * comb(67, 33)
    require(bound < B, "several classes")
    print("Combined full and partial losses", bound)


def check_stabilizers():
    maximum = 0
    for partial in range(1, 129):
        for full in range(0, 129-partial):
            if partial <= A-full*2*M <= partial*(2*M-1):
                maximum = max(maximum, comb(128-partial, full))
    require(maximum == comb(127, 66), "one class on the order-128 quotient")
    for d in (2, 4, 8, 16, 32, 64):
        n = 65+d//2
        bound = maximum + 2**(128//d-1)*comb(n, n//2)
        require(bound < B, "stabilizer class total")
        print("Stabilizer degree", d, "upper bound", bound)


if __name__ == "__main__":
    check_periods()
    check_pascal()
    check_lifts()
    check_stabilizers()
    print("All rank-gap inequalities passed against", B)
