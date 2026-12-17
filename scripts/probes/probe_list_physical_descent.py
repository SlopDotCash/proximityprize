#!/usr/bin/env python3
"""Physical rank-two descent at eighth rate. All rounding is outward."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

B = 154095187621958656428822154526901524485
N = 1 << 30
ANCHOR_CAP = 498754188099841970138760754


def check(x):
    if not x:
        raise ArithmeticError("physical descent check failed")


def rotations():
    plain, line = [1], [1]
    for j in range(1, 33):
        c = 32-2*((j-1)//2)
        plain.append(plain[-1]*(256-c)//(34-c))
        line.append(line[-1]*(224+2*(j-1))//(2*j))
    check(max(plain[:31]) < B)
    print("Ordinary dimension up to 30:", plain[30])

    def cap(dimension):
        @lru_cache(None)
        def recurse(a, s):
            j = dimension-2*a-s
            if j <= 1:
                return plain[j]
            # Three times the bound on constant sites in units of h.
            c = min(3*(32-2*((j-1)//2)), 6*a+6*(34-dimension)+2*s)
            fresh = recurse(a, s+1)
            revisit = recurse(a+1, s-1) if s else fresh
            value = ((768-c)*fresh+6*s*max(0, revisit-fresh))//(102-c)
            return min(plain[j], max(line[j] if j <= 16 else 0, value))
        return recurse(0, 0)

    for j, expected in [(31, 14252612710046274227928591010890050263),
                        (32, 28476451128457386266917002625751343421)]:
        result = cap(j)
        print("Nonquadratic", j, result)
        check(result == expected and result < B)


def sampling():
    for j in range(257):
        check(comb(j, 31) >= 32+496*(j-32)+465*(j < 32))

    def shadow(k, g):
        return F(comb(256, k), B)*(1-g/256)**k

    # The gap is convex so this checks the entire excluded interval.
    cutoff = F(79, 40)
    for g in (F(0), cutoff):
        check(shadow(31, g) < 32+496*(2-g))
    check(shadow(31, cutoff) < F(42283, 1000))
    check(1-F(10283, 465000) > F(977, 1000))
    check(shadow(30, cutoff) < F(5845, 1000))
    for j in range(257):
        check(comb(j, 32) >= 33+528*(j-33))
    for g in (F(0), F(378, 1000)):
        check(shadow(32, g) < 33+528*(1-g))


def losses():
    # Nonnegative prices on 31-subsets. Each occupied pair has two endpoints.
    prices = [F(max(0, t-4), 41) for t in range(17)]
    for t in range(1, 17):
        paid = (32-2*t)*prices[t]+2*t*prices[t-1]
        check(paid >= 0 and max(F(0), t-paid)**2 <= 4*t)

    total = F(0)
    for pairs in (127, 128):
        isolated = 256-2*pairs
        for t in range(16):
            ways = 0
            for j in range(min(isolated, 31-2*t)+1):
                alone = 31-2*t-j
                ways += (comb(isolated, j)*comb(pairs, t)
                         * comb(pairs-t, alone)*2**alone)
            total += 128*prices[t]*ways
    check(total < F(769, 100)*B)
    anti = F(128*comb(254, 29), 30)
    check(anti < F(327, 100)*B and total+anti < 11*B)
    double = F((374*comb(256, 2)+128*15876)*comb(250, 27), 28)
    check(double < 3922*B)
    print("Loss units per B below 11. Double-bucket excess per B below 3922.")


def level_tail():
    def shortened(m, i):
        d = (m-i)**2-(256-i)*(32-i)
        if d <= 0:
            return None
        through = (256-i)*(m-32)//d
        return F(through*comb(256, i)*comb(m-i, 32-i), comb(32, i)*(m-31))

    tail = F(0)
    for m in range(56, 91):
        best = min(x for i in range(33) if (x := shortened(m, i)) is not None)
        tail += F((m-32)*(m-55), 2)*best
    large = 256*(91-32)//(91**2-256*32)
    check(large == 169)
    check(tail < F(179344, 1000)*B)
    middle = F(large*comb(144, 31)*comb(224, 2), 32)
    check(middle < F(26, 1000)*B)
    check(2*145-256 > 32)
    last = N*ANCHOR_CAP*comb(224, 2)
    check(last < F(86801, 1000)*B)
    tail += middle + last
    check(tail < 267*B)
    print("Level tail per B below", int(tail/B)+1)


def contradiction():
    v = F(977, 1000)
    lower = (496*v-11)**2/F(5845, 1000)
    upper = (496+comb(224, 2))*v+3922+3*(2464*v+267)
    check(lower > upper)
    check(2*496*(496*v-11)/F(5845, 1000) > 496+comb(224, 2)+3*2464)
    print("Minimum gap in weighted counts divided by B above", int(lower-upper))


def concentrated():
    source = Path(__file__).with_name("probe_list_triple_ratios.cpp")
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"triples")
        run(["c++", "-std=c++17", "-O3", str(source), "-o", exe], check=True)
        run([exe], check=True)
    D = comb(34, 3)
    check(D == 5984)
    check((2*16+32*2)//3 == 32)
    cap = 5*comb(222, 2)+222+(32-5)*111+111*comb(34, 2)
    check(cap == 188145)
    phi = [F(comb(j, 31), D) if j >= 34 else F(0) for j in range(257)]
    for j in range(257):
        check(phi[j] >= j-33)
        if j >= 2:
            check(phi[j]-phi[j-1] >= phi[j-1]-phi[j-2])
        if j >= 34:
            check(F(comb(j, 34), comb(j-31, 3)) == phi[j])
    cutoff = F(9076, 10000)

    def upper(g):
        return F(comb(256, 31), B*D)*(1-g/256)**31*(1+F(cap, 3*D))

    for g in (F(0), cutoff):
        check(1-g > upper(g))
    check(upper(cutoff) < F(924, 10000))
    check(1-4*upper(cutoff) > F(6304, 10000))
    print("Common-zero fraction above 0.9076 of h")
    print("Population with 33 dominant labels above 0.6304 of the list")


if __name__ == "__main__":
    rotations()
    sampling()
    losses()
    level_tail()
    contradiction()
    concentrated()
