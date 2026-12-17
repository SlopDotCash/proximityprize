#!/usr/bin/env python3
"""Cross ratios, reciprocal grid incidence and the arbitrary-width count."""

from fractions import Fraction as Q
from math import comb, prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from probe_list_local_heights import BLS, BUDGET, CHORD, ODD, REPS, SCALE, check


def lift():
    # Length four, with at most two antipodal chords on the two sides together.
    upper = [0, 0]
    for i in (*REPS, 128):
        for j in range(1, 129):
            v = min(i, j & -j)
            a = prod(CHORD[k*i % 256]**4 + CHORD[k*j % 256]**4 for k in ODD)
            n = (a*a + (1 << (4*v))-1) >> (4*v)
            case = int(128 in (i, j))
            upper[case] = max(upper[case], n)
    factors = [x.bit_length()-512*64 for x in upper]
    check(factors == [450, 561])
    check(SCALE == 2**64 and 2*(450+561) < 4*508)
    print("paired bounds in bits", factors)


def projections():
    expected = [(1, 80, 39, 8761, 124), (2, 80, 39, 9105, 220),
                (4, 80, 39, 9089, 220), (8, 80, 39, 9089, 220),
                (16, 80, 39, 9089, 220), (32, 80, 39, 9087, 220),
                (64, 80, 40, 9290, 196), (128, 94, 33, 7916, 100)]
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"stars"
        run(["c++", "-std=c++17", "-O3", str(Path(__file__).with_suffix(".cpp")),
             "-o", str(path)], check=True)
        out = run([str(path)], capture_output=True, check=True, text=True).stdout
        check([tuple(map(int, line.split())) for line in out.splitlines()] == expected)
        print(out, end="")


def ratio(e, t):
    return Q(2*t*(t+1)*comb(254, 31), (2112*t-e)*BUDGET)


def middle(m):
    cost = min(Q(comb(254, j)*(254-j)*(m-31),
                 comb(m, j)*((m-j)**2-(254-j)*(31-j)))
               for j in range(32) if (m-j)**2 > (254-j)*(31-j))
    return cost*comb(m, 32)/33/BUDGET


def budgets():
    check(BUDGET == BLS >> 128 and 2**254 < BLS)
    check(ratio(9290, 9) < Q(769, 1000))
    check(ratio(12290, 12) < Q(992, 1000))
    check(2*(2112*12-9290)*BUDGET-4*12*13*comb(254, 31) > 6209*BUDGET)
    check(221*42+220*2 == 9722 and ratio(9722, 10) < Q(802, 1000))
    check(comb(254, 2)-comb(127, 2) == 24130)
    check(221*42+220*9 == 11262 and ratio(11262, 11) < Q(916, 1000))
    check(221*42+220*14 == 12362 and ratio(12362, 12) < Q(998, 1000))
    check(255*comb(254, 2)**2*(2**22)**3*2**150 < BLS)
    check(255*comb(254, 2)**2*255**27 < BLS)
    check(255*254*253*(2**22)**3*2**164 < BLS)
    check(221*42+220+36*52 == 11374)
    check(ratio(16*221, 4) < Q(338, 1000))
    check(ratio(16*221, 4)+Q(8*comb(254, 31), 528*BUDGET) < Q(967, 1000))
    check(BLS-2**22 > 2**254 and 256-9*(254-24-3*22) == -1220)
    mid = 222*sum(middle(m) for m in range(70, 143))
    check(mid < Q(645, 100000))
    check(mid+ratio(11374, 11)+Q(1, BUDGET) < Q(931, 1000))
    check(ratio(221*49, 11) < Q(884, 1000))
    check(ratio(221*42+5*220, 10) < Q(884, 1000))
    check(256+40+24+22*8-254*4 == -520)
    print("intermediate supports in B units <", Q(645, 100000))
    print("scalar and arbitrary-width budgets verified")


if __name__ == "__main__":
    lift()
    budgets()
    projections()
