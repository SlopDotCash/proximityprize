#!/usr/bin/env python3
"""Exact numerical inequalities for mca-conditioning.md. No floating-point tests."""

from fractions import Fraction as Q
from math import ceil

from probe_mca_sampling_capacity import BLS, exponential

L = 2048
D = 2**20
GAMMA = Q(4, 5)


def section_charge(r: int) -> int:
    return 2**29 * L + (64*(2*r+1)+2)*D*L + D


def rounding(weight: Q, square: Q, margin: Q, target: Q, cap: Q) -> None:
    loss = 2*weight/L
    var = 4*weight/L
    gap = margin-loss-target
    spare = cap-square-loss
    assert min(gap, spare) > 0
    keep = gap**2/(gap**2+var)-var/spare**2
    assert keep > Q(1, 8)
    assert target*(2*(D+1)-(L-1)) > cap*(L-1)
    print("Fraction retained at least", keep)


def branch(alpha: Q, minimum: Q) -> Q:
    # The derivative test uses log(2) > .69.
    assert exponential(Q(69, 100)) < 2
    x = minimum*GAMMA
    assert x <= 1-GAMMA
    assert (1-x)/x <= 2**int(alpha*(1-2*x))
    assert (exponential(-alpha*x**2*Q(69, 100))
            + exponential(-alpha*(1-x)**2*Q(69, 100))) < 1
    return (1-x)**2


def wronskian(degree: Q, deck: Q, j: int) -> Q:
    return (Q(512, j+2) + (j*j+2*j-1)*(degree-deck))/degree


def small() -> None:
    # d/m <= 1/2. Bound E/s, first for deck index at least four,
    # then three, then two if the map degree is at most 8192.
    for degree, q, j in ((Q(1, 2), Q(1, 4), 7),
                         (Q(3, 8), Q(1, 3), 8),
                         (Q(1, 512), Q(1, 2), 52)):
        coef = (j*j+2*j-1)*degree/256
        assert 1-Q(2, j+2)-2*coef > 0
        assert q+(1-q)*(Q(2, j+2)+coef*(1-q)) < Q(524, 1000)
    # For s>=512 both probability bounds improve by scaling.
    s = Q(512)
    rounding(s, Q(524, 1000)*s, (Q(135, 256)-Q(524, 1000))*s, s/1000, Q(55, 100)*s)
    assert 8*section_charge(2**29) + 2**60 < 2**72
    print("Small degrees passed")


def ordinary() -> None:
    for h0, h1, d0 in ((0, Q(1, 8), Q(1, 2)), (Q(1, 4), Q(1, 4), 1)):
        # Separate convexity of d^2(P-7) in h and d.
        assert Q(3, 5) - 7 + GAMMA**2 * 34 > 0
        for degree in (Q(d0), Q(8, 5)):
            for deck in (Q(h0), Q(h1)):
                u = wronskian(degree, deck, 5)
                e = 256*deck/degree**2 + (1-deck/degree)*u
                assert Q(3, 5)-Q(413, 5)/degree + GAMMA**2*e < 7
    alpha = Q(8)
    minimum = Q(1, 20)
    overshoot = branch(alpha, minimum)
    assert 80*(GAMMA**2*minimum-2*GAMMA/32) < -Q(11, 10)
    assert alpha*(7+Q(11, 10)+overshoot) < 73
    print("Ordinary degree bounds passed")


def exceptional() -> None:
    alpha = Q(11, 2)
    minimum = Q(4, 25)
    overshoot = branch(alpha, minimum)
    assert alpha*(Q(1213, 100)+Q(11, 10)+overshoot) < 77
    for d, g, j in [(Q(3, 4), Q(1, 4), 6), (Q(3, 2), Q(1, 2), 5), (Q(1), Q(1, 2), 0)]:
        u = wronskian(d, g, j) if j else Q(34)
        e = 256*g/d**2 + (1-g/d)*u
        c = 128/d
        for r in range(ceil(127/d)-1, ceil(128/d)):
            a = max(131/d, r+c/32)
            deficit = r-2*GAMMA*a + GAMMA**2*e
            assert deficit < Q(1213, 100)
            terminal = Q(524, 10000)*c-Q(4976, 10000)*(r-u)
            assert terminal < -Q(11, 10)
            print(f"d/m={d}, r={r}, initial deficit <= {deficit}, final <= {terminal}")


if __name__ == "__main__":
    small()
    rounding(Q(410), Q(328), Q(11, 10), Q(34, 100), Q(340))
    ordinary()
    exceptional()
    assert 2**77 * 8 * section_charge(255) + 2**60 < BLS
    print("Conditioned population below BLS budget")
