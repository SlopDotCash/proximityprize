#!/usr/bin/env python3
"""Rational replay of the modal prediction and seven-site overlap arguments."""

from fractions import Fraction as Q
from math import comb, factorial, prod

from probe_list_fibre_clocks import B, check, clocks, collision


def modes():
    check(128+collision(Q(1), Q(1, 2)) < 174)
    check(Q(463, 1000)*256+Q(537, 1000)*174 < 212)
    for q, s, bound in [(30, 232, 323997), (31, 208, 325712)]:
        check(3*212**(q+1) < factorial(q+1)*25*B)
        value = Q(512*comb(257, q), 257**q)*sum(
            Q(comb(q, j)*s**(q-j)*(512-s)**j, (q+1)*comb(q+j+4, q+1))
            for j in range(q+1))
        check(10**6*value < bound*B and 3*bound < 10**6)
        print("At most", s, "modal units at degree", q,
              "upper millionths of budget", 1+int(10**6*value/B))
    check(3*208-2*128-256 == 112 and 112 > 36)
    for a in (2, 3, 4):
        check(160+24*(a-2)-a >= 158)
    check(2*158-256 > 35+3 and 2*316-512 > 66+6)


def prefix():
    h = 2**22
    t = Q(64, 37)
    check((64+collision(t, Q(1, 4)))/t**2 < 83 and 224/t+18 <= 148)
    check(prod(Q(224+2*i, 2+2*i) for i in range(16)) < 2**67)
    overlap = clocks(148, 83, Q(1), 18, 2**70)
    check(overlap < 2**69)
    print("Family intersection below", int(overlap)+1)
    for m, b, n, cap in [(34, Q(3, 10), 257, Q(1, 5)),
                         (57, Q(13, 20), 231, Q(63, 1000))]:
        check(Q((224-m)*37, 32)+36 <= n)
        check(prod((224-m+i)/(2-b+i) for i in range(32)) < cap*B)
        clocks(n, 139, 2-b, 36, cap*B)
    check(Q(2**70, B)+Q(1, 2**58) < Q(1, 2**56))
    ratio = Q(comb(256*h, 7), comb(34*h, 7))
    check(ratio*Q(5, 3)/2**58 < Q(1, 10**10))
    check(34**7*ratio*Q(5, 3)/2**56 < Q(11, 10)**7)
    check(Q(34**2, 256) > Q(11, 10)+Q(6, h)+Q(34, 10**5)+Q(32, 10)+Q(34, B))
    for m, b in [(34, 13), (47, 10)]:
        cap = Q(1)
        for j in range(37):
            u = Q(32*j, 37)
            factor = (224+u)/(2+u)
            if 2+u > b:
                factor = min(factor, m/(2+u-b))
            cap *= factor
        check(cap < 2**117 < Q(6, 100)*B)
    for size, b, cap in [(Q(2, 5), Q(3, 10), Q(1, 5)),
                         (Q(1, 10), Q(13, 20), Q(63, 1000))]:
        count = 1 if b == Q(3, 10) else 3
        lost = (34*count/(b-Q(6*count, h)))**7/2**56
        check(size-lost > cap)
        if count == 3:
            check(lost < Q(33, 1000))
    print("Seven-site moment, puncturing and union bounds passed")


def replacement():
    h, i = 2**22, 2**69
    check(2**402*1000 < comb(34*h, 17))
    check(Q(256)/(1-Q(256*31*16**2, h)) < 497)
    check(31*70*16 < 41943 and 31*258 < Q(3*h, 10))
    for a, b, fraction in [(256, 34*h, Q(1)), (186, 34*h-41943, Q(7, 50))]:
        n = a*h
        gamma = Q(comb(34*h, 17), 1000*comb(b, 17))/fraction
        ratio = Q(comb(n, 17), comb(b, 17))
        e = ratio*i/(fraction*B)
        bigger = Q(comb(n, 18), comb(b, 18))*i/(fraction*B)
        tail = Q(n, b-7*h-37*h//16)**20
        lost = (18*gamma+bigger+Q(153*h, 16*(b-17))
                +e*(Q(256, 7)+tail/i))
        print("Replacement upper millionths", a, int(10**6*lost)+1)
        check(lost < Q(51, 100))
    check(497*Q(8, 10000) < Q(49, 100))
    check(497*Q(96, 10**6) < Q(49, 100)*Q(7, 50))


def broad():
    h, i = 2**22, 2**69
    discarded = 256*h*i
    rate = Q(8, 10000)*B
    for q in range(1, 37):
        u = Q(q*32, 37)
        check(prod((224+u)/(1+u-Q(j, 16)) for j in range(q+1))+discarded < rate/16)
    for low, high, s in [(1, 5, 28), (5, 20, 46), (20, 40, 69),
                         (40, 60, 92), (60, 68, 101), (68, 70, 103)]:
        check(Q(37*high, 32)+Q(295*37, 16*32) <= s)
        clocks(295, s, Q(2), 36, rate*low-discarded)
    short = Q(96, 10**6)*B
    check(70+Q(255, 16) <= 86)
    clocks(255, 86, Q(1), 31, short/16-discarded)
    for low, s in [(Q(1, 16), 69), (40, 103), (70, 139)]:
        clocks(215, s, Q(199, 100), 36, short*low-discarded)
    check(prod((154+j)/(Q(199, 100)+j) for j in range(32))+discarded < short*70)
    check(Q(154*37, 32)+36 < 215)
    check(Q(86, 100)*B-discarded > Q(1, 5)*B)
    print("Broad class capacities passed")


if __name__ == "__main__":
    modes()
    prefix()
    replacement()
    broad()
