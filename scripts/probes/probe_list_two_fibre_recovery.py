#!/usr/bin/env python3
"""Two-fibre comparison and the charge for five ratio classes on 35 labels."""

from fractions import Fraction as F
from math import comb as C
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from probe_list_exchange_cycles import B, shadow


def check(ok):
    if not ok:
        raise ArithmeticError("two-fibre comparison failed")


def prices():
    source = Path(__file__).with_name("probe_list_triple_ratios.cpp")
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"triples")
        run(["c++", "-std=c++17", "-O3", str(source), "-o", exe], check=True)
        result = run([exe], capture_output=True, text=True, check=True)
    rows = [s.split() for s in result.stdout.splitlines() if s.startswith("Ordinary threes")]
    check(len(rows) == 7)
    threes, overlaps = (max(int(row[i]) for row in rows) for i in [2, 4])
    print("Three-triple and product-overlap maxima", threes, overlaps)
    check(threes <= 5300 and overlaps <= 514)


def product_price():
    # Ordered pairs of marked parallelograms by intersection, also checked in shadow().
    shadow()
    v = [4000500032256, 257051966976, 4639332096, 16386048, 2080768]

    def p(j):
        return F(C(33, j), C(256, j))

    n = 128*(C(127, 2)+C(128, 2))
    check(sum(v) == n*n)
    mean = n*p(4)
    second = sum(a*p(8-i) for i, a in enumerate(v))
    q = F(C(256, 33), C(35, 2)*B)
    gap = F(659*C(31, 2), C(35, 2))-mean
    check(gap > 0 and gap**2 > (q-1)*(second-mean**2))
    for j in range(18):
        check(3*max(j-2, 0) <= C(j, 2))
    return F(110*659, 3)


def proof():
    h = 2**22
    check((2*17+33*2)//3 <= 34)
    check(C(35, 3) == 6545)
    for j in range(7):
        check(j <= 2+C(j, 3))
    for r in range(1, 6):
        for ordinary in range(36):
            for products in range(18):
                # r buckets, ordinary at most two per bucket after the triple charge.
                if ordinary > 2*r:
                    continue
                mixed = max(0, ordinary-2*(r-1)) if products else 0
                check(ordinary+products <= 2*r+max(0, products-2)+mixed)

    extra = product_price()
    extra += F(C(256, 2)*514*C(250, 29), C(31, 2)*B)
    extra += F(C(256, 2)*5300*C(248, 27), C(29, 2)*B)
    check(extra < 43738)
    print("Correction / B below 43738")
    k = C(35, 3)
    for r, ceiling in enumerate([480, 585, 702, 827, 959], start=1):
        d = r*h//(2*r+1)
        check(4*d < 2*h and (2*r+1)*d <= r*h)
        check((2*r+1)*(d+1) > r*h)
        base = r*(2*C(221, 2)+110*(34-2))
        check(base == r*52140)
        if r <= 2:
            # Direct version, independent of the second moment of product multiplicities.
            cap = r*(5*C(221, 2)+221+110*(34-5))+110*C(35, 2)
            check(C(256, 32)*(3*k+cap) < 3*k*k*B)
        z = F(ceiling, 1000)
        check(3*k*k*B*z*z > C(256, 32)*((3*k+base)*z+43738))
        print("Ratios", r, "miss allowance", d, "list / B below", z)
    check(5*h//11 == 1906501)
    check(C(255, 32)//C(34, 32) == 90844955036678987796263426513917997625)
    check(5*C(255, 32) < 3*B*C(34, 32))


def local():
    h = 2**22
    c, d = h//2, 953250
    check(5*c+11*d <= 5*h and c+d == 3050402)
    b = C(34, 3)
    discard = F(257*C(128, 11)*C(234, 11), 12*B)

    def low(j):
        price = b+F(188145, 2)+F(b+640, 3)*C(j, 2)
        return discard+price*F(C(256, 31), b*b*B)

    check(1-low(22) > F(83, 1000))
    print("At least 23 exterior expansions, fraction above", float(1-low(22)))
    rows = [(1, 480, 466033, 16, 20), (2, 585, 559240, 13, 45),
            (3, 702, 599186, 10, 27), (4, 827, 621378, 4, 12)]
    for r, ceiling, d, count, floor in rows:
        check(6*d <= h and d == r*h//(3*(2*r+1)))
        share = 1-low(count-1)-F(ceiling, 1000)
        check(share > F(floor, 1000))
        print("At most", d, "misses,", count, "sparse low-hit fibres, share above", float(share))


if __name__ == "__main__":
    prices()
    proof()
    local()
