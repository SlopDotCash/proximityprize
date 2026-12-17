#!/usr/bin/env python3
"""Integer error bounds for lifting seven rounded intersection counts."""

from functools import lru_cache
from math import comb


H = 2**22
INF = 10**12


def check(b):
    if not b:
        raise ArithmeticError("rounded intersection certificate failed")


@lru_cache(None)
def prefix(c, upper, k, m, r):
    if not r:
        return 0
    return prefix(c, upper, k, m, r-1)+bound(c, upper, k, m, r-1)


@lru_cache(None)
def bound(c, upper, k, m, r):
    if not m:
        return int(upper)
    if not r:
        return 1
    if not k:
        return INF
    ans = 0
    for a in range(m+int(upper)):
        t = min(r, m-a+1) if upper else r
        keep = 2*bound(c, upper, k-1, m-a, t-1)
        split = 1+c*prefix(c, not upper, k-1, a, t)
        ans = max(ans, min(keep, split))
    return min(ans, 2**r if r <= k else INF)


@lru_cache(None)
def depth(t, c):
    if not c or t == 1:
        return 0
    return c + max(depth(a, i)+depth(t-a, c-i)
                   for a in range(max(1, min(c, t-c)), t//2+1)
                   for i in range(max(0, a+c-t), min(c, a)+1))


def total_depth():
    table = [[0]*35 for _ in range(257)]
    for t in range(1, 257):
        for c in range(1, 35):
            table[t][c] = max(depth(a, b)+table[t-a][c-b]
                              for a in range(1, min(34, t)+1)
                              for b in range(1, min(a, c)+1))
    return table[256][34]


def check_exchanges():
    budget = 154095187621958656428822154526901524485
    extensions = (budget*comb(34, 30)-1)//comb(256, 30)+1
    check(extensions == 6290 and extensions > 16*112)
    excess = 6*extensions-comb(226, 2)
    check(excess == 12315 and excess-54*111 == 6321 > extensions-1)
    vertices = comb(255, 2)
    check(vertices == 32385 and H-8-34*vertices > 21*vertices)
    check(4*(561*budget-comb(256, 32))*10000 > 7320879*budget)
    check(256*vertices*comb(6, 4)*comb(247, 25)*1000
          < (728330-666000)*6*26*budget)
    print("Retained selectors", extensions, "surplus", excess, "cycles", 55)
    print("Rational identity degree margin", H-8-55*vertices)


def main():
    check_exchanges()
    m = 34
    for k in range(6, 0, -1):
        e = 2**(7-k)
        cost = max(bound(2, b, k, m, r) for b in (True, False) for r in range(8))
        print("Mass", m, "order", k, "error units through seven", cost)
        check(2*e*cost < H)
        if m > 1:
            loss = prefix(2, False, k-1, m//2, m+2)
            print("Minority losses", loss)
            check(e*(1+2*loss) < H)
        m //= 2
    loss = prefix(1, False, 6, 34, 224)
    print("All anchors", loss, "remaining sites", H-2*loss)
    check(2*loss < H)
    # Greedy cover, then a separating tree on each batch. At most
    # 223 queries precede a positive and at most 33 follow it.
    lengths = range(1, 257)
    for r in lengths:
        cost = bound(2, True, 6, 34, r-1)+bound(2, False, 6, 34, r)
        check(cost <= 560*r+6243)
    check(total_depth() == 635)
    path_sum = 256+635
    misses = 2*(560*path_sum+6243*34)
    print("Physical misses", misses, "per selector")
    check(misses < 34*H//100 and misses == 1422444)
    check(16*561+222*8+34*16 == 11296)


if __name__ == "__main__":
    main()
