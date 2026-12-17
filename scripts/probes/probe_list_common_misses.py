#!/usr/bin/env python3
"""Exact weighted-core and agreement-set charges for the common miss theorem."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb

B = 154095187621958656428822154526901524485
D = comb(34, 3)
U = 188145  # Uniform cubic-ratio charge in probe_list_physical_descent.py.


def check(x):
    if not x:
        raise ArithmeticError("common miss check failed")


def within(m):
    return ((m-31)*((m-32)//2))//3


def deficit(m):
    return max(F(0), 1-F(73, within(m)))


def bin_bound(a, b):
    bounds = []
    for i in range(32):
        den = (a-i)**2-(256-i)*(31-i)
        if den > 0:
            maximum = (256-i)*(a-31)//den
            bounds.append(F(comb(256, i)*maximum*comb(b, 33), 34*comb(b, i)))
    return min(bounds)*deficit(b)


def second_moment(m):
    return F(m-31, 3)*(1+F(10*comb(m-34, 2), 561))


@lru_cache(None)
def small_classes(n):
    result = F(111*comb(n, 31), 2*D*B)
    for m in range(34, 145):
        if second_moment(m) <= 45:
            continue
        bounds = []
        for i in range(32):
            den = (m-i)**2-(n-i)*(31-i)
            if den > 0:
                through = (n-i)*(m-31)//den
                bounds.append(F(comb(n, i)*through, comb(m, i)))
        result += min(bounds)*F(comb(m, 33), 34*B)*(1-45/second_moment(m))
    return result


def removed(n, s):
    # The first bound pays for disagreement with the most popular prediction.
    # The second charges selectors using the hole by two or three defects.
    def limited(j):
        if j < 3:
            return F(0)
        return min(small_classes(n),
                   (second_moment(31+j)+F(21, 2))*F(comb(n, 31), D*B))

    hole = (F(2*comb(s, 2)*comb(n-s-1, 29), 435*B)
            + F(comb(s, 3)*comb(n-4, 29), 30*B))
    return min(F(1, 5)+limited(s+1), hole+limited(s))


@lru_cache(None)
def peel(n, previous):
    cap = F(comb(n, 33), 34*B)
    if n < 200:
        return cap
    values = [F(1, B)]
    if previous > n-145:
        values.append(F(1, 5)+small_classes(n))
    for s in range(2, min(previous, n-145)+1):
        values.append(removed(n, s)+peel(n-s, s))
    return min(cap, max(values))


def site_test():
    check(32*561 == 3*D and 2*U < 63*D)
    check(comb(31, 2)-2*15 == 435)
    check(small_classes(256) < F(527367, 10**6))
    loss = F(257*comb(128, 11)*comb(234, 11), 12*B)
    check(loss < F(769, 10**6))
    result = peel(256, 256)
    check(result < F(989780, 10**6) and result+loss < F(991, 1000))
    print("With no common exceptional site, fraction below 0.991 including discards.")


def main():
    check((1 << 22)//225 == 18641)
    check(D == 5984 and F(comb(256, 31), B) < F(53757, 1000))
    weighted = F((3*73*D+U)*comb(256, 31), 3*D**2*B)
    check(weighted < F(74995, 100000))
    check(all(deficit(m) == 0 for m in range(34, 54)))
    check(all(deficit(m+1) >= deficit(m) for m in range(34, 256)))
    below = sum(bin_bound(a, a+1) for a in range(54, 80, 2))
    below += sum(bin_bound(a, a) for a in range(80, 144))
    check(below < F(11907, 100000)*B)
    check(2*144-256 > 31)
    remaining = 1-weighted-below/B
    check(remaining > F(13097, 100000))
    check(F(comb(214, 33), 34*B) < F(13097, 100000))
    print("Maximum miss allowance: 18641")
    print("Weighted mass / B < 0.74995. Deficit below 144 labels / B < 0.11907.")
    print("Single class population / B >", int(remaining*10**6), "/ 10^6")
    print("Must have at least 215 projected agreements.")


if __name__ == "__main__":
    main()
    site_test()
