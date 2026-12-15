#!/usr/bin/env python3
"""Enumerate the characteristics below 2^nu - 1 allowed by a dyadic subgroup.

For a prime p, an exponent e >= 1 and nu >= 30 with 2^nu | p^e - 1, the Lean lemma
`UniformTwoHeadThreshold.dyadic_characteristic` shows p >= 2^nu - 1 whenever
2^(nu+129)/3 < p^e < 2^(nu+129).  Odd e gives p = 1 (mod 2^nu); for even e lifting the
exponent gives p = +-1 (mod 2^(nu - v2(e))).  This script lists every p < 2^nu - 1 of that
form whose power lies in the window, for 30 <= nu < 140 and even e < 200, and checks that
each one is composite.  For `UniformQuarterSaturatedStep.saturated_characteristic` it checks
that no 2^nu - 1 <= p < 2^(nu+1) - 1 of that form has 2^128 (5n+16) <= 6 p^e < 2^128 (5n+28).
It also checks the endpoints quoted for n = 2^30 and the closed forms of J.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()


def is_probable_prime(m):
    if m < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for a in small:
        if m % a == 0:
            return m == a
    d, s = m - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, m)
        if x in (1, m - 1):
            continue
        for _ in range(s - 1):
            x = x * x % m
            if x == m - 1:
                break
        else:
            return False
    return True


def survivors(nu_lo=30, nu_hi=140, e_hi=200):
    found = []
    for nu in range(nu_lo, nu_hi):
        n = 2 ** nu
        top = 2 ** (nu + 129)
        for e in range(2, e_hi, 2):
            v = (e & -e).bit_length() - 1
            step = 2 ** (nu - v)
            for c in range(0, n // step + 2):
                for sign in (1, -1):
                    p = c * step + sign
                    if p < 3 or p >= n - 1:
                        continue
                    if p ** e >= top or not top < 3 * p ** e:
                        continue
                    if (p ** e - 1) % n:
                        continue
                    found.append((nu, e, p))
    return found


def saturated_survivors(nu_lo=30, nu_hi=200):
    """Candidates 2^nu - 1 <= p < 2^(nu+1) - 1 in the saturated quarter-rate window
    2^128 (5n + 16) <= 6 p^e < 2^128 (5n + 28) (`saturated_characteristic`)."""
    found = []
    for nu in range(nu_lo, nu_hi):
        n = 2 ** nu
        lo, hi = 2 ** 128 * (5 * n + 16), 2 ** 128 * (5 * n + 28)
        for e in range(1, 7):
            if e % 2:
                cands = [n + 1]
            else:
                v = (e & -e).bit_length() - 1
                step = 2 ** (nu - v)
                cands = [c * step + s for c in range(2 ** (v + 1) + 2) for s in (1, -1)]
            for p in cands:
                if n - 1 <= p < 2 * n - 1 and (p ** e - 1) % n == 0 and lo <= 6 * p ** e < hi:
                    found.append((nu, e, p))
    return found


def last_budget(n, k):
    return 2 * (n - k - (n - 1) // 3) + 1


def main():
    found = survivors()
    expected = {(44, 4, 2 ** 43 - 1), (44, 4, 2 ** 43 + 1), (130, 2, 2 ** 129 - 1),
                (130, 2, 2 ** 129 + 1), (131, 2, 2 ** 130 - 1)}
    assert set(found) == expected, found
    for nu, e, p in found:
        assert not is_probable_prime(p), (nu, e, p)
    assert saturated_survivors() == []
    n = 2 ** 30
    assert [last_budget(n, n // r) for r in (4, 8, 16)] == [894784855, 1163220311, 1297438039]
    assert last_budget(n, n // 4) + 2 == 894784857
    for nu in range(5, 80):
        n = 2 ** nu
        r = (n - 1) % 3
        assert r == nu % 2
        assert 12 * (n - n // 4 - (n - 1) // 3) == 5 * n + 4 + 4 * r
        assert 24 * (n - n // 8 - (n - 1) // 3) == 13 * n + 8 + 8 * r
        assert 48 * (n - n // 16 - (n - 1) // 3) == 29 * n + 16 + 16 * r
    print("in-window candidates below 2^nu - 1:", [(nu, e, hex(p)) for nu, e, p in found])
    print("all composite; endpoint forms verified")


if __name__ == "__main__":
    main()
