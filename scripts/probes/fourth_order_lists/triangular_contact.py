"""Expand fifteen identities and compare promotion with Taylor compression."""

import argparse
from collections import Counter
from itertools import product

# Each letter sj is represented by j in a string (V_0,..,V_4).
# Keys = (i,j,a,r,extra weight z, C, promotion δ).
data = {
    (0, 0, 1, 0, 3, 1, 4): [(1, "33"), (-1, "24")],
    (0, 0, 0, 0, 1, 0, 1): [(1, "1")],
    (1, 0, 0, 0, 1, 0, 2): [(1, "11"), (-1, "02")],
    (2, 0, 0, 0, 1, 0, 3): [(1, "111"), (-2, "012"), (1, "003")],
    (3, 0, 0, 0, 1, 1, 4): [
        (1, "1111"),
        (-3, "0112"),
        (2, "0013"),
        (1, "0022"),
        (-1, "0004"),
    ],
    (0, 0, 0, 0, 2, 0, 2): [(1, "2")],
    (0, 0, 0, 0, 3, 0, 3): [(1, "3")],
    (1, 0, 0, 0, 2, 0, 3): [(1, "12"), (-1, "03")],
    (0, 1, 0, 0, 2, 0, 3): [(1, "22"), (-1, "13")],
    (0, 0, 0, 0, 4, 1, 4): [(1, "4")],
    (1, 0, 0, 0, 3, 1, 4): [(1, "13"), (-1, "04")],
    (0, 1, 0, 0, 3, 1, 4): [(1, "23"), (-1, "14")],
    (2, 0, 0, 0, 2, 1, 4): [(1, "112"), (-2, "013"), (1, "004")],
    (1, 1, 0, 0, 2, 1, 4): [(1, "122"), (-1, "113"), (-1, "023"), (1, "014")],
    (0, 2, 0, 0, 2, 1, 4): [
        (1, "222"),
        (-2, "123"),
        (1, "114"),
        (1, "033"),
        (-1, "024"),
    ],
}

if __package__:
    from .taylor_compression import limits
else:
    from taylor_compression import limits


def new(b, i, j, a, r, z, C, d):
    u = max((d + 3) // 4, (d - C + 2) // 3)
    v = max(0, (d - i - u + 2) // 3, (d - i - u - C + 1) // 2)
    g = max(0, d - i - j - z)
    return u <= b and g <= min(a, C) and u + v + g <= z


def old(b, i, j, a, r, z, C, d):
    W = i + 2 * j + 3 * a + 4 * r + z
    M = d + j + 2 * a + 3 * r
    w = W - M
    t = b + i + j + a + r
    L, R = limits(t, W, M, C + r, j, a, r)
    return r <= w and a + r <= w + C and L + i <= R


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O to enable all arithmetic checks")
    for (i, j, a, r, z, C, d), recipe in data.items():
        h = i + 2 * j + 3 * a + 4 * r
        expansion = Counter()
        for coeff, word in recipe:
            assert len(word) == 1 + i + j + a + r
            assert word.count("4") <= r + C
            assert sum(map(int, word)) == h + z and z == d - i - j - a - r
            for tup in product(*(range(int(s) + 1) for s in word)):
                x = tuple(tup.count(s) for s in range(1, 5))
                expansion[sum(tup), x[::-1]] += coeff
        head = min(k for k in expansion if expansion[k])
        assert head == (h, (r, a, j, i)) and expansion[head] == 1, (
            recipe,
            head,
            expansion[head],
        )
    print(len(data), "direct pivots checked")
    import itertools

    checks = 0
    for b, i, j, a, z, C in itertools.product(range(6), repeat=6):
        for d in range(1, 11):
            args = (b, i, j, a, 2, z, C, d)
            assert old(*args) == new(*args), args
            checks += 1
    print(checks)
