"""Exact controls for the common denominator and repeated sums arguments.

Run from the root with Python 3. No outside dependencies.
"""

from collections import defaultdict
from itertools import combinations
from math import comb, prod

from probe_padded_deep_mca import BLS, check, evaluate, locator, window


def production():
    n = 2**30
    for rate, h0, top, expected in (
        (2, 256, 3, 520093697),
        (4, 256, 2, 792723457),
        (8, 256, 2, 926941185),
        (16, 512, 2, 1000341505),
    ):
        k = n // rate
        j0 = h0 // rate
        check(comb(h0, j0 + 1) > 2**131, "initial unrestricted family")
        check(comb(h0, j0 + 2) > h0 * 2**131, "constant product family")
        if top == 3:
            check(window(6, 7, 130) > h0 * 2**131, "reciprocal tree family")
        m, last = 1, 1
        while m <= n // h0:
            h, j = n // m, k // m
            for c in range(1, 1 + (top if h == h0 else 1)):
                check(4 * (h - j - c) > h, "averaging margin")
                check(c * m == last, "interval gap")
                for g in (0, m - 1):
                    d = c * m + g + 1
                    check((j + c) * m + g == k + d - 1, "agreement count")
                    check(d <= BLS // 2**128, "degree exceeds budget")
                last = (c + 1) * m
            m *= 2
        check(n - k - last + 1 == expected, "restricted count")
        print(f"1/{rate}: every degree 2 through {last:,}, final crossing {expected:,}")
    check(comb(323, 68) < 2**236, "sum count")
    count = 2**125
    check(2 * (comb(count, 2) - comb(323, 68)) > count, "no repeated vertex")
    for d in (20, 21):
        check(d > 8 * (d - 19), "resultant degree")
    print("Pair count and resultant comparisons passed")


def rank(rows, p):
    echelon = {}
    for row in rows:
        while any(row):
            i = next(i for i, a in enumerate(row) if a)
            if i in echelon:
                row = [(a - row[i] * b) % p for a, b in zip(row, echelon[i])]
            else:
                echelon[i] = [a * pow(row[i], -1, p) % p for a in row]
                break
    return len(echelon)


def degree_at_most(grid, rows, k, d, p):
    """Find a nonzero multiplier by eliminating both numerators via parity checks."""
    n = len(grid)
    # On roots of X^n-1 the reciprocal derivative is x/n.
    matrix = []
    for row in rows:
        moments = [sum(row[x] * pow(x, j, p) for x in grid) % p for j in range(1, n-k+1)]
        matrix.extend(moments[j:j+d+1] for j in range(n-k-d))
    return rank(matrix, p) < d + 1


def grid_control():
    p, m, k = 65537, 8, 16
    root = pow(3, (p-1)//128, p)
    grid = [pow(root, i, p) for i in range(128)]
    check(len(set(grid)) == 128 and pow(root, 128, p) == 1, "grid")
    base = [pow(x, m, p) for x in grid[:16]]
    omitted = [x for x in grid if pow(x, m, p) == 1]
    padding, exceptional = omitted[:-1], omitted[-1]
    family = {}
    for mask in combinations(range(1, 16), 4):
        if sum(mask) % 16:
            continue
        loc = locator([base[i] for i in mask], p)
        check(loc[0] == 1, "wrong product")
        family[mask] = [-a % p for a in loc[1:-1]]
    z = next(z for z in range(2, p) if z not in base and
             len({evaluate(f, z, p) for f in family.values()}) == len(family))
    h = locator(padding, p)
    label = {mask: -evaluate(f, z, p) % p for mask, f in family.items()}
    v = {x: evaluate(h, x, p) * pow(pow(x, m, p) - z, -1, p) % p for x in grid}
    u = {x: v[x] * (pow(x, 4*m, p) + 1) * pow(x, -m, p) % p for x in grid}
    check(degree_at_most(grid, [u, v], k, 24, p), "common degree above 24")
    check(not degree_at_most(grid, [u, v], k, 23, p), "common degree below 24")
    check(degree_at_most(grid, [v], k, 8, p), "missing pole direction")
    marked = {}
    for mask, f in family.items():
        sites = {x for i, x in enumerate(grid) if i % 16 in mask} | set(padding)
        check(len(sites) == 39, "adjacent agreements")
        for x in grid:
            y = pow(x, m, p)
            message = evaluate(h, x, p) * (f[1] + f[2] * (y + z)) % p
            check((message == (u[x] + label[mask] * v[x]) % p) == (x in sites), "fold")
        # Any representation of the direction would force a polynomial identity
        # after clearing Y-z on these sites. The numerator has smaller degree.
        marked[mask] = sites - {grid[mask[0]]}
        check(len(marked[mask]) >= k + m and len(h)-1 < m, "direction test")

    # Change one unmarked coordinate. The minimal multiplier now needs a
    # grid root, in addition to the poles at zero, infinity and Y=z.
    u[exceptional] = (u[exceptional] + 1) % p
    check(degree_at_most(grid, [u, v], k, 25, p), "common degree above 25")
    check(not degree_at_most(grid, [u, v], k, 24, p), "common degree below 25")
    degree, g = 25, 25 - (38 - k) - 1
    check(degree > 8 * g and degree // 2 + g >= m, "direction bound")
    groups = defaultdict(list)
    for i, j in combinations(marked, 2):
        groups[tuple(sorted([*marked[i], *marked[j]]))].append((i, j))
    partners = defaultdict(set)
    for pairs in groups.values():
        if len(pairs) < 2:
            continue
        for i, j in pairs:
            partners[i].add(j)
            partners[j].add(i)
    check(max(map(len, partners.values())) >= 2, "no two linked repetitions")
    check(len(set(label.values())) > degree, "too few bad scalars")
    print(f"F_{p}: {len(marked)} bad labels, common degree 24 then 25, "
          f"{sum(len(pairs) > 1 for pairs in groups.values())} repeated sums")


if __name__ == "__main__":
    production()
    grid_control()
