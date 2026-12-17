"""Exact finite tests of the generic shift formula and a diagonal parametrization."""

from itertools import combinations
from math import prod
from random import Random

P = 65537
rng = Random(913543)


def rank(rows):
    pivots = {}
    for row in rows:
        r = [v % P for v in row]
        for i in sorted(pivots):
            if r[i]:
                r = [(a - r[i] * b) % P for a, b in zip(r, pivots[i], strict=True)]
        if any(r):
            i = next(i for i, x in enumerate(r) if x)
            iv = pow(r[i], -1, P)
            pivots[i] = [x * iv % P for x in r]
    return len(pivots)


def randpoly(k):
    c = [rng.randrange(P) for _ in range(k)]
    return lambda x: sum(a * pow(x, i, P) for i, a in enumerate(c)) % P


def checks(k, S):
    return [
        [
            pow(x, b, P) * pow(prod(x - y for y in S if y != x), -1, P) % P
            if x in S
            else 0
            for x in range(1, 2 * k + 1)
        ]
        for b in range(len(S) - k)
    ]


def test(k, masks, tags):
    n = 2 * k
    z = [(i, row) for i, S in enumerate(masks) for row in checks(k, S)]
    if rank([r for i, r in z]) < k:
        return []
    base = [r + [tags[i] * x for x in r] for i, r in z]
    y = n - rank(base)
    stats = []
    for j in range(k):
        for geom in ["affine", "hit", "independent"]:
            gs = [randpoly(k - j) for _ in masks]
            if geom == "affine":
                u, h = randpoly(k - j), randpoly(k - j)
                gs = [lambda x, t=t, u=u, h=h: (u(x) + t * h(x)) % P for t in tags]
            if geom == "hit":
                u = randpoly(k - j)
                gs = [
                    lambda x, S=S, c=c, u=u, j=j: (
                        (u(x) + c * prod(x - l for l in S[: k - j - 1])) % P
                    )
                    for S in masks
                    for c in [rng.randrange(P)]
                ]
            slab = [[a * gs[i](x + 1) % P for x, a in enumerate(r)] for i, r in z]
            c = rank([r + s for r, s in zip(base, slab, strict=True)]) - rank(base)
            target = n - max(j + 1, y - c)
            seen = 0
            for _ in range(3):
                U, H = randpoly(k - j), randpoly(k - j)
                shifted = [
                    [
                        slab[t][x] + a * (U(x + 1) + tags[i] * H(x + 1))
                        for x, a in enumerate(r)
                    ]
                    for t, (i, r) in enumerate(z)
                ]
                seen = max(seen, rank(shifted))
                assert seen <= target
                if seen == target:
                    break
            assert seen == target, (k, j, y, c, target, seen)
            stats.append((j, y, c, seen))
    return stats


def main():
    assert __debug__
    stats = []
    for k in [3, 4, 5, 6, 8]:
        grid = tuple(range(1, 2 * k + 1))
        pool = list(combinations(grid, k + 1))
        # Four masks on k+2 sites give one relation between the labelled
        # checks when the labels are the omitted abscissae. Adjoin one
        # mask per remaining site to make the unlabelled checks span.
        core = grid[: k + 2]
        special = [tuple(x for x in core if x != t) for t in core[:4]]
        special.extend(grid[:k] + (x,) for x in grid[k + 2 :])
        stats += test(k, special, [*core[:4], *grid[k + 2 :]])
        for m in [k, k + 1, 2 * k - 1, 2 * k, 3 * k]:
            for size in [k + 1, k + 2]:
                masks = (
                    rng.sample(pool, m)
                    if size == k + 1
                    else [tuple(sorted(rng.sample(grid, size))) for _ in range(m)]
                )
                stats += test(k, masks, list(range(m)))
        # Full rank of the system A(x)v'(x)-B(x)u'(x)=0 for generic shifts.
        poly = randpoly(k)
        for root in [0, 1, k]:
            u = [int(x == root) if root else pow(x, k, P) for x in grid]
            v = [poly(x) for x in grid]
            rankmax = 0
            for _ in range(3):
                U, H = randpoly(k), randpoly(k)
                columns = [
                    [a + U(x), b + H(x)] for x, a, b in zip(grid, u, v, strict=True)
                ]
                mat = [
                    [coeff * pow(x, h, P) for coeff in pair for h in range(k)]
                    for x, pair in zip(grid, columns, strict=True)
                ]
                rankmax = max(rankmax, rank(mat))
            assert rankmax == 2 * k
    print(
        "shift tests",
        len(stats),
        "cases of additional displacements",
        sum(y - c > j + 1 for j, y, c, _ in stats),
    )
    assert any(c > 0 and y - c > j + 1 for j, y, c, _ in stats)


if __name__ == "__main__":
    main()
