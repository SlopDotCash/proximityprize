"""Index-five doubled coefficients. Python 3.12 with scripts/probes on PYTHONPATH."""

from itertools import combinations, product
from math import ceil, comb, sumprod

import probe_mca_polar_terminal as T

if not __debug__:
    raise RuntimeError("Enable assertions")
A, HEIGHT, SCALE = 727650000, 1393, 10**6
D, n, k, B, U = T.D, T.n, T.k, T.B, T.UNIT
assert (D, n, k, B) == (
    2**29 - 1,
    2**30,
    2**29,
    154095187621958656428822154526901524485,
)
P14 = (150000000, 81353, 38813, 12869, 103982, 0, 0)
b = 60000
# (degree of doubled group, degree of coprime group, divisions)
# discriminants, means, pairwise cross scores, resultant
rows14 = {
    (5, 5, 0): (449138, 173431, 0, 0, 0, 54000),
    (5, 5, 1): (0, 224574, 0, 0, 112284, 53999),
    (5, 2, 0): (0, 0, 264231, 330285, 665146, 266515, 0, 2283, 0, 0),
    (5, 2, 1): (0, 0, 264231, 330285, 665146, 266515, 0, 2283, 0, 0),
    (5, 3, 0): (0, 167042, 0, 249062, 82016, 498118, 0, 0, 0, 83521),
    (5, 3, 1): (0, 220954, 1113906, 277330, 167999, 0, 0, 0, 52954, 55238),
    (6, 6, 0): (141323, 0, 44999),
    (6, 6, 1): (242573, 0, 45000),
    (6, 2, 0): (0, 322495, 0, 67186, 0, 120935),
    (6, 2, 1): (1315094, 440391, 0, 147810, 0, 3039),
    (6, 3, 0): (156505, 438214, 0, 46951, 0, 78252),
    (6, 3, 1): (360000, 432000, 0, 72000, 35146, 90000),
    (6, 4, 0): (135000, 0, 60931, 462646, 0, 67500),
    (6, 4, 1): (324444, 1069413, 79161, 0, 19460, 67500),
    (6, 0, 2): (332573, 0, 0),
    (5, 0, 2): (188675, 377382, 0, 0, 99073, 80169),
    (5, 0, 3): (0, 455344, 254465, 35724, 0, 0),
}


def check_columns():
    p = T
    assert p.cutoffs(5, 2) == (0, 1, 2, 2, 2, 2)
    identities = [
        [(0, 1, 0, 2), (0, 0, 0, 15), (2, 0, 0, 1), (1, 0, 0, -3)],
        [
            (1, 1, 0, 2),
            (0, 0, 0, -20),
            (0, 0, 1, 5),
            (0, 1, 0, -2),
            (1, 0, 0, 3),
            (3, 0, 0, 1),
        ],
        [
            (1, 1, 0, 4),
            (0, 0, 0, 15),
            (0, 0, 1, -9),
            (0, 2, 0, 4),
            (1, 0, 0, -1),
            (1, 0, 1, 5),
            (2, 1, 0, 2),
            (3, 0, 0, 3),
            (4, 0, 0, 1),
        ],
    ]
    for a, terms in enumerate(identities):
        for i, j, l in product(range(6), range(3), range(2)):
            if not 5 - a <= i + 2 * j + 3 * l <= 5:
                continue
            val = 0
            for u, v, r, c in terms:
                assert u + 2 * v + 3 * r <= a + 2
                x, y = u - j, v - l
                if min(x, y) >= 0 and x + y + r <= i:
                    val += (
                        c * (-1) ** y * comb(i, x) * comb(i - x, y) * comb(i - x - y, r)
                    )
            assert val == {(0, 1, 1): 2 * a, (2, 0, 1): 2, (1, 2, 0): 1}.get(
                (i, j, l), 0
            )


def price(d, P):
    H, V, W, L, F, _, _ = P
    assert H >= V + HEIGHT and V >= W > L > 1 and F > 20 and 7 * HEIGHT < k
    assert (k + 4) * (HEIGHT - 1) > n - A and (H + (HEIGHT - 1) * L) * (k + 4) < 2**100
    E = HEIGHT - 1, d - 1, 3
    assert all(5 * x >= y for x, y in zip(E, (HEIGHT, d, 6)))
    value = (
        ceil((k + 4) ** 3 * T.polar(P[:3], (HEIGHT, d, 5), E, E, E))
        + 2 * (2 * k - 1) * HEIGHT * 48
    )
    assert 0 < 45 * value < 5 * B and 10000 * value < (435 * 5 + 17 * d) * B
    return value


def margin(d, t, P, costs, reserve, scale=SCALE):
    assert P[5:] == (0, 0)
    scores = []
    for h in (d, T.HEIGHTS[2]):
        I, K, M, loss = T.corners((5, d, 1), t, 0, 0, P, (h,))[0]
        assert M > 0 and K > 0 and b > max(costs) and 0 <= reserve <= scale
        assert (T.total(I, b) - T.total(I, b - 1)) * scale <= K * reserve
        base = M * b * A - loss + K * d * D - n * T.total(P, b)
        scores.extend(
            (
                (scale * (base + n * T.total(I, b - g)) + K * cost) // (scale * M * b),
                h,
                g,
            )
            for g, cost in costs.items()
        )
    return min(scores)


def check14(r, p, l):
    """r is the doubled degree, p the part coprime after l divisions.
    With p=0 use the last linear equation or the zero case.
    """
    wt = rows14[r, p, l]
    groups = [(1, 2)] * (r == 5) + [(2, p)] * (p > 0) + [(2, r - p)] * (p < r)
    idx = int(r == 5)
    sizes = [s for m, s in groups]
    L = len(groups)
    pairs = list(combinations(range(L), 2))
    assert len(wt) == 2 * L + len(pairs) + 1 and min(wt) >= 0
    charge = p if p else (2 if r == 5 and l == 2 else 0)
    y = wt[-1]
    reserve = SCALE - charge * y
    assert reserve >= 730000 and (charge or not y)
    m = 11 - l * r if p else 1
    for i, (mi, si) in enumerate(groups):
        spend = (si - 1) * wt[i] + si * wt[L + i]
        spend += sum(
            sizes[a + b - i] * x
            for (a, b), x in zip(pairs, wt[2 * L : -1], strict=True)
            if i in (a, b)
        )
        if p:
            spend += y * ((mi - l * (mi == 2)) * p + m * (i == idx))
        elif i == 0 and r == 5:
            spend += 3 * y
        assert spend <= mi * SCALE, (r, p, l, i, spend)
    best = {}
    count = 0
    for roots in product(*[T.roots(s) for s in sizes]):
        dev = tuple(T.deviation(z, s) for z, s in zip(roots, sizes))
        mean = tuple(2 * sum(z) // U * (len(z) == s) - s for z, s in zip(roots, sizes))
        cross = tuple(
            T.deviation(tuple(sorted(roots[i] + roots[j])), sizes[i] + sizes[j])
            - dev[i]
            - dev[j]
            for i, j in pairs
        )
        core = sumprod(dev + mean + cross, wt[:-1])
        vals = tuple(sorted(sum((z * mi for z, (mi, si) in zip(roots, groups)), ())))
        cuts = T.contact(T.cutoffs(5, 2), vals)
        # c >= 19 is covered at c = 19 since g <= 19 and content has positive weight.
        for c in range(20):
            cap = cuts[min(c, 2)] + max(0, c - 2)
            for g in range(min(19, cap) + 1):
                active = not c and g == len(vals) and g > 0
                extra = 0
                if p:
                    tight = (
                        active
                        and vals[:4] == (U // 2,) * 4
                        and all(x == U for x in vals[4:])
                    )

                    def bound(x, g=g, tight=tight, roots=roots):
                        v = (
                            min((g - 1) * x, 2 * U + (g - 5) * x)
                            + int(tight and 2 * x == U) * U // 2
                        )
                        if l:
                            v -= sum(min(x, z) for zz in roots[idx:] for z in zz)
                        return max(0, v)

                    q = -(-sum(bound(x) for x in roots[idx]) // U)
                    extra = 2 * q - p * m
                elif r == 6:
                    if active:
                        continue
                else:
                    i = len(roots[0])
                    if active and (i == 0 or (l == 3 and g != 11 * i)):
                        continue
                    q = sum(roots[0]) // U if active and (i == 2 or g == 11) else 0
                    extra = 2 * q - 2
                cost = D * (core + y * extra) + n * c * reserve
                best[g] = min(best.get(g, cost), cost)
                count += 1
    return best, reserve, count


def verify():
    check_columns()
    assert T.HEIGHTS[2] <= HEIGHT
    actual = {(r, p, l) for r in (5, 6) for p in (r, *range(2, r - 1)) for l in (0, 1)}
    assert set(rows14) == actual | {(6, 0, 2), (5, 0, 2), (5, 0, 3)}
    paid = price(14, P14)
    results = {}
    for r in (5, 6):
        for key in sorted(rows14):
            if key[0] != r:
                continue
            data, reserve, count = check14(*key)
            for t in (17, 18):
                low = margin(14, t, P14, data, reserve)[0]
                assert low > 0 and count > 0
                prev, states = results.get((r, t), (low, 0))
                results[r, t] = min(prev, low), states + count
    print("Doubled coefficient", paid, results)
    return results


if __name__ == "__main__":
    verify()
