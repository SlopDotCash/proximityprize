"""Exact checks for varying-secants.md. NumPy is used only for the half-rate census."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from math import ceil, comb


def subsets(q, t, first=0):
    rows = [[0] * q for _ in range(t + 1)]
    rows[0][0] = 1
    for x in range(first, q):
        for i in range(t, 0, -1):
            for z in range(q):
                rows[i][z] += rows[i - 1][(z - x) % q]
    assert all(sum(row) == comb(q - first, i) for i, row in enumerate(rows))
    return rows


def continuation(q, t, pop):
    """Uniform expected flag maximum after removing the first root."""
    c = F(5334, 10000) if t == 17 else F(t - 1, q - 2) + F(1, 1000)
    a = q - 1 - t
    assert c > F(t - 1, q - 2)
    counts = []
    prob = []
    for i, row in enumerate(subsets(q, min(a, t - 1))):
        count = sum(x * x for x in row) - sum(
            v * comb(q - 2 * j, i - j) for j, v in enumerate(counts)
        )
        counts.append(count)
        prob.append(F(count, comb(q, i) * comb(q - i, i)))
        assert 0 <= prob[-1] <= 1

    size = a + 2
    loss = F()
    for fixed in (0, 2):
        pairs = (q - fixed) // 2
        for i in range(1, min(pairs, size // 2) + 1):
            count = sum(
                comb(fixed, j)
                * comb(pairs, i)
                * comb(pairs - i, size - 2 * i - j)
                * 2 ** (size - 2 * i - j)
                for j in range(fixed + 1)
                if 2 * i + j <= size
            )
            loss += F((q // 2) * count, comb(q, size) * comb(size, 2)) * max(
                0, 1 - c * i
            )

    for b in range(3, t):
        size = a + b
        total = comb(size, b)
        var_d = var_x = F()
        for i in range(min(a, b) + 1):
            weight = F(comb(a, i) * comb(b, i), total) * (q * prob[i] - 1)
            var_d += weight
            var_x += weight * (F(b - i, size) - 2 * c * F(b, size) + c * c)
        assert min(var_d, var_x) >= 0
        excess = size * var_x / (4 * (c - F(b, size)))
        gap = c - F(q * (comb(size - 1, b - 2) // (b - 1)), total)
        if gap > 0:
            excess = min(excess, c * c * var_d / (4 * gap))
        loss += excess
    assert len(set(pop[1::2])) == 1
    return c + loss * F(sum(pop), sum(pop[1::2]))


def density(q, t, rows):
    """Infinity-norm bound on balancing weights, centered at the mean diagonal."""

    def containing(i, b, z):
        return sum(
            (-1) ** (k - 1) * rows[b - k][(z - k * i) % q] for k in range(1, b + 1)
        )

    diag = [containing(i, t, 1) for i in range(1, q)]
    off = [
        sum((-1) ** (k - 1) * containing(i, t - k, 1 - k * j) for k in range(1, t))
        for i in range(1, q)
        for j in range(i + 1, q)
    ]
    assert sum(diag) == t * rows[t][1]
    assert sum(off) == comb(t, 2) * rows[t][1]
    error = max(diag) - min(diag) + (q - 2) * (max(off) - min(off))
    # Centering each interval instead of using its minimum saves a factor of two.
    delta = F(min(diag) + max(diag) - min(off) - max(off), 2)
    assert delta > error
    radius = t * max(abs(x - F(sum(diag), q - 1)) for x in diag) / (delta - error)
    assert 0 < radius < 1
    return (1 + radius) / (1 - radius)


def half_census():
    """Split the 32 exponents in two and pair blocks with opposite sums."""
    import numpy as np

    assert pow(28, 16, 97) == 96

    def blocks(start):
        groups = {}
        for mask in range(1 << 16):
            e = [1] + [0] * 9
            total = 0
            for x in range(start, start + 16):
                if mask & (1 << (x - start)):
                    total += x
                    root = pow(28, x, 97)
                    for j in range(9, 0, -1):
                        e[j] = (e[j] + root * e[j - 1]) % 97
            groups.setdefault((mask.bit_count(), total % 32), []).append(e)
        return {key: np.array(group, dtype=np.int32) for key, group in groups.items()}

    right = blocks(16)
    good = total = 0
    assert 10 * 96**2 < 2**31
    for (a, z), x in blocks(0).items():
        y = right.get((17 - a, -z % 32))
        if y is None:
            continue
        e = [None] + [(x[:, : j + 1] @ y[:, j::-1].T) % 97 for j in range(1, 10)]
        valid = np.ones((len(x), len(y)), dtype=bool)
        for j in (2, 4, 6, 8):
            valid &= (e[j] ** 2 - e[j - 1] * e[j + 1]) % 97 != 0
        good += int(valid.sum())
        total += valid.size
    assert good == 16_959_808 and total == comb(32, 17) // 32
    return F(total - good, total)


def half_bad():
    a = [1]
    moments = [F(1)]
    for j in range(1, 10):
        a.append(-sum(a[i] * comb(32 - 2 * i, j - i) for i in range(j)))
        moments.append(
            sum(
                a[i] * comb(32 - 2 * i, j - i) * F(comb(17, j + i), comb(32, j + i))
                for i in range(j + 1)
            )
        )
    return (
        half_census()
        + sum(moments[j] + (moments[j - 1] + moments[j + 1]) / 2 for j in (2, 4, 6, 8))
        / 2**15
    )


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    for rate, d, target, nodes, c, spaces, expected in (
        (2, 16, 549453955, 3, 2, 8, 549548783),
        (4, 8, 278921216, 10, 3, 3, 278971645),
        (8, 8, 142606336, 14, 2, 4, 142635462),
        (16, 8, 71303168, 31, 2, 4, 71316315),
    ):
        q = rate * d
        t = d + 1
        h = 2**30 // q
        degree = d * h - 1
        hits = degree + 2 * h
        r = nodes * t + c - 1
        assert t + c >= spaces * c + 2
        assert d <= r < degree < target < hits
        rows = subsets(q, t, 1)
        u = F(t, q - 1)
        ratio = density(q, t, rows)
        cost = continuation(q, t, rows[-1]) * ratio
        assert cost < u
        if q == 32:
            count = comb(t + c, c + 1)
            assert count % 2 and count**16 < 2 ** (240 if rate == 2 else 144)
        if rate == 2:
            bad = half_bad()
        elif rate == 4:
            bad = F(3 * (12 + 8), (q - 8) * (q - 7))
        else:
            bad = F(2 * (6 + 3 + 9 + 6 + 3), (q - 8) * (q - 7)) + F(3, q - 8)
        bad *= ratio * F(comb(q, t), q * rows[t][1])
        j = nodes + F(1, spaces - 1)
        alpha = j * h / ((j + 1) * h + r)
        assert bad < 1 - (1 - u) / alpha
        a = 1 + (j - 1) * u
        cutoff = (a * hits * (degree - r)) // (a * (degree - r) + j * u * (2 * h + r))
        assert cutoff == expected

        def passes(value, hits=hits, h=h, r=r, u=u, degree=degree, j=j):
            ell = F(hits - value, 2 * h + r)
            return (ell - u * F(value, degree - r)) / (1 - u) >= (1 - 1 / j) * ell

        assert passes(target) and passes(cutoff) and not passes(cutoff + 1)
        print(
            rate,
            r,
            cutoff,
            u,
            "millionths",
            *(ceil(x * 10**6) for x in (ratio, cost, bad)),
            "limit",
            (1 - (1 - u) / alpha) * 10**6 // 1,
        )
        if rate == 2:
            for s, m, bound in (
                (524200000, 1790800000000000, 316306540569),
                (529000000, 1829200000000000, 320226072665),
            ):
                assert (cutoff - target) * m // (cutoff - degree + s) + 1 == bound
                print("tail", s, bound)


if __name__ == "__main__":
    verify()
