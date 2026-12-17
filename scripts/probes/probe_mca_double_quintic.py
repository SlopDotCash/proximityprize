"""Check the doubled quintic partition at index four. Run with Python 3.12."""

from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import ceil

from probe_mca_nested_discriminants import ordinary, total
from probe_mca_polar_orders import B, D
from probe_mca_polar_orders import K as k
from probe_mca_polar_orders import N as n
from probe_mca_two_mark_bounds import recovered

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

A = 727_690_000
HEIGHT = 1393
UNIT = 10**6
# t, outer caps, intercept, resultant weights, marked weight and shift, floors
ROWS = (
    (
        14,
        (1445644696, 21026, 10556, 3037, 27209),
        15477,
        (250830, 37403),
        (294413, 360),
        (1433900, 1418399, 3769078),
    ),
    (
        15,
        (1445948725, 20937, 10450, 3001, 26400),
        15444,
        (262420, 36051),
        (296036, 360),
        (1286483, 1357592, 3907216),
    ),
    (
        16,
        (1459470908, 11526, 5867, 1537, 14108),
        8540,
        (281721, 33799),
        (268957, 240),
        (1335275, 1737671, 3956280),
    ),
)


def _price(outer):
    """Regular graph price with uniform height, including the locator reserve."""
    H, V, W, L, _ = outer
    assert H >= V + HEIGHT and 7 * HEIGHT < k and (k + 4) * (HEIGHT - 1) > n - A
    a, b, c = HEIGHT - 1, 11, 2
    x, y, z = H + a * L, V + b * L, W + L
    assert x * (k + 4) < 2**100
    ordinary((H, V, W), (a, b, c), (x, y, z))
    volume = Fraction(
        2 * x * (6 * b - 3 * c) * c * c
        + 12 * y * c * c * (a - b)
        + z * (12 * c * b * (2 * a - b) - 18 * c * c * a + 7 * c**3),
        8,
    )
    return ceil((k + 4) ** 3 * volume) + 2 * (2 * k - 1) * HEIGHT * 16


def _packets(r):
    grid = sorted({Fraction(i, j) for j in range(1, r + 1) for i in range(j + 1)})
    for xs in combinations_with_replacement(grid, r):
        if all(xs.count(a) % a.denominator == 0 for a in xs):
            yield xs


def _disc(v):
    pairs = 2 * sum(min(a, b) for i, a in enumerate(v) for b in v[i + 1 :])
    assert pairs.denominator == 1
    return int(pairs) - len(v) * (len(v) - 1) // 2


def _sites(split):
    """Enumerate clipped roots, coefficient content and free chart order."""
    groups = product(_packets(2), _packets(3)) if split else product(_packets(5))
    for parts in groups:
        v = sum(parts, ())
        e = int(sum(v))
        assert e == sum(v)
        pos = sum(z > 0 for z in v)
        disc = _disc(v)
        adjust = 0
        if split:
            quad, cubic = parts
            trace = 2 * sum(cubic) * int(0 not in cubic) - 3
            cross = disc - _disc(quad) - _disc(cubic)
            # Costs in units of 1/50 of the respective excesses.
            assert 64 + 3 * 2 <= 100 and 2 * 14 + 3 * 12 + 2 * 2 <= 100
            adjust = 20000 * (
                64 * _disc(quad) + 14 * _disc(cubic) + 12 * trace + 2 * cross
            )
            assert int(adjust) == adjust
        for c in range(3):
            # Doubling any fractional packet saturates recovery at the last cut.
            cap = c + 2 * e + (2 if any(0 < z < 1 for z in v) else c)
            for g in range(17):
                # Beyond c=2 the cap grows by one per unit of content.
                content = c + max(0, g - cap)
                order = 0
                for z in v:
                    bound = z * (g - 1)
                    if content == 0:
                        # The T-free part of T B + U H1 is divisible by U^(1+2pos).
                        bound = min(bound, (1 + 2 * pos) * z - 1)
                    order += max(0, bound)
                yield content, e, g, disc, ceil(order), int(adjust)


def double_checks():
    """Return minimum normalized margins for the three doubled quintic leaves."""
    assert (A, HEIGHT, n, k, D) == (727690000, 1393, 2**30, 2**29, 2**29 - 1)
    assert B == 154095187621958656428822154526901524485
    assert recovered(4, 2) == (0, 1, 2, 2, 2)
    sites = tuple(_sites(False)), tuple(_sites(True))
    assert tuple(map(len, sites)) == (1428, 1632)
    rank = cache(total)
    result = {}
    for t, outer, b, (ar, beta), (am, shift), expected in ROWS:
        assert 0 < 45 * _price(outer) < 4 * B
        # Coprime resultant, separant divisible by P, quadratic times cubic.
        modes = ((ar, beta, 0, False), (am, 0, shift, False), (0, 0, 0, True))
        margins = []
        for alpha, x, s, split in modes:
            assert s >= 0 and s % 2 == 0 and alpha >= 0 and 0 <= 21 * x <= 2 * UNIT
            b0 = b + 9 * s // 2
            values = []
            for h in (12, HEIGHT):
                inner = tuple(
                    v - u for v, u in zip(outer, (h, 12, 4, 1, t), strict=True)
                )
                assert inner[0] >= inner[1] >= inner[2] > inner[3] > 0 and inner[4] > 0
                K = rank(inner)
                M = rank(outer) - K
                loss = D * (rank(outer, -1) - rank(inner, -1))
                assert (
                    M > 0
                    and K >= s * M
                    and (4 * alpha + 21 * x) * K <= UNIT * (2 * K - s * M)
                )
                for c, e, g, pair, order, adjust in sites[split]:
                    q = b0 - s * max(0, g - 1 - e)
                    assert q > g
                    # Twice a million clears the content discount 1-21 beta/2.
                    credit = 2 * D * (
                        alpha * pair + x * (2 * order - 55) + adjust
                    ) + n * c * (2 * UNIT - 21 * x)
                    core = (
                        12 * K * D
                        + M * (b0 * A - s * (6 * D + n * c))
                        + n * (rank(inner, q - g) - rank(outer, q))
                        - loss
                    )
                    values.append((2 * UNIT * core + K * credit) // (2 * UNIT * M * b0))
            margins.append(min(values))
        assert tuple(margins) == expected and min(margins) > 0
        result[4, 12, 1, t, 2, 0] = min(margins)
    assert set(result) == {(4, 12, 1, t, 2, 0) for t in (14, 15, 16)}
    return result


if __name__ == "__main__":
    print(double_checks())
