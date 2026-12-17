"""Exact list comparison for the four ThirdJointRate profiles.

Run python3 -B scripts/probes/replay_joint_rates.py with assertions enabled.
Only sibling probes and the Python standard library are used.
"""

import itertools
from fractions import Fraction
from math import ceil, prod

from probe_third_joint_prefix import rank_prefix, terminal
from replay_joint_columns import columns
from replay_weighted_list_floors import P_BLS, N

# Denominator, A, m, V, K, u, b, J, schedule (first degree and cap),
# prefix, terminal sum, source dimension, and ceiling of the charged list size.
CASES = (
    (
        2,
        725938806,
        598,
        808,
        152,
        3,
        13,
        6912,
        [
            (0, 353),
            (775, 352),
            (779, 351),
            (784, 350),
            (788, 349),
            (792, 348),
            (793, 345),
            (794, 342),
            (795, 339),
            (796, 336),
            (797, 332),
            (798, 328),
            (799, 324),
            (800, 320),
            (801, 315),
            (802, 309),
            (803, 303),
            (804, 296),
            (805, 288),
            (806, 279),
            (807, 267),
            (808, 249),
        ],
        131684739521,
        94831221,
        141497236734795947609,
        154015640003232186479127796804470934590,
    ),
    (
        4,
        479063281,
        541,
        965,
        194,
        4,
        17,
        11197,
        [
            (0, 437),
            (943, 436),
            (947, 435),
            (951, 434),
            (955, 433),
            (960, 432),
            (964, 431),
        ],
        174736876947,
        69289,
        187622367552734299618,
        154091698906602751463470873763970484318,
    ),
    (
        8,
        316695773,
        530,
        1250,
        231,
        4,
        19,
        14852,
        [
            (0, 525),
            (1220, 524),
            (1225, 523),
            (1229, 522),
            (1234, 521),
            (1239, 520),
            (1244, 519),
            (1248, 518),
        ],
        262140585147,
        0,
        281471310353991264463,
        154076189045194339478178884114113562353,
    ),
    (
        16,
        210432923,
        526,
        1649,
        271,
        3,
        16,
        14892,
        [
            (0, 631),
            (1599, 630),
            (1605, 629),
            (1610, 628),
            (1615, 627),
            (1621, 626),
            (1626, 625),
            (1631, 624),
            (1637, 623),
            (1642, 622),
            (1647, 621),
        ],
        409401473708,
        0,
        439591487252264964643,
        154085201361259146940042515157291438366,
    ),
)


def check(case):
    d, A, m, V, K, u, b, J, bands, prefix, tail, source, budget = case
    k = N // d
    D = k - 1
    h = bands[1][0]
    w = bands[0][1]
    c = w // 3
    assert 2 <= k <= A <= N and 0 < c and 0 < V and bands[0][0] == 0
    assert all(
        i < j <= V and w1 > w2 >= 0 for (i, w1), (j, w2) in itertools.pairwise(bands)
    )
    W = [next(a for start, a in reversed(bands) if start <= t) for t in range(V + 1)]
    assert max(u * t + b * a for t, a in enumerate(W)) == J
    assert max(W) < 3 * (c + 1) and m * (A - 1) > D * V
    assert prefix == rank_prefix(m, w, K, h)
    if tail:
        assert all(
            W[t] <= t and 2 * max(0, m + W[t] - t) <= W[t] for t in range(h, V + 1)
        )
        assert tail == sum(terminal(m, t, W[t], K) for t in range(h, V + 1))
    else:
        assert all(m + W[t] <= t for t in range(h, V + 1))
    jets = [columns(t, a, K) for t, a in enumerate(W)]
    assert source == sum(count * (m * A - D * t) for t, count in enumerate(jets))
    gap = source - N * (prefix + tail)
    # A is the least integer with strict surplus for this fixed profile.
    assert 0 < gap <= m * sum(jets)
    q = Fraction(k * N, A)
    delta = max(0, J - u - 3 * b)
    cost = max(u, b + 2 * delta)
    sheets = prod(u + i * b for i in range(4))
    assert 0 < u and u + 3 * b <= D and u <= b + delta and sheets <= q * cost
    x = 2 * c * V
    y = 2 * x * x
    assert 1 < x and max(D, x, y, 2 * y * y) < P_BLS
    price = (
        J * (q * cost) ** 3 / sheets
        + x * (2 * q * (x - 1)) ** 2
        + y * 2 * q * (y - 1)
        + 2 * y * y
    )
    assert ceil(price) == budget <= P_BLS // 2**128
    print(
        f"1/{d} agreements {A}, surplus {gap}, candidate first-failure floor {N - A + 1}, budget {budget}",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for case in CASES:
        check(case)
