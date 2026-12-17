#!/usr/bin/env python3
"""Transfer December BLS list results to sampled folds and replay weighted stages.

The external list caps are inputs. The optional --recount recomputes every
new Taylor rank and both source moments by integer recurrence.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import ceil, factorial, isqrt, prod

from probe_deep_flat_moments import (
    MODULI,
    N,
    P_BLS,
    ROWS,
    bits,
    block_counts,
    flat,
    multiply,
    passes,
    reply,
)
from probe_deep_paired_projection import intermediate, project

# Closed errors and scalar list caps from the linked written arguments.
# At half rate use the published total budget, not a residual charge.
CLOSED = [
    (351459876, P_BLS // 2**128),
    (599662224, 154023412224411058775681354230021077995),
    (763069705, 151277744018538936361238255086287667439),
    (869444371, 152564672333019070050966642745929552394),
]


# Last safe error counts from the kernel proofs. Each uses the whole budget.
LEAN = (347782881, 594662865, 757021938, 863267038)
TAPERED = {2: 347782881, 4: 594662865, 8: 757026030, 16: 863270442}

# order, multiplicity, rate denominator, W, V, errors, rank, count, degree sum
PROFILES = [
    (5, 480, 2, 412, 634, 355073562, 54065702505685, 433410758242, 170352125640795),
    (5, 480, 4, 545, 836, 605467933, 180035173131948, 2258849282955, 1171281838659533),
    (5, 480, 8, 651, 1093, 768067154, 388810451102929, 7298664873137, 4868254883679682),
    (5, 480, 16, 747, 1439, 872540353, 714187620116219, 19678314162205, 16892159908718788),
    (6, 480, 2, 476, 630, 358034799, 1455071736987442, 11923548566732, 4719639210594258),
    (6, 480, 4, 623, 828, 609614607, 5925760987854785, 76410599035471, 39711956618426574),
    (6, 480, 8, 744, 1078, 772265704, 15061647112254542, 292114817869650, 194454101824846850),
    (6, 480, 16, 853, 1412, 876266778, 31302229567969364, 893474792974855, 761154230404585624),
    (
        8,
        1600,
        2,
        2033,
        2076,
        363809575,
        110172019350824563322048,
        282018118812381269254,
        376339455497446901082452,
    ),
    (
        8,
        1600,
        4,
        2622,
        2712,
        617298668,
        685116823846381121822796,
        2790186430866887907422,
        4850550798662382820176328,
    ),
    (9, 240, 8, 505, 525, 779951703, 221909246224832795, 9203937997265268, 3059901430868417667),
    (9, 240, 16, 583, 680, 883356610, 697147182766865286, 42930666040933465, 18075872876857528764),
]


def transfer(k, e, L):
    q = P_BLS
    A = N - e
    assert k < A <= N and 0 < L <= q // 2**128
    m = 6 * (k // 4)
    assert k % 4 == 0 and (q - 1) % k == 0 and k & (k - 1) == 0
    assert pow(5, (q - 1) // 2, q) == q - 1 and m < q
    R = Q((q - 1) ** 2, 2**128 * q)
    assert R > flat(k, A, 3) > e + 1
    cap = ((R - flat(k, A, 2)) / L) ** 4
    cor = 1 + Q(6 * m**4, isqrt(q)) + Q(8 * m * m + 2, q)
    # Four uniform coordinates and three replies via the original curve.
    quartic = cor <= ((R - e - 1) / L) ** 3

    # Three replies before the last mask, using two simultaneous differences.
    def pre(a):
        return Q(k * (m * m + 1), 2**a)

    p = next(a for a in range(255) if pre(a) <= cap)
    assert pre(p - 1) > cap
    # Two replies after the last mask.
    base = cor * Q(q + 1, q)
    paired = next((a for a in range(255) if pre(a) + base <= cap), None)
    if paired is None:
        assert cap < 1
    else:
        assert pre(paired - 1) + base > cap
    # Two replies from a sextic point, with a short final coordinate.
    short = next(a for a in range(255) if passes(k, A, L, 3, 2, q**5 * 2**a, 0, 128))
    assert not passes(k, A, L, 3, 2, q**5 * 2 ** (short - 1), 0, 128)
    assert passes(k, A, L, 3, 2, q**6, 0, 173) and passes(k, A, L, 3, 2, q**6, 129, 147)
    return quartic, p, paired, short


def weighted_stages(k, A, r, W, V):
    """Uniform lower-order price plus one charge per possible order-r stage."""
    assert 0 < r < k <= A <= N and max(V, W, 1 + 7 * r, k) < P_BLS
    B = Q(k * N, A)
    J = V + W
    assert factorial(r) <= B
    # With slope 1 at all lower orders, C_i≤2J, and the rate power
    # divided by (i+1)! increases through i=r-1.
    cap = V * J * (2 * B * J) ** (r - 1) / factorial(r)
    for h in range(min(V, W // r)):
        costs = []
        for b in range(1, 8):
            M = prod(1 + b * i for i in range(r + 1))
            J = (V - h) + b * (W - r * h)
            C = b + 2 * (J - 1 - b * r)
            assert J >= 1 + b * r and C >= b >= 1
            if M <= B * C:
                costs.append(J * (B * C) ** r / M)
        assert costs
        cap += min(costs)
    return ceil(cap)


def verified(profile, recount):
    r, m, den, W, V, e, R, Z, T = profile
    A = N - e
    k = N // den
    if recount:
        assert (R, Z, T) == block_counts(r, m, W, V)
    assert m * A > (k - 1) * V
    assert m * (A - 1) * Z <= N * R + (k - 1) * T < m * A * Z
    L = weighted_stages(k, A, r, W, V)
    outputs, j = {5: (2, 4), 6: (3, 2), 8: (2, 32), 9: (2, 32)}[r]
    s = outputs * j
    full = P_BLS**s
    total = bits(k, A, L, j, outputs, full, 0)
    assert total >= 128 and e > CLOSED[den.bit_length() - 2][0]
    tail = bits(k, A, L, j, outputs, full, 129) if j == 32 else None
    if tail is not None:
        assert tail >= 128 and e > {2: 362694021, 4: 616084091, 8: 778846645, 16: 882157775}[den]
    print(f"1/{den} | {r} | {e:,} | {L.bit_length()} | {2*s-1} | {outputs} | {total} | {tail}")


def extension_reply(coefficients, z, mask, outputs):
    """One normalized linear form on successive power-basis shifts."""
    s = len(z)
    if len(mask) != s - 1 or not 1 <= outputs <= s:
        raise ValueError("Invalid mask or output length")
    q = P_BLS
    linear, c = MODULI[s]
    assert linear == 0
    y = (0,) * s
    for a in reversed(coefficients):
        v = multiply(y, z, q, linear, c)
        y = ((v[0] + a) % q,) + v[1:]
    res = []
    for _ in range(outputs):
        res.append((y[0] + sum(a * b for a, b in zip(mask, y[1:]))) % q)
        y = (c * y[-1] % q,) + y[:-1]
    return tuple(res)


def check_maps():
    q = P_BLS
    f, g = (3, 4, q - 1, 11), (q - 4, 5, 6, 7)
    fg = tuple((a + 3 * b) % q for a, b in zip(f, g))
    for s in (6, 8, 64):
        linear, c = MODULI[s]
        assert not linear and (q - 1) % s == 0
        omega = pow(c, (q - 1) // s, q)
        assert next(i for i in range(1, s + 1) if pow(omega, i, q) == 1) == s
        z = tuple(13**i % q for i in range(s))
        mask = tuple(range(1, s))
        y, t, v = (extension_reply(x, z, mask, 3) for x in (f, g, fg))
        assert v == tuple((a + 3 * b) % q for a, b in zip(y, t))
        assert y[:2] == reply(f, z, mask, 2)
        # Compare the third coordinate with direct multiplication by T².
        shift = (0, 0, 1) + (0,) * (s - 3)
        z = tuple(int(i == 1) for i in range(s))
        t2 = multiply(f + (0,) * (s - len(f)), shift, q, linear, c)
        assert extension_reply(f, z, mask, 3)[2] == sum(x * a for x, a in zip((1,) + mask, t2)) % q
    for row in ROWS:
        k = row["k"]
        z = (1, 2, 3, 7)
        y, t, v = (intermediate(x, z, 2**89 - 1, k) for x in (f, g, fg))
        assert v == tuple((a + 3 * b) % q for a, b in zip(y, t))
        assert len(project(y, (3, 9), q)) == 2


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--recount", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_maps()
    print("rate | written errors | quartic passes, pre-mask bits, paired bits, sextic bits")
    for row, (e, L), formal, expected in zip(
        ROWS,
        CLOSED,
        LEAN,
        [(False, 89, None, 29), (True, 86, 95, 28), (True, 83, 86, 27), (True, 80, 84, 26)],
        strict=True,
    ):
        assert row["floor"] - 1 < formal < e
        result = transfer(row["k"], e, L)
        assert result == expected
        total_only = transfer(row["k"], formal, P_BLS // 2**128)
        assert total_only == (False, expected[1], None, expected[3])
        layer = TAPERED[row["den"]]
        assert formal <= layer < e and transfer(row["k"], layer, P_BLS // 2**128) == total_only
        print(f"1/{row['den']} | {e:,} | {result}")
    print("rate | order | errors | cap bits | draws | replies | overall | final on good seeds")
    for profile in PROFILES:
        verified(profile, args.recount)
