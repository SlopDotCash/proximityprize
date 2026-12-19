#!/usr/bin/env python3
"""Check the sampled RS fold of deep-flat-moments.md.

Use --recount for the full order-two and order-eight Taylor counts.
The maps use direct extension arithmetic on short test messages.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
from math import ceil, prod

from replay_pinned_list_floors import N, P_BLS, ROWS

# Rate denominator, Taylor order, multiplicity, weight, total jet cap.
SCHEDULES = [
    (2, 2, 1000, 442, 1362),
    (4, 2, 1000, 629, 1821),
    (8, 2, 1000, 767, 2437),
    (16, 2, 1000, 901, 3280),
    (2, 8, 480, 601, 624),
    (4, 8, 480, 779, 815),
    (8, 8, 480, 929, 1054),
    (16, 8, 480, 1068, 1370),
]

# Errors, per-site block upper bound, count of jet monomials, sum of degrees.
COUNTS = [
    (341354485, 16217020434, 56282328, 44345057331),
    (584679888, 28497620098, 150056550, 159397201110),
    (746577055, 39232000154, 303737280, 426524116480),
    (853590122, 51254738778, 577003086, 1072792044830),
    (362694021, 693869411826084480, 5890062229655264, 2356728503032438458),
    (616084091, 4321580181790874820, 58250324754604677, 30383170312495075741),
    (778846645, 15090690351699361744, 308658325565918971, 204793987723337739375),
    (882157775, 41228211204580382945, 1250058145074330610, 1053323189220822265670),
]

# T^s = linear*T + const
MODULI = {s: (0, 5) for s in (8, 22, 32, 44, 64, 88)}
MODULI.update({5: (1, 2), 6: (0, 7), 12: (0, 7)})


def block_counts(order, m, w, v):
    """Count by total degree, then take the smaller side of each Taylor block."""
    width = w + m + 1
    initial = [0] + [1] * (width - 1)
    previous = [initial] * (order + 1)
    rank = terms = weights = 0
    for t in range(v + 1):
        current = [initial]
        for i in range(1, order + 1):
            base = current[-1]
            if t == 0:
                current.append(initial)
            else:
                added = previous[i]
                current.append(base[:i] + [a + b for a, b in zip(base[i:], added)])
        previous = current
        counts = current[-1]
        count = counts[w + 1]
        terms += count
        weights += t * count
        # y = derivative weight - coefficient exponent. For y <= t-m
        # the row count is zero. The actual weight bound on X may only
        # remove columns from these blocks.
        for y in range(t - m + 1, w + 1):
            columns = count - counts[max(0, y)]
            rows = counts[y + m - t] - counts[max(0, y - t)]
            rank += min(columns, rows)
    return rank, terms, weights


def stage_cap(order, k, hits, v):
    """Dimension-sensitive common-order sum, rounded up once."""
    incidence = prod(Q(N - k + i, hits - k + i) for i in range(1, order + 1))
    return ceil(incidence * sum(j * (1 + 2 * k * (j - 1)) ** order for j in range(1, v + 1)))


def flat(k, hits, j):
    return N * Q(N - k + 1, hits - k + 1) ** (j - 1)


def passes(k, hits, cap, j, outputs, size, tail_bits, target_bits, degree=1):
    if min(j, outputs, size, degree) < 1 or not k <= hits <= N:
        raise ValueError("Invalid fold parameters")
    margin = Q(1, 2**target_bits) * Q(P_BLS - 1, P_BLS) ** 2 - degree * flat(k, hits, j) / P_BLS
    annihilation = Q(1, P_BLS ** (outputs * j)) + Q(k - 1, size)
    return margin > 0 and cap ** (j + degree + 1) * annihilation * 2**tail_bits <= margin ** (
        j + degree + 1
    )


def bits(k, hits, cap, j, outputs, size, tail_bits):
    lo, hi = 0, 256
    while lo + 1 < hi:
        x = (lo + hi) // 2
        if passes(k, hits, cap, j, outputs, size, tail_bits, x):
            lo = x
        else:
            hi = x
    return lo


def multiply(a, b, q, linear, const):
    """Convolution modulo T^s - linear*T - const."""
    s = len(a)
    out = [0] * (2 * s - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    for i in range(2 * s - 2, s - 1, -1):
        out[i - s] += const * out[i]
        out[i - s + 1] += linear * out[i]
    return tuple(z % q for z in out[:s])


def q_power(a, q, linear, const):
    result = (1,) + (0,) * (len(a) - 1)
    for digit in bin(q)[2:]:
        result = multiply(result, result, q, linear, const)
        if digit == "1":
            result = multiply(result, a, q, linear, const)
    return result


def check_moduli():
    """For the quintic, Frobenius has order five on the residue of T.
    For the binomials, each root acquires an exact order-s multiplier.
    """
    q = P_BLS
    for s, (linear, const) in MODULI.items():
        if s == 5:
            T = (0, 1, 0, 0, 0)
            value = q_power(T, q, linear, const)
            assert value != T
            for _ in range(4):
                value = q_power(value, q, linear, const)
            assert value == T
        else:
            assert linear == 0 and (q - 1) % s == 0
            omega = pow(const, (q - 1) // s, q)
            assert next(i for i in range(1, s + 1) if pow(omega, i, q) == 1) == s


def reply(coefficients, z, mask, outputs, q=P_BLS, modulus=None):
    """Evaluate in the indicated extension and apply the normalized form.

    Input coefficients and extension coordinates use increasing powers.
    mask is sampled independently from F_q^(s-1). The coefficient on
    the constant coordinate is fixed to 1.
    """
    s = len(z)
    if s <= 1 or len(mask) != s - 1 or outputs not in (1, 2):
        raise ValueError("Invalid challenge shape")
    linear, const = modulus if modulus is not None else MODULI[s]
    y = (0,) * s
    for a in reversed(coefficients):
        y = multiply(y, z, q, linear, const)
        y = ((y[0] + a) % q,) + y[1:]
    out = []
    for _ in range(outputs):
        out.append((y[0] + sum(a * b for a, b in zip(mask, y[1:]))) % q)
        y = ((const * y[-1]) % q, (y[0] + linear * y[-1]) % q) + y[1:-1]
    return tuple(out)


def check_messages():
    for s, (linear, const) in MODULI.items():
        z = (0, 1) + (0,) * (s - 2)
        mask = tuple(range(1, s))
        assert reply([0] * s + [1], z, mask, 2) == (const + linear, const + 2 * linear)
        point = tuple(9**j for j in range(s))
        f, g = [2, P_BLS - 1, 3, 7], [19, 31, 5, 11]
        for t in (1, 2):
            x, y = (reply(c, point, mask, t) for c in (f, g))
            h = [(a + 17 * b) % P_BLS for a, b in zip(f, g)]
            assert reply(h, point, mask, t) == tuple((a + 17 * b) % P_BLS for a, b in zip(x, y))


def small_fields():
    """Every rank-two polynomial subspace in F_5[X] of degree < 3.
    The toy extension uses T^4=2. Each plane is given by a normal up to scale.
    """
    q = 5
    normals = [(1, a, b) for a, b in product(range(q), repeat=2)]
    normals += [(0, 1, b) for b in range(q)] + [(0, 0, 1)]
    zeros = {n: 0 for n in normals}
    trials = 0
    for z in product(range(q), repeat=4):
        if z[-1] >= 2:
            continue
        square = multiply(z, z, q, 0, 2)
        for mask in product(range(q), repeat=3):
            # The two output rows kill a plane iff each is a multiple
            # of that plane's normal. The first row starts with 1.
            x, y = reply([0, 1], z, mask, 2, q, (0, 2))
            u, v = reply([0, 0, 1], z, mask, 2, q, (0, 2))
            assert u == (square[0] + sum(a * b for a, b in zip(square[1:], mask))) % q
            if y == mask[0] * x % q and v == mask[0] * u % q:
                zeros[(1, x, u)] += 1
            trials += 1
    assert trials == 2 * q**6 and len(zeros) == 31
    assert Q(max(zeros.values()), trials) <= Q(1, q**4) + Q(2, 2 * q**3)
    # A pair of ordinary evaluation points can miss both X and X^2.
    # Independence of their coefficient vectors does not multiply root bounds.
    assert sum(x * x % q == 0 and x == 0 for x in range(q)) == 1


def check_pinned(row):
    k, A, cap, q = row["k"], row["A"], row["budget"], P_BLS
    assert k * row["den"] == N and A == N - row["floor"] + 1
    margin = Q(q - 1, q) ** 2 / 2**128 - flat(k, A, 2) / q
    allowed = (margin / cap) ** 4
    slack = allowed * q**4 - 1
    assert margin > 0 and 0 < slack < 1
    b = next(i for i in range(255) if passes(k, A, cap, 2, 2, q**4 * 2**i, 0, 128))
    assert b > 0 and not passes(k, A, cap, 2, 2, q**4 * 2 ** (b - 1), 0, 128)
    assert 2**b <= q and passes(k, A, cap, 2, 2, q**4 * 2**36, 0, 128)
    lower = ceil(((k - 2) // 2) / allowed)
    upper = ceil((2 * k * 255 + 1) * 3 * q**4 / slack**2)
    assert upper >= lower and q < 2**255
    short = bits(k, A, cap, 3, 2, q**6, 0)
    longer = bits(k, A, cap, 4, 2, q**8, 0)
    assert short >= 173 and longer >= 208
    assert passes(k, A, cap, 3, 2, q**6, 129, 147)
    assert passes(k, A, cap, 4, 2, q**8, 179, 178)
    # Power-fold profiles, where the degree is the input count minus one.
    for inputs, degree in ((4, 12), (8, 22), (16, 44), (32, 88)):
        j = inputs + 1
        assert degree in MODULI
        assert passes(k, A, cap, j, 2, q**degree, 129, 129, inputs - 1)
        assert not passes(k, A, cap, j, 2, q**degree, 129, 129, inputs)
    # One output cannot meet this moment certificate at the same list
    # caps for any rank the flat bound can afford.
    j = 1
    while flat(k, A, j) * 2**128 < q:
        assert j < k - 1 and 2 * q**j < (2**128 * cap) ** (j + 2)
        j += 1
    print(
        f"1/{row['den']} quintic bits {b}, support bits "
        f"{(lower-1).bit_length()}..{(upper-1).bit_length()}, "
        f"one-output obstruction through j={j-1}"
    )
    return b


def check_wide(schedule, cached, recount):
    den, order, m, w, v = schedule
    errors, rank, terms, weights = cached
    k, A = N // den, N - errors
    assert 1 <= order < k <= A <= N and max(k, order, v) < P_BLS
    assert m * (A - 1) > (k - 1) * v
    if recount:
        assert block_counts(order, m, w, v) == (rank, terms, weights)
    gap = m * A * terms - (k - 1) * weights - N * rank
    assert 0 < gap <= m * terms
    cap = stage_cap(order, k, A, v)
    outputs = 1 if order == 2 else 2
    s = 32 * outputs
    score = bits(k, A, cap, 32, outputs, P_BLS**s, 129)
    average = bits(k, A, cap, 32, outputs, P_BLS**s, 0)
    assert 32 < k and score >= 131 and average >= 131
    print(
        f"1/{den} {outputs} output(s), e={errors:,}, L < 2^{cap.bit_length()}, "
        f"gap {gap:,}, average {average}, conditional {score}"
    )
    return errors


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--recount", action="store_true", help="rebuild the Taylor count tables")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_moduli()
    check_messages()
    small_fields()
    assert [check_pinned(r) for r in ROWS] == [34, 34, 36, 33]
    for profile, data in zip(SCHEDULES, COUNTS, strict=True):
        check_wide(profile, data, args.recount)
