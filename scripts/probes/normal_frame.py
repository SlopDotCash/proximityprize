"""Rational and finite-field checks for normal-frame.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from math import ceil, comb

if __package__:
    from . import kernel_slicing as ks
    from .probe_named_cubic_opposite import PRIMES
else:
    import kernel_slicing as ks
    from probe_named_cubic_opposite import PRIMES

Q, H, D = ks.Q, ks.H, ks.D
U = F("0.524294583")
C0 = F(33, 63) + F(1, 10**7)


def flag_layer(b, probabilities):
    size = b + 30
    count = comb(size, b)
    old = ks.excess(b, C0, probabilities)
    limit = F(comb(size - 1, b - 2), b - 1)
    avg = F(count, Q)
    if avg < (2 / C0 - 1) * limit:
        return old
    equal = sum(
        F(comb(b, i) * comb(30, i), count) * probabilities[i]
        for i in range(min(b, 30) + 1)
    )
    variance = count**2 * equal / Q - avg**2
    assert variance >= 0 and avg > limit
    return min(old, (1 - C0) * limit * variance / (avg * (avg - limit) ** 2))


def flag(populations):
    prob = ks.collisions()
    loss = (1 - C0) * ks.unique_pair() + sum(flag_layer(b, prob) for b in range(3, 34))
    odd = F(sum(populations[1::2]), sum(populations))
    explicit = C0 + loss / odd
    assert C0 + loss < F("0.524052104") and explicit < U
    print(
        "flag bounds in billionths", ceil(10**9 * (C0 + loss)), ceil(10**9 * explicit)
    )


def remove(rows, x):
    """Divide the subset generating function by the factor for exponent x."""
    out = [rows[0]]
    for row in rows[1:]:
        last = out[-1]
        out.append([v - w for v, w in zip(row, last[-x:] + last[:-x], strict=True)])
    return out


def phase_variance(populations):
    """First and second moments of the number of phase-one completions."""
    rows = ks.phases(1)[:33]
    first = second = 0
    for x in range(1, Q):
        target = (1 - x) % Q
        base = remove(rows, x)
        first += base[32][target]
        for b in range(Q):
            y = (x + 33 * b) % Q
            if y == b:
                continue
            block = base
            for z in {b, y} - {0, x}:
                block = remove(block, z)
            second += block[32][target]
    assert first == 33 * populations[1]
    mean = F(Q * first, comb(Q, 32))
    moment = F(Q * second, comb(Q, 32))
    assert mean == F(444157897778528, 28655348233771)
    assert moment == F(698591352307419136, 2836879475143329)
    assert 0 < moment / mean**2 - 1 < F(1, 40)
    print("completion moments", mean, moment)


def bad(r, length):
    t = length - (r - 31) + 1
    assert 1 <= t <= 32 and length <= r
    return sum(
        F(
            comb(length, t) * comb(32, t),
            comb(32 - min(i - 1, r - i - length), t) * comb(32 + t, t),
        )
        for i in range(1, r - length + 1)
    )


def exclude(r, limit, frames, tails):
    assert ks.A < limit < 33 * H - 1 and 32 <= r < D
    for length, p in frames:
        e = bad(r, length)
        assert 0 < e < 1 and e + p < 1
        assert (1 - e - p) ** 2 > e * (1 - e) / 40
        print("order, length, bad bound, phase-one good bound", r, length, e, p)
    d = F(limit, D - r)
    lam = F(ks.B - limit, ks.B - D + r)
    low = (lam - U * d) / (1 - U)
    assert 0 < low < lam < d
    points = {low, lam, d}
    slope = D - r - H + 1
    offset = 33 * H - 1 - limit
    assert slope > 0 and offset > 0
    for length, _ in frames:
        den = (length + 1) * H + r
        points.add((lam * den - offset) / (den + slope))
    for x in sorted(points):
        if not low <= x <= d:
            continue
        v = max(0, lam - x)
        lower = v
        last = prior = 0
        for length, p in frames:
            assert length > last and prior <= p <= 1
            k = (offset + slope * x) / ((length + 1) * H + r)
            lower += (p - prior) * max(0, k - v)
            prior, last = p, length
        assert lower > U * (d - x)
    for (s, m), tail in zip(
        ((524200000, 1790800000000000), (529000000, 1829200000000000)),
        tails,
        strict=True,
    ):
        assert r < s < D and 0 < tail < m
        assert tail == (limit - ks.A) * m // (limit - D + s) + 1
    print("excluded through, cutoff, tail bounds", r, limit, tails)


def inverse(matrix, p):
    """Invert a square matrix mod p, rejecting singular inputs."""
    n = len(matrix)
    rows = [row + [int(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if rows[i][j] % p)
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = pow(rows[j][j], -1, p)
        rows[j] = [x * scale % p for x in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                a = rows[i][j]
                rows[i] = [
                    (x - a * y) % p for x, y in zip(rows[i], rows[j], strict=True)
                ]
    return [row[n:] for row in rows]


def frame(p):
    """Build an order-40 frame, checking high coefficients as polynomials in Z."""
    assert (p - 1) % ks.N == 0
    root = next(
        pow(a, (p - 1) // ks.N, p)
        for a in range(2, 512)
        if pow(a, (p - 1) // 2, p) == p - 1
    )
    assert pow(root, ks.N, p) == 1 and pow(root, ks.N // 2, p) != 1
    zeta = pow(root, H, p)
    assert (sum(range(1, 33)) + 49) % Q == 1
    w = [1]
    for j in range(1, 33):
        z = pow(zeta, j, p)
        w = [(a - b * z) % p for a, b in zip([0] + w, w + [0], strict=True)]
    r = 40
    c = r - 31
    indices = range(r + 1)
    transform = inverse([[comb(i + j, r) for j in indices] for i in indices], p)

    # For input p_i=1 and p_j=0 elsewhere, [T^k](1+T)^l C(1+T).
    def entry(i, l, k):
        return sum(transform[a][i] * comb(l + a, k) for a in indices) % p

    high = [
        [[entry(i, l, k) for l in range(33)] for i in indices] for k in range(32, r + 1)
    ]
    # For low coefficients only the specialization Z=2 is needed.
    low = [
        [
            sum(v * pow(2, l, p) * entry(i, l, k) for l, v in enumerate(w)) % p
            for i in indices
        ]
        for k in range(32)
    ]

    def column(i):
        return [w[i - k] if 0 <= i - k <= 32 else 0 for k in range(c)]

    basis = []
    for end in range(c, r + 1):
        mat = [
            list(row)
            for row in zip(*(column(i) for i in range(end - c, end)), strict=True)
        ]
        v = [
            -sum(x * y for x, y in zip(row, column(end), strict=True)) % p
            for row in inverse(mat, p)
        ] + [1]
        for table in high:
            coeff = [0] * (33 + c)
            for s, scalar in enumerate(v):
                for l, z in enumerate(w):
                    coeff[l + c - s] += scalar * z * table[end - c + s][l]
            assert all(x % p == 0 for x in coeff)
        basis.append(
            [
                sum(
                    scalar * 2 ** (c - s) * row[end - c + s]
                    for s, scalar in enumerate(v)
                )
                % p
                for row in low
            ]
        )
    assert len(inverse(basis, p)) == 32
    print("order-40 frame rank 32 at", p)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    assert Q == 64 and H == 2**24 and D == 32 * H - 1 and ks.A == 549453955
    populations = ks.phases(1)[33]
    flag(populations)
    phase_variance(populations)
    exclude(39, 549752581, [(11, F(".35"))], (995713446710, 1008055281147))
    exclude(
        40, 549542612, [(12, F(".11486")), (13, F(".5"))], (295726065100, 299390542465)
    )
    assert bad(41, 12) == F(880, 357)
    for p in (ks.BLS, *PRIMES):
        frame(p)


if __name__ == "__main__":
    verify()
