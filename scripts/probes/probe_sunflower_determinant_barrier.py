#!/usr/bin/env python3
"""Exact certificates for sunflower-determinant-barrier.md (no random sampling).

The probabilistic existence and large-order counting arguments are written
proofs. This script verifies their finite arithmetic and independently tests
local charges and deletion costs. It does not construct RS messages.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

N = 1 << 30
RATES = (
    (2, 11, 16, 725979860),
    (4, 15, 32, 479082833),
    (8, 5, 16, 316719885),
    (16, 7, 32, 210474785),
)


def charge(rows, width):
    """Maximum intersection deficiency over nonempty row subsets."""
    r = len(rows)
    best = 0
    for subset in range(1, 1 << r):
        common = (1 << width) - 1
        for j, row in enumerate(rows):
            if subset >> j & 1:
                common &= row
        best = max(best, subset.bit_count() + common.bit_count() - width)
    return best


def matching_charge(rows, width):
    """Independent Hall-deficiency computation by maximum zero matching."""
    reachable = {0}
    for row in rows:
        nxt = set(reachable)
        for used in reachable:
            for c in range(width):
                if not (row | used) >> c & 1:
                    nxt.add(used | (1 << c))
        reachable = nxt
    return len(rows) - max(mask.bit_count() for mask in reachable)


def matching_witness(rows, width):
    reachable = {0: ()}
    for row in rows:
        nxt = {used: witness + (None,) for used, witness in reachable.items()}
        for used, witness in reachable.items():
            for c in range(width):
                if not (row | used) >> c & 1:
                    nxt[used | (1 << c)] = witness + (c,)
        reachable = nxt
    best = max(reachable, key=int.bit_count)
    return reachable[best]


def binary_rank(rows, width):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length() - 1
            if p in pivots:
                row ^= pivots[p]
            else:
                pivots[p] = row
                break
    return len(pivots)


def refined_moment(r, beta):
    total = Q(1)
    for d in range(1, r + 1):
        tail = Q(0)
        for s in range(d, r + 1):
            p = beta**s
            c = r + 1 + d - s
            tail += comb(r, s) * sum(
                (comb(r + 1, j) * p**j * (1 - p) ** (r + 1 - j) for j in range(c, r + 2)), Q(0)
            )
        total += (1 << (d - 1)) * min(Q(1), tail)
    return total


def rectangle_moment(r, numerator, denominator, powers):
    # One common dyadic denominator, avoiding repeated giant rational gcds.
    v = denominator.bit_length() - 1
    assert denominator == 1 << v
    max_e = r * (r + 1)
    den = 1 << (v * max_e)
    num = den
    for d in range(1, r + 1):
        for s in range(d, r + 1):
            c = r + 1 + d - s
            e = s * c
            coeff = (1 << (d - 1)) * comb(r, s) * comb(r + 1, c)
            num += (coeff * powers[e]) << (v * (max_e - e))
    return num, den


def local_checks():
    histograms = {}
    for r in (2, 3):
        width = r + 1
        hist = [0] * (r * width + 1)
        for rows in product(range(1 << width), repeat=r):
            d = charge(rows, width)
            assert d == matching_charge(rows, width)
            witness = matching_witness(rows, width)
            chosen = [c for c in witness if c is not None]
            assert len(set(chosen)) == len(chosen) == r - d
            vectors = []
            for row, c in zip(rows, witness):
                assert c is None or not (row >> c & 1)
                vectors.append(0 if c is None else (1 << r) - 1 if c == 0 else 1 << (c - 1))
            assert binary_rank(vectors, r) == r - d
            # Extend by different projected coordinate vectors; determinant
            # is a unit over every field (the integer matrix is unimodular).
            unused = iter(c for c in range(width) if c not in chosen)
            extension = [next(unused) if c is None else c for c in witness]
            full = [(1 << r) - 1 if c == 0 else 1 << (c - 1) for c in extension]
            assert len(set(extension)) == r and binary_rank(full, r) == r
            hist[sum(row.bit_count() for row in rows)] += 1 << d
            for j, row in enumerate(rows):
                for c in range(width):
                    if row >> c & 1:
                        cropped = list(rows)
                        cropped[j] &= ~(1 << c)
                        assert charge(cropped, width) <= d
        histograms[r] = hist
    # Symbolic coefficient expansion, independently recovering the r=2 formula.
    coefficients = [
        sum(histograms[2][w] * comb(6 - w, k - w) * (-1) ** (k - w) for w in range(k + 1))
        for k in range(7)
    ]
    assert coefficients == [1, 0, 0, 2, 3, -6, 4]
    for _, a, b, _ in RATES:
        beta = Q(a, b)
        exact3 = sum(Q(v) * beta**w * (1 - beta) ** (12 - w) for w, v in enumerate(histograms[3]))
        assert exact3 <= refined_moment(3, beta)
    # All 3^9 original/cropped membership patterns on three sites.
    equality_seen = False
    for states in product(range(3), repeat=9):
        original = [{x for x in range(3) if states[3 * i + x] >= 1} for i in range(3)]
        cropped = [{x for x in range(3) if states[3 * i + x] == 2} for i in range(3)]
        double = sum(sum(x in s for s in original) == 2 for x in range(3))
        flower = cropped[0] & cropped[1] == cropped[0] & cropped[2] == cropped[1] & cropped[2]
        deletions = sum(len(s - t) for s, t in zip(original, cropped))
        if flower:
            assert double <= deletions
            equality_seen |= double == deletions > 0
    assert equality_seen  # strict inequality in the obstruction is necessary
    print("PASS: exhaustive charges, matching dual, monotonicity, and nonuniform cropping")


def dependent_product_checks():
    """Exact tiny controls of repeated Holder, not production sampling."""
    cases = 0
    n = 4
    for r in (2, 3):
        width = r + 1
        local = {rows: charge(rows, width) for rows in product(range(1 << width), repeat=r)}
        for shifts in combinations(range(n), r):
            reads = [sum((x + a) % n == y for x in range(n) for a in shifts) for y in range(n)]
            assert reads == [r] * n
            global_hist = [0] * (n * width + 1)
            for columns in product(range(1 << width), repeat=n):
                degree = sum(local[tuple(columns[(x + a) % n] for a in shifts)] for x in range(n))
                global_hist[sum(x.bit_count() for x in columns)] += 1 << degree
            for beta in (Q(1, 2), Q(3, 4)):
                lhs = sum(
                    Q(v) * beta**w * (1 - beta) ** (n * width - w)
                    for w, v in enumerate(global_hist)
                )
                rhs = sum(
                    (1 << (r * d))
                    * beta ** sum(x.bit_count() for x in rows)
                    * (1 - beta) ** (r * width - sum(x.bit_count() for x in rows))
                    for rows, d in local.items()
                )
                assert lhs**r <= rhs**n
                cases += 1
    # A repeated shift destroys the iid local-matrix law.
    beta = Q(1, 2)
    repeat = sum(
        Q(comb(3, c)) * beta**c * (1 - beta) ** (3 - c) * (1 << max(0, c - 1)) for c in range(4)
    )
    iid = 1 + 2 * beta**3 + 3 * beta**4 - 6 * beta**5 + 4 * beta**6
    assert repeat > iid
    print(f"PASS: {cases} exact dependent-product controls and repeated-shift negative control")


def finite_moments():
    checked = 0
    for q, a, b, _ in RATES:
        beta = Q(a, b)
        for r in range(2, 10):
            mu = (
                1 + 2 * beta**3 + 3 * beta**4 - 6 * beta**5 + 4 * beta**6
                if r == 2
                else refined_moment(r, beta)
            )
            assert mu**64 <= 2 ** (64 * r // q - 1), (q, r)
            checked += 1
        powers = [1]
        for _ in range(63 * 64):
            powers.append(powers[-1] * a)
        for r in range(10, 64):
            num, den = rectangle_moment(r, a, b, powers)
            assert num ** (2 * q) <= (den ** (2 * q) << r), (q, r)
            if r <= 12:
                # Independent Fraction expression checks the common-denominator code.
                direct = 1 + sum(
                    (
                        Q((1 << (d - 1)) * comb(r, s) * comb(r + 1, r + 1 + d - s))
                        * beta ** (s * (r + 1 + d - s))
                        for d in range(1, r + 1)
                        for s in range(d, r + 1)
                    ),
                    Q(0),
                )
                assert Q(num, den) == direct
            checked += 1
    assert checked == 248
    print("PASS: 248 exact finite moment inequalities (four rates, orders 2..63)")


def envelope_controls():
    """Recheck the large-order split against exact rectangle sums."""
    for r in (64, 65, 66, 96, 128):
        h = r // 2
        beta = Q(3, 4)
        # Common denominator; partition the same exact sum by the smaller side.
        den = 1 << (2 * r * (r + 1))
        powers = [1]
        for _ in range(r * (r + 1)):
            powers.append(powers[-1] * 3)
        small = large = 0
        for s in range(1, r + 1):
            for c in range(1, r + 2):
                if s + c < r + 2:
                    continue
                e = s * c
                term = comb(r, s) * comb(r + 1, c) * powers[e] << (
                    s + c - r - 2 + 2 * (r * (r + 1) - e)
                )
                if min(s, c) <= h:
                    small += term
                else:
                    large += term
        A = 2 * (r + 1) * (r + 2) * beta ** (h + 2)
        B = (1 << (3 * r)) * beta ** ((h + 1) ** 2)
        assert Q(small, den) <= A / ((r + 2) * (1 - A))
        assert Q(large, den) <= B
        assert 1 + Q(small + large, den) < Q(3, 2)
    for r in (256, 257):
        b = Q(7, 8)
        A = 2 * (r + 1) * (r + 2) * b ** (r // 2 + 2)
        B = (1 << (3 * r)) * b ** ((r // 2 + 1) ** 2)
        assert A < Q(1, 2) and B < Q(1, 4)
    assert Q(7, 6) ** 8 > 2
    assert 64 * Q(7, 8) ** 259 < 1
    assert 256**2 - 25 * 256 - 68 > 0
    # Independent finite checks of the rectangle-area identity used for tilting.
    for r in range(1, 80):
        for d in range(1, r + 1):
            for side in range(d, r + 1):
                c = r + 1 + d - side
                assert side * c - d * (r + 1) == (side - d) * (r + 1 - side) >= 0
    print("PASS: five exact envelope controls; tilted bases and rectangle identity")


def constants_and_tails():
    for r in (64, 65):
        A = 2 * (r + 1) * (r + 2) * Q(3, 4) ** (r // 2 + 2)
        B = 2 ** (3 * r) * Q(3, 4) ** ((r // 2 + 1) ** 2)
        assert A < Q(1, 2) and B < Q(1, 4)
        assert 1 + A / ((r + 2) * (1 - A)) + B < Q(3, 2)
    assert 64 * Q(3, 4) ** 67 < 1
    # General two-step A ratio has positive difference r^2-9r-28.
    assert 64**2 - 9 * 64 - 28 > 0
    for q, a, b, target in RATES:
        beta = Q(a, b)
        assert Q(1, q) - beta**2 >= Q(1, 128)
        assert 3 * beta**2 * (1 - beta) - Q(3, 32) >= Q(1, 64)
        lo = int((beta - Q(15, 512)) * N) + 1
        hi = int((beta - Q(1, 512)) * N)
        upper_size = int((beta + Q(1, 512)) * N)
        assert lo <= target <= hi and target > N // q - 1
        assert 3 * (upper_size - lo) < 3 * N // 32
        assert 3 * (upper_size - (lo - 1)) == 3 * N // 32
        if q == 2:
            assert lo <= 722292557 <= hi  # beyond written half safety
            assert lo <= 715827876 <= hi  # Round12 structured support count
        for r in range(2, 64):
            gap = Q(1, 64) if r <= 9 else Q(r, 2 * q)
            assert (N * gap - r * r) / r >= 1800000
        print(f"PASS: rate 1/{q}, exact t interval [{lo}, {hi}], candidate-next t={target}")
    # Finite product Holder: every underlying bit is read exactly r times.
    assert 2 * N * Q(1, 512) ** 2 == 8192
    assert 2 * N * Q(1, 128) ** 2 == 131072
    assert 2 * N * Q(1, 64) ** 2 == 524288
    small_count = 6 + 129 * 64 + 30 * 63
    medium_count = 8 + 129 * 256 + 30 * 255
    medium_tail = N // 16 - 256 - N // 64
    assert small_count == 10152
    assert medium_count == 40682 and medium_tail == 50331392
    # For r>=256, theta=2^(r/8) and the 7/8 envelope give E theta^delta<3/2.
    # Tail/r >= (k-r)/8-N/r^2. Split at r=4096.
    assert Q(N // 16 - 4096, 8) - Q(N, 256**2) >= 192
    assert Q(2048, 8) - Q(N, 4096**2) == 192
    # Ordered labels and shifts: <=2^(159r+129). There are <2^29 orders.
    tilted_union_margin = 33 * 256 - 129 - 29
    assert tilted_union_margin == 8290
    for q, _, _, _ in RATES:
        limit = N // q - 2048
        assert 4096 < limit < (1 << 29)
        print(f"PASS: all distinct shifts at rate 1/{q}, determinant orders through {limit}")
    exponents = (
        8192 - 130,
        131072 - 258,
        524288 - 387,
        1800000 - small_count,
        medium_tail - medium_count,
        tilted_union_margin,
    )
    assert exponents == (8062, 130814, 523901, 1789848, 50290710, 8290)
    assert min(exponents) == 8062 and len(exponents) < 8
    print("PASS: union failure < 2^-8059; all determinant orders through k-2048")
    print(
        "LIMIT: written probabilistic existence of abstract supports; no RS realization or cutoff gain"
    )


def terminal_order_obstruction():
    """Double-counting cores: blindly testing every top order is impossible."""
    M = (1 << 128) + 1
    expected = (164, 84, 55, 42)
    for (q, a, b, _), c in zip(RATES, expected):
        t = int((Q(a, b) - Q(15, 512)) * N) + 1
        k = N // q
        r = k - c + 1
        assert M * comb(t, c) > r * comb(N, c)
        assert M * comb(t, c + 1) <= (r - 1) * comb(N, c + 1)
        # Independent falling-product calculation, avoiding math.comb.
        ratio = Q(M)
        for j in range(c):
            ratio *= Q(t - j, N - j)
        assert ratio > r
        ratio *= Q(t - c, N - c)
        assert ratio <= r - 1
        assert r * c > r * (k - r)
        print(f"PASS: every such family violates an unguarded test at order {r}, core {c}")


def main():
    local_checks()
    dependent_product_checks()
    finite_moments()
    envelope_controls()
    constants_and_tails()
    terminal_order_obstruction()


if __name__ == "__main__":
    main()
