#!/usr/bin/env python3
"""Exact checks for JointJetResultantDegree; no new list cutoff is asserted.

Symbolic resultants test sharpness and guards. Fraction arithmetic replays the
four published pinned profiles. Price comparisons are estimates for replacing
the singular recurrence; the existing list assembly is not modified.
"""

from fractions import Fraction
from itertools import product

from replay_pinned_list_floors import N, P_BLS, ROWS, price


def envelope(m, budget, weight):
    return max(0, (2 * m - 1) * budget - m * m * weight) if m else 0


def polynomial_checks():
    from sympy import Matrix, Poly, diff, expand, resultant, symbols

    x, a, b, z = symbols("x a b z")

    def degree(p, weights):
        if p == 0:
            return 0
        return max(
            sum(i * w for i, w in zip(term, weights)) for term, _ in Poly(p, x, a, b, z).terms()
        )

    sharp = 0
    for d, m, surplus, extra in product((2, 3, 4), (1, 2, 3, 4), (0, 1), (0, 1)):
        W, V = d * m + surplus, d * m + surplus + extra
        A = 1 + a ** (V - W + (d - 1) * m) * b ** (W - d * m)
        B = 1 + a ** (V - W) * b**W
        # These coefficient polynomials are coprime; Eisenstein at x over
        # Q(a,b)[x], followed by Gauss, makes A*z^m+x*B irreducible.
        assert Poly(A, a, b).gcd(Poly(B, a, b)).total_degree() == 0
        p = A * z**m + x * B
        res = resultant(p, diff(p, z), z)
        expected = m**m * A**m * (x * B) ** (m - 1)
        assert expand(res - expected) == 0
        assert degree(p, (0, 1, 1, 1)) == V
        assert degree(p, (0, 0, 1, d)) == W
        assert degree(res, (0, 1, 1, 1)) == envelope(m, V, 1)
        assert degree(res, (0, 0, 1, d)) == envelope(m, W, d)
        for u, step in ((1, 0), (0, 1), (2, 3)):
            assert degree(res, (0, u, u + step, u + d * step)) == envelope(
                m, u * V + step * W, u + d * step
            )
        sharp += 1

    # Deterministic mixed-support polynomials, including cancellations and gaps.
    mixed = 0
    for d, m, seed in product((2, 3), (1, 2, 3), range(8)):
        p = z**m + (seed - 3) * a * b * z ** (m - 1) + (seed % 3) * b**2 + x * a + 1
        res = resultant(p, diff(p, z), z)
        V = degree(p, (0, 1, 1, 1))
        W = degree(p, (0, 0, 1, d))
        assert degree(res, (0, 1, 1, 1)) <= envelope(m, V, 1)
        assert degree(res, (0, 0, 1, d)) <= envelope(m, W, d)
        mixed += 1

    # Dropping the compatible-cap guard is false, even for an irreducible linear equation.
    p = (1 + a) * z + x
    res = resultant(p, diff(p, z), z)
    assert degree(res, (0, 1, 1, 1)) == 1 > envelope(5, 2, 1)
    # Weight zero and all-zero budgets are permitted for the degree theorem.
    assert degree(resultant(z**3 + x, 3 * z**2, z), (0, 0, 0, 0)) == 0
    # Degree bounds alone do not imply nonvanishing: repeated factors and inseparability.
    p = (z - a) ** 2
    assert resultant(p, diff(p, z), z) == 0
    p2 = Poly(z**2 + x, z, x, modulus=2)
    assert p2.diff(z).is_zero
    # An inactive top jet is retained as coeff 0, not replaced by the 0-by-0 resultant 1.
    assert Matrix.zeros(0, 0).det() == 1
    assert resultant(a + x, 0, z) == 0  # Sympy uses a different zero-polynomial convention.
    # Index zero can hide arbitrarily high degree in Y_0.
    assert degree(a**20 + x, (0, 0, 1, 3)) == 0
    print(
        f"symbolic checks: {sharp} simultaneous sharpness families, {mixed} mixed supports, 6 guard controls"
    )


def arithmetic_checks():
    count = 0
    for d in range(5):
        for c in range(1, 8):
            for J in range(c * d, c * d + 8):
                for m in range(1, c + 1):
                    assert envelope(m, J, d) <= envelope(c, J, d)
                    assert envelope(m, J, d) + m * m * d == (2 * m - 1) * J
                    for K in (0, 1, 7):
                        assert envelope(m, J, d) + K <= envelope(m, J + K, d)
                    count += 1
    for d, m, n, s, t in product(range(4), range(1, 7), range(1, 7), range(4), range(4)):
        J, K = m * d + s, n * d + t
        assert envelope(m, J, d) + envelope(n, K, d) <= envelope(m + n, J + K, d)
        count += 1
    print(f"integer envelope checks: {count}")


def improved_price(k, A, V, W, c):
    value = Fraction(0)
    stages = []
    for d in (3, 2, 1):
        c = min(c, V, W // d)
        value += V * Fraction(k * N * max(1, 2 * (V - 1)), A) ** d
        # Retain inactive factors. For these production profiles c >= 2, so
        # the max is redundant; it is needed for general low-budget inputs.
        V, W = max(V, envelope(c, V, 1)), max(W, envelope(c, W, d))
        stages.append((c, V, W))
        c = V
    return value + V, stages


def ceil(q):
    return -(-q.numerator // q.denominator)


def replay():
    budget = P_BLS // 2**128
    for row in ROWS:
        k, A, m, W, V, c = (row[key] for key in ("k", "A", "m", "W", "V", "c"))
        old = price(k, A, V, c, 3, True)
        new, stages = improved_price(k, A, V, W, c)
        regular = V * Fraction(k * N * max(1, 2 * (V - 1)), A) ** 3
        assert regular < new < old <= budget
        assert ceil(old) == row["budget"]
        assert 0 < (old - new) / old < Fraction(4, 10**6)
        # Replay the original exact source certificate and its failed predecessor.
        assert row["source"] == m * A * row["Z"] - (k - 1) * row["T"]
        assert row["source"] > N * row["rank"] >= row["source"] - m * row["Z"]

        def at(a, mode):
            if mode == "old":
                return price(k, a, V, c, 3, True)
            if mode == "new":
                return improved_price(k, a, V, W, c)[0]
            return V * Fraction(k * N * max(1, 2 * (V - 1)), a) ** 3

        def crossing(mode):
            lo, hi = k, N
            while lo < hi:
                mid = (lo + hi) // 2
                if at(mid, mode) <= budget:
                    hi = mid
                else:
                    lo = mid + 1
            assert at(lo, mode) <= budget < at(lo - 1, mode)
            return lo

        costs = {mode: crossing(mode) for mode in ("old", "new", "regular")}
        assert costs["regular"] < costs["new"] < costs["old"] < A
        # All three combined source/price tests still have minimum A equal to the
        # original source boundary. These are not improved list-radius certificates.
        assert all(max(A, bound) == A for bound in costs.values())
        print(
            f"1/{row['den']}: stages(c,V,W)={stages}; new charge ceiling={ceil(new)}; "
            f"price-only A crossings={costs}; fixed-profile certificate gain=0"
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    polynomial_checks()
    arithmetic_checks()
    replay()
