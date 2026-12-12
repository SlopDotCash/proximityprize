"""Independent finite controls for the Taylor-row test in saturated-contact.md."""

import unittest
from math import comb
from random import Random

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def rank(columns, p):
    pivots = {}
    for column in columns:
        v = list(column)
        for i in range(len(v)):
            lead = v[i] % p
            if not lead:
                continue
            if i not in pivots:
                inv = pow(lead, -1, p)
                pivots[i] = [(inv * x) % p for x in v]
                break
            v = [(x - lead * y) % p for x, y in zip(v, pivots[i])]
    return len(pivots)


def operator_column(coeffs, k, j, p):
    """All coefficients of L(X^j), including rows of degree >= k."""
    result = [0] * (k + max(map(len, coeffs)))
    for i, poly in enumerate(coeffs[: j + 1]):
        for b, value in enumerate(poly):
            result[j - i + b] += comb(j, i) * value
    return [x % p for x in result]


def shifted(poly, a, p):
    return [
        sum(comb(j, i) * poly[j] * a ** (j - i) for j in range(i, len(poly))) % p
        for i in range(len(poly))
    ]


def prefix_ranks(coeffs, k, a, p):
    """Solve for the Taylor rows at a regular numeric centre by the ODE."""
    r = len(coeffs) - 1
    local = [shifted(poly, a, p) for poly in coeffs]
    if local[-1][0] == 0:
        return None
    rows = [[int(i == j) for j in range(r)] for i in range(r)]
    for ell in range(k):
        residual = [0] * r
        for i, poly in enumerate(local):
            for b, value in enumerate(poly[: ell + 1]):
                idx = ell - b + i
                if idx == ell + r:
                    continue
                multiplier = comb(idx, i) * value
                for j in range(r):
                    residual[j] += multiplier * rows[idx][j]
        pivot = local[-1][0] * comb(ell + r, r)
        rows.append([(-x * pow(pivot, -1, p)) % p for x in residual])
    return [rank(rows[k : k + j], p) for j in range(r + 1)]


def mul(f, g, p):
    result = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            result[i + j] = (result[i + j] + x * y) % p
    return result


def gauge(m, r, p):
    """P^(r+1) (v/P)^[r], by successively clearing the reciprocal."""
    poly = [1]
    for i in range(1, m + 1):
        poly = mul(poly, [-i, 1], p)
    powers = [[1]]
    for _ in range(r):
        powers.append(mul(powers[-1], poly, p))
    numerator = [[1]]
    for t in range(1, r + 1):
        # numerator[t] = P^(t+1) (1/P)^[t].
        out = [0] * (m * t + 1)
        for j in range(1, min(m, t) + 1):
            deriv = [comb(i, j) * poly[i] for i in range(j, m + 1)]
            term = mul(mul(deriv, powers[j - 1], p), numerator[t - j], p)
            for i, value in enumerate(term):
                out[i] = (out[i] - value) % p
        numerator.append(out)
    return [mul(powers[i], numerator[r - i], p) for i in range(r + 1)]


class TaylorRows(unittest.TestCase):
    def check_rank(self, coeffs, k, p):
        r = len(coeffs) - 1
        full = rank([operator_column(coeffs, k, j, p) for j in range(k)], p)
        expected = r - (k - full)
        # Every regular specialization gives a lower bound on generic rank.
        # The full operator gives an independent upper bound at every centre.
        for a in range(2 * k + 1):
            observed = prefix_ranks(coeffs, k, a, p)
            if observed is None:
                continue
            self.assertLessEqual(observed[-1], expected)
            if observed == [min(j, expected) for j in range(r + 1)]:
                return expected
        self.fail("no tested centre attains the polynomial operator bound")

    def test_exceptional_centre(self):
        for r in range(1, 6):
            k, p = 11, 65537
            coeffs = [[0] * k + [-1]] + [[0]] * (r - 1) + [[1]]
            self.assertEqual(prefix_ranks(coeffs, k, 0, p), [0] * (r + 1))
            self.assertEqual(self.check_rank(coeffs, k, p), r)

    def test_sharp_examples(self):
        for p in (65537, BLS):
            k = 10
            for r in range(1, 6):
                for rho in range(r + 1):
                    m = k - r + rho
                    coeffs = gauge(m, r, p)
                    self.assertEqual(self.check_rank(coeffs, k, p), rho)
                    for a in range(1, m + 1):
                        local = [shifted(poly, a, p) for poly in coeffs]
                        for i, poly in enumerate(local):
                            self.assertTrue(poly[i] and not any(poly[:i]))
                            if i:
                                self.assertFalse(
                                    any(
                                        (x + y) % p
                                        for x, y in zip(
                                            poly[: r + 1], [0] + local[i - 1]
                                        )
                                    )
                                )
                        # The last variable has coefficient T times the separant.
                        self.assertNotEqual(local[r][r], 0)

    def test_variable_orders(self):
        rng = Random(911)
        for p in (65537, BLS):
            for r in range(1, 6):
                for _ in range(10):
                    k = rng.randrange(r + 2, 18)
                    coeffs = [
                        [rng.randrange(p) for _ in range(rng.randrange(1, 10))]
                        for _ in range(r + 1)
                    ]
                    for i in range(rng.randrange(r + 1)):
                        coeffs[i] = [0]
                    self.check_rank(coeffs, k, p)


if __name__ == "__main__":
    unittest.main()
