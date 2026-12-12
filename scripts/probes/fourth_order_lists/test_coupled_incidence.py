"""Independent small controls for the new counter and exact charge arithmetic."""

import os
import subprocess
import unittest
from fractions import Fraction as F
from itertools import product

if __package__:
    from . import coupled_incidence as ci
    from . import full_planes as fp
else:
    import coupled_incidence as ci
    import full_planes as fp


def points(t, W, M, c):
    return [
        (x, q, u, r)
        for x in range(min(t, W) + 1)
        for q in range(x + 1)
        for u in range(q + 1)
        for r in range(min(u, c) + 1)
        if M <= x + q + u + r <= W
    ]


def tail(t, W, M, c, y):
    z = W + 1 - M
    return [
        (i, j, a, r)
        for r in range(min(c + 1, z))
        for a in range((y - 1) // 3 + 1)
        if a + 2 * r < z + c
        for j in range((y - 1 - 3 * a - 4 * r) // 2 + 1)
        for i in range(
            min(
                y - 1 - 2 * j - 3 * a - 4 * r,
                t - j - a - r,
                (4 * t - M - 3 * j - 2 * a - r) // 4,
            )
            + 1
        )
    ]


def rank(matrix, p=65537):
    basis = {}
    for row in matrix:
        row = [x % p for x in row]
        for j in range(len(row)):
            x = row[j]
            if not x:
                continue
            if j in basis:
                row = [(a - x * b) % p for a, b in zip(row, basis[j])]
            else:
                inv = pow(x, -1, p)
                basis[j] = [a * inv % p for a in row]
                break
    return len(basis)


def monomial(pt, exponents):
    v = 1
    for x, e in zip(pt, exponents):
        v = v * pow(x, e, 65537) % 65537
    return v


class VerifierTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ctx = fp.compile_counter(os.environ.get("TMPDIR"))
        cls.exe = cls.ctx.__enter__()
        cls.oldctx = ci.fi.ap.compile_counter()
        cls.oldexe = cls.oldctx.__enter__()

    @classmethod
    def tearDownClass(cls):
        cls.oldctx.__exit__(None, None, None)
        cls.ctx.__exit__(None, None, None)

    def test_invalid_stride(self):
        for stride in (0, -1):
            with self.assertRaises(ValueError):
                fp.savings(self.exe, 4, 8, 0, [], stride)
            result = subprocess.run(
                [str(self.exe), str(stride)],
                input="4 8 0\n",
                text=True,
                capture_output=True,
                check=False,
            )
            self.assertNotEqual(result.returncode, 0)

    def test_old_bound_independent_compiler(self):
        count = 0
        for m, W, c in [(4, 8, 0), (9, 10, 1), (13, 15, 3), (18, 19, 4), (24, 20, 2)]:
            rows = [
                (t, y, y + 1)
                for t in range(m + W)
                for y in range(1, W + 1)
                if 1 <= m + y - t <= W
            ]
            old = ci.fi.ap.savings(self.oldexe, m, W, c, rows)
            new = fp.savings(self.exe, m, W, c, rows, 1)
            self.assertEqual(old, [r[0] for r in new])
            count += len(rows)
        print("independent adaptive block comparisons", count, flush=True)

    def test_homogeneous_layers(self):
        count = 0
        for m, W, c in [(4, 8, 0), (7, 7, 1), (8, 10, 2), (11, 10, 2)]:
            previous = 0
            for v in range(9):
                board = fp.FullPlaneBoard(m, W, v, c).recompute(self.exe, 1)
                _, actual = ci.fi.ap.tq.direct(m, v, W, c)
                self.assertGreaterEqual(board.r - previous, actual)
                previous = board.r
                count += 1
        print("direct homogeneous layer comparisons", count, flush=True)

    def test_evaluation_ranks(self):
        cases = [
            (15, 21, 9, 0, 17),
            (14, 20, 14, 1, 17),
            (11, 22, 11, 1, 19),
            (22, 22, 12, 7, 21),
            (18, 18, 8, 3, 18),
            (12, 19, 11, 1, 18),
        ]
        for t, W, M, c, y in cases:
            old, extra, _, _ = fp.savings(
                self.exe, M + t - y, W, c, [(t, y, y + 1)], 1
            )[0]
            es = tail(t, W, M, c, y)
            actual = rank([[monomial(pt, e) for e in es] for pt in points(t, W, M, c)])
            bound = len(es) - old - extra
            self.assertLessEqual(actual, bound)
            print(
                "evaluation rank",
                (t, W, M, c, y),
                "columns",
                len(es),
                "actual",
                actual,
                "bound",
                bound,
                flush=True,
            )
        # Counterexample to an exact-rank interpretation of this upper bound.
        self.assertEqual(len(tail(14, 20, 14, 1, 17)), 279)

    def test_interval_populations(self):
        checks = 0
        for W in range(1, 15):
            cap = 4 * W + 8
            G = [0] + [1] * cap
            for w in (1, 2, 3):
                for i in range(w + 1, cap + 1):
                    G[i] += G[i - w]
            prefs = {s: G[:] for s in range(1, 5)}
            for s, f in prefs.items():
                for i in range(s, cap + 1):
                    f[i] += f[i - s]

            def at(f, i):
                return f[i] if i > 0 else 0

            def u(lo, hi, C, shift, prefs=prefs):
                lo = max(lo, shift)
                if lo >= hi:
                    return 0
                ans = 0
                for mask in range(8):
                    k = mask.bit_count()
                    j = sum(q for q in range(1, 4) if mask & (1 << (q - 1)))
                    f = prefs[k + 1]
                    z = C + k * shift - j
                    ans += (-1) ** k * (
                        at(f, z - (k + 1) * lo) - at(f, z - (k + 1) * hi)
                    )
                return ans

            for M in range(1, W + 1):
                for c in range(W // 4 + 2):
                    hist = [0] * (W + 1)
                    for pt in points(W, W, M, c):
                        hist[pt[0]] += 1
                    for lo in range(W + 1):
                        for hi in range(lo, W + 2):
                            got = (
                                u(lo, hi, W + 1, 0)
                                - u(lo, hi, M, 0)
                                - u(lo, hi, W + 1 - 3 * (c + 1), c + 1)
                                + u(lo, hi, M - 3 * (c + 1), c + 1)
                            )
                            self.assertEqual(got, sum(hist[lo:hi]))
                            checks += 1
        print("exact interval comparisons", checks, flush=True)

    def test_deletion_additivity_and_positivity(self):
        # Independent mixed directional derivative of the chamber volume
        # V(E,C)=(5*E*C^4-H4*C^5)/4!, normalized by 3!/5!.
        # Extract its xy coefficient after E->E+s*x+v*y, C->C+t*x+W*y
        # using truncated bivariate polynomial multiplication.
        def mul(a, b):
            out = {}
            for (i, j), x in a.items():
                for (k, l), y in b.items():
                    if i + k <= 1 and j + l <= 1:
                        out[i + k, j + l] = out.get((i + k, j + l), 0) + x * y
            return out

        def power(a, n):
            out = {(0, 0): F(1)}
            for _ in range(n):
                out = mul(out, a)
            return out

        count = 0
        for s in range(5, 30):
            for t in range(4, s + 1):
                E, C = 2 * (s - 1), 2 * t - 7
                v, W = 73, 29
                ep = {(0, 0): E, (1, 0): s, (0, 1): v}
                cp = {(0, 0): C, (1, 0): t, (0, 1): W}
                xy = (
                    5 * mul(ep, power(cp, 4)).get((1, 1), 0)
                    - F(25, 12) * power(cp, 5).get((1, 1), 0)
                ) / 480
                self.assertEqual(ci.deletion(s, t, v, W), xy)
                self.assertGreaterEqual(xy, 0)
                count += 1
        print("independent mixed-volume coefficients", count, flush=True)

    def test_coarse_loss_direct(self):
        ci.fi.hm.controls()

    def test_weighted_loss_is_not_monotone(self):
        # The sharper weighted loss is deliberately excluded from terminal cuts.
        def direct(w):
            answer = 0
            for xs in product(range(8), repeat=5):
                degree = sum(xs)
                weight = sum(j * x for j, x in enumerate(xs))
                for i in range(1, 4):
                    if degree + 2 * i > 7 or weight + w * i > 8 or xs[4] + i > 3:
                        continue
                    K = 6 - i * (10 - w + 5) - 5 * degree + weight
                    answer += max(0, K + 5) - max(0, K)
            return answer

        self.assertEqual((direct(4), direct(5)), (0, 1))

    def test_cut_coverage(self):
        for _, _, one, two in ci.PARAMETERS:
            cuts = ci.cuts_for(one, two)
            self.assertIn(((4 + len(one) + 3) // 4, 4 + len(one), 1, False), cuts)
            self.assertIn(((8 + len(two) + 3) // 4, 8 + len(two), 2, False), cuts)
            if 0 in two:
                self.assertIn((2, 8, 2, True), cuts)
                self.assertIn((12, 8, 2, False), cuts)


if __name__ == "__main__":
    unittest.main(verbosity=2)
