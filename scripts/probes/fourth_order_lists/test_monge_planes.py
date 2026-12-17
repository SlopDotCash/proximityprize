"""Compare the all-band counter to independent exhaustive counts and matrices."""

import subprocess
import unittest
from collections import Counter

if __package__:
    from . import monge_planes as mp
    from . import test_coupled_incidence as control
else:
    import monge_planes as mp
    import test_coupled_incidence as control


def direct_bound(t, W, M, c, y):
    points = control.points(t, W, M, c)
    cols = control.tail(t, W, M, c, y)
    B = min(W, t)
    freq = Counter(x[0] for x in points)
    sizes = sorted(freq[x] for x in range(B + 1))
    options = []
    for s in range(min(B + 1, y) + 1):
        value = sum(i < s for i, _, _, _ in cols) + sum(sizes[: B + 1 - s])
        options.append((value, y - s))
    best, arg = min(options)
    plane = min(best, len(cols))
    # Count the forward box and the two truncated projected cuts directly.
    Q = min(W + 1 - M, c + 1)
    D = W + 1 - M + c
    u = W - y + 1
    X = min(M - 4 * u, y // 2, 3 * D // 2)
    Y = min(M - c - 3 * u, y // 2, D)
    projected = 0
    for r in range(Q):
        for a in range(min(D - 2 * r, (y + 2) // 3)):
            for j in range((y + 1) // 2):
                width = max(0, y - 2 * j - 3 * a - 4 * r)
                z = j + 2 * a + 3 * r
                saved = sum(4 * e + z < X or 3 * e + z - r < Y for e in range(y))
                assert saved <= width
                projected += width - saved
    return len(cols), len(points), arg, plane, projected, min(plane, projected)


class TestAllBands(unittest.TestCase):
    def test_bands(self):
        blocks = layers = 0
        with mp.compile_counter() as exe:
            for m, W, c in (
                (1, 5, 0),
                (3, 8, 0),
                (4, 8, 1),
                (7, 5, 1),
                (9, 10, 2),
                (11, 12, 1),
                (13, 15, 3),
                (7, 14, 2),
                (8, 16, 4),
            ):
                v = m + W - 1
                board = mp.tq.Board(m, W, v, c)
                estimates = list(mp.base_layers(board))
                remaining = {
                    (M, y)
                    for M in range(1, W + 1)
                    for y in range(1, W + 1)
                    if 0 <= m + y - M <= v
                }
                output = subprocess.check_output(
                    [str(exe), "--detail"], input=f"{m} {W} {v} {c}\n", text=True
                )
                by_M = Counter()
                for line in output.splitlines():
                    kind, *record = line.split()
                    if kind != "block":
                        count, total = map(int, record)
                        self.assertEqual(total, by_M[int(kind)])
                        self.assertEqual(
                            count,
                            sum(0 <= m + y - int(kind) <= v for y in range(1, W + 1)),
                        )
                        continue
                    M, y, *stats = map(int, record)
                    remaining.remove((M, y))
                    t = m + y - M
                    self.assertEqual(
                        tuple(stats), direct_bound(t, W, M, c, y), (m, t, W, c, y)
                    )
                    by_M[M] += stats[-1]
                    estimates[t] += stats[-1]
                    blocks += 1
                self.assertFalse(remaining)
                for t, estimate in enumerate(estimates):
                    actual = mp.tq.direct(m, t, W, c)[1]
                    self.assertLessEqual(actual, estimate, (m, t, W, c))
                    layers += 1
                self.assertEqual(mp.compute(exe, (m, W, v, c)).r, sum(estimates))
        print("bands", blocks, "direct Taylor matrices", layers, flush=True)


if __name__ == "__main__":
    unittest.main()
