"""Exact rank bound for variable plane intervals. See filtered-incidence.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: adaptive_planes.py")


import os
import subprocess
from contextlib import contextmanager
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from .local_band_four import Slab, Rectangle, tq
else:
    from local_band_four import Slab, Rectangle, tq


@contextmanager
def compile_counter():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "planes"
        source = Path(__file__).with_suffix(".cpp")
        subprocess.run(
            [os.environ.get("CXX", "c++"), "-O3", "-std=c++17", source, "-o", path],
            check=True,
        )
        yield path


def savings(path, m, W, c, rows):
    data = f"{m} {W} {c}\n" + "".join(f"{t} {a} {b}\n" for t, a, b in rows)
    out = subprocess.check_output([path], text=True, input=data)
    values = list(map(int, out.split()))
    assert len(values) == len(rows) and all(x >= 0 for x in values)
    return values


class PlaneBoard(Slab):
    """Use Slab's row/column split, then recompute the saving on the row side."""

    def save(self, t, a, b):
        self.rows.append((t, a, b))
        return Rectangle.save(self, t, a, b)

    def recompute(self, path):
        self.rows = []
        super().make()
        self.r -= sum(savings(path, self.m, self.W, self.c, self.rows))
        return self


def direct(m, W, c, t, y):
    """Independent control using actual monomials, planes and gap tuples."""
    M = m + y - t
    assert 1 <= M <= W
    z = W + 1 - M
    A = max((M + 3) // 4, (M - c + 2) // 3)
    B = min(t, W)
    Y = min(y, (4 * t - M) // 4 + 1)
    d = Y - max(0, B - A + 1)
    if d <= 0:
        return 0
    best = 0
    for scale in [1, 3, 4, 5, 6, 8, 12]:
        R = min(Y, scale * d)
        s = Y - R
        n = R - d
        cols = 0
        dim = 0
        for j, a, r in product(range(R), repeat=3):
            if 2 * j + 3 * a + 4 * r >= R:
                continue
            dim += 1
            if r >= min(z, c + 1) or a + 2 * r >= z + c:
                continue
            for i in range(s, Y - 2 * j - 3 * a - 4 * r):
                assert i + j + a + r <= t and 4*i + 3*j + 2*a + r <= 4*t - M
                cols += 1
        if not n:
            best = max(best, cols)
            continue
        g, p, u = 4 * A - M, 3 * A + c - M, W - B
        for guess in ((n + u - g + 4) // 5, (7 * (n + u) - 10 * p + 30) // 37):
            l = max(0, min(guess, n))
            h = n - l
            assert B - h - (A + l) + 1 == s

            def plane(limit, weights):
                count = 0
                for x in range(limit + 1):
                    for b in range(limit + 1):
                        count += max(0, limit - weights[0]*x - weights[1]*b + 1)
                return min(dim, count)

            low = sum(plane(g + 4*e, (3, 2)) for e in range(l))
            cap = sum(plane(p + 3*e, (2, 1)) for e in range(l))
            up = sum(plane(u + e, (3, 2)) for e in range(h))
            best = max(best, cols - min(low, cap) - up)
    return best


def controls(path):
    tests = positive = layers = 0
    for m, W, c in [(4, 8, 0), (9, 10, 1), (13, 15, 3), (18, 19, 4), (24, 20, 2)]:
        rows = [(t, y, y + 1) for t in range(m + W)
                for y in range(1, W + 1) if 1 <= m + y - t <= W]
        for row, actual in zip(rows, savings(path, m, W, c, rows)):
            t, y, _ = row
            assert direct(m, W, c, t, y) == actual, (m, W, c, t, y)
            tests += 1
            positive += actual > 0
    for m, W, c in [(4, 8, 0), (7, 7, 1), (8, 10, 2), (11, 10, 2)]:
        prev = 0
        for v in range(9):
            b = PlaneBoard(m, W, v, c).recompute(path)
            count, rank = tq.direct(m, v, W, c)
            assert b.r - prev >= rank, (m, W, v, c)
            prev = b.r
            layers += 1
    assert positive > 0
    print("plane blocks", tests, "positive savings", positive, "direct layers", layers, flush=True)


if __name__ == "__main__":
    with compile_counter() as binary:
        controls(binary)
