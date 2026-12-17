"""Two further fourth-order band reductions. See separate-degrees.md.

Use python3 local_band_four.py to replay direct elimination controls.
Production profile checks run in separate_degrees.py.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: local_band_four.py")


import random

if __package__:
    from . import telescoping_quotient as tq
else:
    import telescoping_quotient as tq


class Rectangle(tq.Board):
    """Remove a+2r >= z+c using joint interpolation in the sum and last coordinate."""

    def __init__(self, m, W, v, c):
        super().__init__(m, W, v, c)
        self.J = tq.table(W + 2, [1, 2, 2, 3], [2, 4])

    def extra(self, t, y):
        M = self.m + y - t
        z = self.W + 1 - M
        q = min(z, self.c + 1)
        d = z + self.c
        if y - 2 - 2 * d + q > t or 4 * y - 9 - 10 * d + 5 * q > 4 * t - M:
            return 0
        K = y - 3 * d + 2 * q - 2
        f = self.J[0]
        return f[max(0, K)] - f[max(0, K - 2 * q)]

    def extras(self, t, a, b):
        T = self.W + 1 - self.m + t
        c = self.c
        edge = T - c
        lo = a
        hi = min(
            b,
            edge,
            (t + 2 * T + c + 1) // 3 + 1,
            (5 * t + 10 * T + 5 * c + 4 - self.m) // 15 + 1,
        )
        val = tq.seq(self.J, lo, hi, 4, -3 * T - c) - tq.seq(
            self.J, lo, hi, 4, -3 * T - 3 * c - 2
        )
        lo = max(a, edge)
        hi = min(
            b,
            (t + T + 2 * c + 2) // 2 + 1,
            (5 * t + 5 * T + 10 * c + 9 - self.m) // 10 + 1,
        )
        return (
            val
            + tq.seq(self.J, lo, hi, 2, -T - 3 * c - 2)
            - tq.seq(self.J, lo, hi, 4, -3 * T - 3 * c - 2)
        )

    def gain(self, t, y):
        return super().gain(t, y) + self.extra(t, y)

    def save(self, t, a, b):
        return super().save(t, a, b) + self.extras(t, a, b)


def validate():
    cases = 0
    omitted = 0
    for m, W, c in [
        (3, 8, 0),
        (7, 5, 1),
        (9, 10, 2),
        (11, 12, 1),
        (13, 15, 3),
        (7, 14, 2),
        (8, 16, 4),
    ]:
        b = Slab(m, W, 7, c)
        rank = 0
        for v in range(8):
            n, actual = tq.direct(m, v, W, c)
            b.v = v
            b.make()
            assert b.r - rank >= actual, (m, W, c, v, b.r - rank, actual)
            rank = b.r
            cases += 1
        for t in range(m + W):
            lo = max(1, t - m + 1)
            hi = min(W + 1, W + 1 - m + t)
            for y in range(lo, hi):
                assert b.extras(t, lo, y + 1) == sum(
                    b.extra(t, u) for u in range(lo, y + 1)
                )
                E = b.extra(t, y)
                if E:
                    M = m + y - t
                    z = W + 1 - M
                    d = z + c
                    q = min(z, c + 1)
                    points = [
                        (i, j, a, r)
                        for i in range(y)
                        for j in range(y // 2 + 1)
                        for a in range(y // 3 + 1)
                        for r in range(q)
                        if i + 2 * j + 3 * a + 4 * r < y and a + 2 * r >= d
                    ]
                    assert len(points) == E
                    for i, j, a, r in points:
                        assert (
                            i + j + a + r <= t
                            and 4 * i + 3 * j + 2 * a + r <= 4 * t - M
                        )
                        assert r < z and r <= c
                    omitted += E
    print(
        "CHECK",
        cases,
        "direct layers; explicit disjoint omissions",
        omitted,
        flush=True,
    )


class Slab(Rectangle):
    """Use the two ends of the first coordinate after the monomial omissions."""

    def __init__(self, m, W, v, c):
        super().__init__(m, W, v, c)
        G = tq.table(W + 2, [1, 2, 3], [])[0]
        lower = [0]
        upper = [0]
        for e in range(W // 5 * 4 + 5):
            lower.append(lower[-1] + (G[4 * e + 1] if 4 * e + 1 < len(G) else 0))
            upper.append(upper[-1] + (G[e + 1] if e + 1 < len(G) else 0))
        self.savings = [0] * (W // 5 + 1)
        for d in range(1, len(self.savings)):
            l = (4 * d + 2) // 5
            h = 4 * d - l
            self.savings[d] = max(0, self.F[5 * d] - lower[l] - upper[h])
        self.sump = self.savings[:]
        for d in range(5, len(self.sump)):
            self.sump[d] += self.sump[d - 5]

    def eligible(self, t, y):
        M = self.m + y - t
        z = self.W + 1 - M
        d = y + M // 4 - self.W - 1
        return (
            5 * y <= 5 * t - self.m + 4
            and 5 * d <= y
            and 5 * d <= 4 * min(z, self.c + 1)
            and 5 * d - 1 < 2 * (z + self.c)
        )

    def slab(self, t, y):
        if t < self.W or not self.eligible(t, y):
            return 0
        d = y + (self.m + y - t) // 4 - self.W - 1
        return self.savings[max(0, d)]

    def slabs(self, t, a, b):
        if t < self.W or a >= b:
            return 0
        lo = a - 1
        hi = b
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if self.eligible(t, mid):
                lo = mid
            else:
                hi = mid
        b = hi
        ans = 0
        for residue in range(4):
            first = a + (residue - a) % 4
            last = b - 1 - (b - 1 - residue) % 4
            if first > last:
                continue
            d0 = first + (self.m + first - t) // 4 - self.W - 1
            d1 = last + (self.m + last - t) // 4 - self.W - 1
            ans += self.sump[max(0, d1)] - self.sump[max(0, d0 - 5)]
        return ans

    def gain(self, t, y):
        return super().gain(t, y) + self.slab(t, y)

    def save(self, t, a, b):
        return super().save(t, a, b) + self.slabs(t, a, b)


def tests():
    count = 0
    positive = 0
    for m, W, c in [
        (13, 15, 3),
        (20, 20, 4),
        (15, 30, 7),
        (10, 20, 4),
        (40, 28, 6),
        (20, 50, 10),
        (50, 50, 12),
    ]:
        b = Slab(m, W, m + W, c)
        for t in range(m + W):
            a = max(1, t - m + 1)
            end = min(W + 1, W + 1 - m + t)
            run = 0
            for y in range(a, end):
                run += b.slab(t, y)
                count += 1
                positive += b.slab(t, y) > 0
                assert b.slabs(t, a, y + 1) == run, (
                    m,
                    W,
                    c,
                    t,
                    y,
                    run,
                    b.slabs(t, a, y + 1),
                )
    print("SLAB prefix checks", count, "positive blocks", positive, flush=True)


P = 65537


def rank(rows):
    piv = {}
    for row in rows:
        row = [x % P for x in row]
        for j in range(len(row)):
            x = row[j]
            if x:
                if j in piv:
                    old = piv[j]
                    row = [(a - x * b) % P for a, b in zip(row, old)]
                else:
                    inv = pow(x, -1, P)
                    piv[j] = [(a * inv) % P for a in row]
                    break
    return len(piv)


def pts(t, W, M, c):
    return [
        (x, q, u, r)
        for x in range(min(t, W) + 1)
        for q in range(x + 1)
        for u in range(q + 1)
        for r in range(min(u, c) + 1)
        if M <= x + q + u + r <= W
    ]


def exps(t, y, c):
    return [
        (i, j, a, r)
        for i in range(y)
        for j in range(y // 2 + 1)
        for a in range(y // 3 + 1)
        for r in range(min(c, y // 4) + 1)
        if i + 2 * j + 3 * a + 4 * r < y and i + j + a + r <= t
    ]


def matrices():
    tests = []
    for m, W, c in [
        (6, 8, 2),
        (8, 10, 2),
        (12, 12, 3),
        (15, 14, 3),
        (10, 16, 4),
        (16, 16, 4),
    ]:
        b = Slab(m, W, m + W, c)
        for t in range(W, m + W):
            for y in range(max(1, t - m + 1), min(W + 1, W + 1 - m + t)):
                if b.slab(t, y) > 0:
                    tests.append((m, W, c, t, y))
    random.Random(7).shuffle(tests)
    tests = tests[:24]
    for m, W, c, t, y in tests:
        b = Slab(m, W, m + W, c)
        M = m + y - t
        z = W + 1 - M
        poly = exps(t, y, c)
        points = pts(t, W, M, c)
        mat = [
            [
                pow(x, i, P) * pow(q, j, P) * pow(u, a, P) * pow(r, h, P) % P
                for i, j, a, h in poly
            ]
            for x, q, u, r in points
        ]
        actual = rank(mat)
        bound = len(poly) - b.gain(t, y)
        assert actual <= bound, (m, W, c, t, y, actual, bound)
        d = y + M // 4 - W - 1
        l = (4 * d + 2) // 5
        h = 4 * d - l
        s = W + 1 - M // 4 - 4 * d
        tail = [e for e in poly if e[0] >= s]
        assert len(tail) == b.F[5 * d]
        for i, j, a, r in tail:
            assert (
                r < z and 4 * i + 3 * j + 2 * a + r <= 4 * t - M and a + 2 * r < z + c
            )
        low = [pt for pt in points if pt[0] < M // 4 + l]
        high = [pt for pt in points if pt[0] >= W + 1 - h]
        assert len(set(low) & set(high)) == 0
        assert b.slab(t, y) <= len(tail) - len(low) - len(high)

    assert len(tests) == 18
    print(
        "PASS 18 independent evaluation matrices and tail disjointness checks",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    validate()
    tests()
    matrices()
