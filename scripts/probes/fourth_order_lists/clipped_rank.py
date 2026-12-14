"""Exact Taylor counts with additional cuts alpha*t + beta*x <= cap.

Here t is total jet degree and x counts factors of positive derivative order.
Run python3 -B clipped_rank.py for direct small-support comparisons.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: clipped_rank.py")


if __package__:
    from . import brion_bands
    from . import telescoping_quotient as tq
else:
    import brion_bands
    import telescoping_quotient as tq


def _unbounded(x, h, table):
    """Apply the length cutoff to a partition or cumulative partition table."""
    if x < 0 or h <= 0:
        return 0
    if x >= h - 1:
        return table[h]
    return sum(
        sign * table[h - offset - k * x]
        for offset, sign, k in tq.shifts
        if offset + k * x < h
    )


def _validate(tilts, v):
    for alpha, beta, cap in tilts:
        if not all(isinstance(a, int) for a in (alpha, beta, cap)):
            raise TypeError("Tilt coefficients must be integers")
        if alpha < 0 or beta < 1 or cap < alpha * v:
            raise ValueError("Require alpha >= 0, beta >= 1 and cap >= alpha*v")


def counts(board, tilts=()):
    """Return jet count Z, total-degree moment M, weight moment U and rank R.

    Each integer cut must retain x=0 through degree board.v. The same cuts
    apply to the base layers and to both polytopes of the Brion difference.
    """
    m, W, v, c = board.m, board.W, board.v, board.c
    tilts = tuple(tilts)
    _validate(tilts, v)
    if W < 1 or min(m, v, c) < 0:
        raise ValueError("Require W >= 1 and m,v,c >= 0")

    def capped(x, h, table):
        # Remove partitions with at least c+1 copies of the fourth derivative.
        return _unbounded(x, h, table) - _unbounded(x - c - 1, h - 4 * (c + 1), table)

    Z = M = U = base = 0
    for t in range(v + 1):
        x = t
        for alpha, beta, cap in tilts:
            x = min(x, (cap - alpha * t) // beta)
        z = capped(x, W + 1, board.F)
        p = capped(x, W + 1, board.P)
        Z += z
        M += t * z
        U += W * z - p
        if t < m + W:
            base += (
                capped(x, min(m + W - t, W) + 1, board.P)
                + max(0, m - t) * z
                - p
                + capped(x, t - m + 1, board.P)
            )
    rank = base + brion_bands.H(m, W, v, c, tilts=tilts)
    assert 0 <= U <= W * Z and 0 <= rank <= m * Z
    return Z, M, U, rank


class Capped(tq.Board):
    """Single-tilt quotient chains. The ordinary Board.count stays unclipped."""

    def __init__(self, m, W, v, c, tilt):
        _validate((tilt,), v)
        super().__init__(m, W, v, c)
        self.tilt = tuple(tilt)
        alpha = self.tilt[0]
        # Extra progression tables are local to this board.
        for k in range(1, 5):
            step = k * alpha
            if step not in self.Q:
                values = self.F.copy()
                for j in range(step, len(values)):
                    values[j] += values[j - step]
                self.Q[step] = values

    def _progression(self, x, length, h):
        """Sum the partition count over x, x+alpha, ..., below weight h."""
        if h <= 0:
            return 0
        alpha = self.tilt[0]
        if alpha == 0:
            return length * _unbounded(x, h, self.F)
        if x < 0:
            skip = (-x + alpha - 1) // alpha
            length -= skip
            x += skip * alpha
        if length <= 0:
            return 0
        result = length * self.F[h]
        for offset, sign, k in tq.shifts[1:]:
            j = h - offset - k * x
            if j > 0:
                step = k * alpha
                table = self.Q[step]
                result += sign * (table[j] - table[max(0, j - step * length)])
        return result

    def clipped_count(self, t, W, c, removed):
        """Count degrees through t after removing total degree i*d."""
        if t < 0:
            return 0
        alpha, beta, cap = self.tilt
        cap -= alpha * removed
        assert cap >= alpha * t
        start = min(t, cap // (alpha + beta))
        result = self.count(start, W, c)
        # Above start the clipping cut binds. Each residue mod beta gives
        # a progression of x bounds with increment alpha in descending t.
        for last in range(t, max(start, t - beta), -1):
            x = (cap - alpha * last) // beta
            length = (last - start - 1) // beta + 1
            result += self._progression(x, length, W + 1)
            result -= self._progression(x - c - 1, length, W + 1 - 4 * (c + 1))
        return result

    def loss(self, A, D, d, w, q, gap, excess):
        """Sum X-cutoff differences, including every partially charged layer."""
        if min(D, d, w, q) <= 0 or min(gap, excess) < 0:
            raise ValueError("Need positive degrees and nonnegative gap and excess")
        total = 0
        for i in range(1, min(self.v // d, self.W // w, self.c // q) + 1):
            v, W, c = self.v - i * d, self.W - i * w, self.c - i * q
            limit = self.m * A + self.W - i * (D * d + excess + gap)
            if limit + gap <= 0:
                break
            hi = min(v, (limit + gap - 1) // D)
            lo = min(v, max(-1, limit // D))
            full = self.clipped_count(lo, W, c, i * d)
            total += gap * full
            for t in range(lo + 1, hi + 1):
                more = self.clipped_count(t, W, c, i * d)
                total += (limit + gap - D * t) * (more - full)
                full = more
        return total


def _direct_loss(board, A, D, d, w, q, gap, excess):
    """Check each clipped prefix and sum individual monomial charges."""
    from itertools import product

    alpha, beta, cap = board.tilt
    total = 0
    for i in range(1, min(board.v // d, board.W // w, board.c // q) + 1):
        W, c = board.W - i * w, board.c - i * q
        prefix = 0
        for t in range(board.v - i * d + 1):
            for a in product(range(t + 1), repeat=4):
                if sum(a) > t or a[3] > c or alpha * (t + i * d) + beta * sum(a) > cap:
                    continue
                if sum(j * y for j, y in enumerate(a, 1)) > W:
                    continue
                prefix += 1
                u = board.m * A + board.W - i * (D * d + gap + excess) - D * t
                total += max(0, u + gap) - max(0, u)
            assert board.clipped_count(t, W, c, i * d) == prefix
    return total


def verify_losses():
    from random import Random

    rng = Random(616)
    for j in range(120):
        m, W, v, c = (rng.randint(1, h) for h in (10, 16, 9, 4))
        alpha, beta = rng.randint(0, 4), rng.randint(1, 5)
        tilt = (alpha, beta, alpha * v + rng.randint(0, beta * v))
        board = Capped(m, W, v, c, tilt)
        args = (
            8,
            5,
            rng.randint(1, 3),
            rng.randint(1, 4),
            rng.randint(1, 2),
            (0, 2, 5, 7, 16)[j % 5],
            rng.randint(0, 3),
        )
        expected = _direct_loss(board, *args)
        actual = board.loss(*args)
        assert actual == expected, (m, W, v, c, tilt, args, actual, expected)
    print("Passed 120 direct quotient comparisons")


def _direct(board, tilts):
    """Enumerate jets and use the independent Taylor matrix over F_65537."""
    from itertools import product

    m, W, v, c = board.m, board.W, board.v, board.c
    Z = M = U = rank = 0
    for t in range(v + 1):
        x = max(
            j
            for j in range(t + 1)
            if all(alpha * t + beta * j <= cap for alpha, beta, cap in tilts)
        )
        for a in product(range(x + 1), repeat=4):
            h = sum(i * y for i, y in enumerate(a, 1))
            if sum(a) <= x and h <= W and a[3] <= c:
                Z += 1
                M += t
                U += h
        # Factor out Y0^(t-x). Its initial Taylor order is t-x.
        if m > t - x:
            rank += tq.direct(m - t + x, x, W, c)[1]
    return Z, M, U, rank


def verify():
    """Exercise empty, binding, redundant, repeated and intersecting cuts."""
    from random import Random

    if not __debug__:
        raise RuntimeError("Run checks with assertions enabled")
    rng = Random(824)
    cases = [
        ((0, 1, 0, 0), ()),
        ((5, 7, 4, 0), ((0, 1, 0),)),
        ((4, 8, 6, 2), ((1, 3, 24),)),
        ((4, 8, 6, 2), ((1, 2, 8), (1, 2, 8))),
        ((6, 9, 7, 2), ((0, 1, 3), (2, 1, 14))),
    ]
    for _ in range(50):
        dims = tuple(rng.randint(1, h) for h in (10, 12, 7, 3))
        v = dims[2]
        slopes = [
            (rng.randint(0, 4), rng.randint(1, 4)) for _ in range(rng.randint(0, 3))
        ]
        cuts = tuple((a, b, a * v + rng.randint(0, b * v)) for a, b in slopes)
        cases.append((dims, cuts))
    for dims, cuts in cases:
        board = tq.Board(*dims)
        expected = _direct(board, cuts)
        actual = counts(board, iter(cuts))
        assert actual == expected, (dims, cuts, actual, expected)
    print(f"Passed {len(cases)} direct Taylor comparisons")


if __name__ == "__main__":
    verify_losses()
    verify()
