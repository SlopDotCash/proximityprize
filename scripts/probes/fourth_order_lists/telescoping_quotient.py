"""Order-four local quotient telescoping, Python 3, exact integer counts.

See docs/research/proximity-gap/telescoping-quotient.md. Recomputes both
order-four rank bounds. The small test uses direct elimination modulo 65537.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: telescoping_quotient.py")


from fractions import Fraction
from itertools import product
from math import ceil, comb, prod

if __package__:
    from . import cross_order as base
else:
    import cross_order as base

N = base.N
# Agreement, primary multiplicity, W, v, cap, rank, jet count, first moment,
# maximum loss, residual (degree cap, weight step) for weights 4, 5, ...
PROFILES = (
    (
        724885733,
        41,
        5600,
        10809,
        900,
        30018687466966826313,
        14276410660637254,
        93393041345509766102,
        2222185264912396076,
        ((18, 484), (15, 184), (10, 68), (4, 4)),
    ),
    (
        476825494,
        47,
        7520,
        14262,
        1128,
        81581427492131557187,
        60278984198127579,
        522024179520439771687,
        10620768191350994552,
        ((22, 604), (20, 260), (17, 136), (12, 60), (6, 8)),
    ),
    (
        314262204,
        65,
        9040,
        18836,
        1020,
        142774924200608960378,
        158584604202747981,
        1789314396347286706728,
        29082025035521924135,
        ((29, 816), (26, 352), (24, 204), (20, 120), (15, 60), (9, 16), (1, 0)),
    ),
    (
        208457708,
        66,
        10600,
        25006,
        1248,
        251701845385126477478,
        415404435047012375,
        6104172269771094201604,
        90889955846127212289,
        ((32, 904), (29, 396), (26, 224), (22, 132), (16, 68), (8, 12)),
    ),
)
# Gaussian binomial numerator indexed by subsets of {1,2,3,4}.
shifts = [
    (sum(i * x for i, x in enumerate(bits, 1)), (-1) ** sum(bits), sum(bits))
    for bits in product((0, 1), repeat=4)
]


def table(cap, weights, steps):
    f = [0] + [1] * cap
    for i in weights:
        for j in range(i + 1, len(f)):
            f[j] += f[j - i]
    out = {0: f}
    for i in steps:
        g = f[:]
        for j in range(i, len(g)):
            g[j] += g[j - i]
        out[i] = g
    return out


def seq(tab, a, b, i, j):  # index i*x+j, a..b-1
    if a >= b:
        return 0
    f = tab[i]
    return f[max(0, i * (b - 1) + j)] - f[max(0, i * (a - 1) + j)]


class Board:
    def __init__(self, m, W, v, c):
        self.m, self.W, self.v, self.c = m, W, v, c
        self.Q = table(W + 2, [1, 2, 3, 4], range(1, 6))
        self.F = self.Q[0]
        self.P = [0]
        for coeff in self.F:
            self.P.append(self.P[-1] + coeff)
        self.G = table(3 * W + 2, [4, 5, 10, 15], [5, 20, 35])
        self.H = table(W + 2, [1, 1, 2, 3], [1, 4])

    def gain(self, t, y):
        """Pointwise lower bound on omitted monomials."""
        m, W, c = self.m, self.W, self.c
        M = m + y - t
        z1 = W - M + 1
        q = min(z1, c + 1)
        U = min(m + 5 * (y - t) - 4, 5 * y // 2)

        def unc(v, h):
            return (
                sum(s * self.F[max(0, h - j - k * v)] for j, s, k in shifts)
                if v >= 0
                else 0
            )

        r1 = (
            (unc(t - z1, y - 4 * z1) - unc(t - c - 1, y - 4 * (c + 1)))
            if c >= z1
            else 0
        )

        def val(f, h):
            return f[0][max(0, h)]

        return (
            r1
            + val(self.G, U)
            - val(self.G, U - 15 * q)
            - val(self.H, y - 1 - t)
            + val(self.H, y - 1 - t - 3 * q)
        )

    def save(self, t, a, b):
        """Sum gain(t,y) over a <= y < b by splitting at the two breaks."""
        if a >= b:
            return 0
        T = self.W + 1 - self.m + t
        c = self.c
        first = max(a, T - min(t, c))
        r = 0
        for j, s, k in shifts:
            r += s * seq(self.Q, first, b, 5 - k, -4 * T - j - k * (t - T))
            if t > c:
                r -= s * seq(self.Q, first, b, 1, -4 * (c + 1) - j - k * (t - c - 1))
        edge = T - c
        middle = (10 * t + 8 - 2 * self.m) // 5 + 1
        for l, h, d, e in ((a, min(b, edge), 0, c + 1), (max(a, edge), b, -1, T)):
            if l >= h:
                continue
            r -= seq(self.H, l, h, 1, -1 - t) - seq(
                self.H, l, h, 1 - 3 * d, -1 - t - 3 * e
            )
            j = self.m - 5 * t - 4
            r += seq(self.G, l, min(h, middle), 5, j) - seq(
                self.G, l, min(h, middle), 5 - 15 * d, j - 15 * e
            )
            for parity in [0, 1]:
                lo = (max(l, middle) - parity + 1) // 2
                hi = (h - parity + 1) // 2
                j = 2 * parity
                r += seq(self.G, lo, hi, 5, j) - seq(
                    self.G, lo, hi, 5 - 30 * d, j - 15 * (e + d * parity)
                )
        return r

    def make(self):
        """Compute the jet count, degree moment and upper bound on rank."""
        m, W, v, c = self.m, self.W, self.v, self.c
        F, P = self.F, self.P
        self.z = self.moment = self.r = 0
        for t in range(v + 1):
            parts = [(j + k * t, s) for j, s, k in shifts if j + k * t <= W]
            if t > c:
                parts.extend(
                    [
                        (j + k * (t - c - 1) + 4 * (c + 1), -s)
                        for j, s, k in shifts
                        if j + k * (t - c - 1) + 4 * (c + 1) <= W
                    ]
                )

            def C(h, p=F):
                return sum(s * p[h - j] for j, s in parts if j < h)

            a = C(W + 1)
            self.z += a
            self.moment += t * a
            if t >= m + W:
                continue
            lo, hi = max(t - m + 1, 0) - 1, min(W + 1, W + 1 - m + t)
            while lo + 1 < hi:
                y = (lo + hi) // 2
                if C(m + y - t) + C(y) - self.gain(t, y) > a:
                    hi = y
                else:
                    lo = y
            self.r += (
                C(m + hi - t, P)
                - self.save(t, max(t - m + 1, 1), hi)
                + (W + 1 - hi) * a
                - C(W + 1, P)
                + C(hi, P)
            )
        assert self.z == self.count(v, W, c)
        return self

    def count(self, t, W, c):
        """Jet count for degrees through t with the reduced caps."""
        F, Q = self.F, self.Q

        def uncapped(v, h):
            if v < 0 or h <= 0:
                return 0
            return (v + 1) * F[h] + sum(
                s * (Q[k][max(0, h - j)] - Q[k][max(0, h - j - k * (v + 1))])
                for j, s, k in shifts[1:]
            )

        return uncapped(t, W + 1) - uncapped(t - c - 1, W + 1 - 4 * (c + 1))

    def loss(self, A, D, d, w, q=1):
        """Total number of jets charged for the cutoff differences."""
        return sum(
            self.count(
                min(self.v - i * d, (self.m * A - (i - 1) * (A - D) - 1) // D - i * d),
                self.W - i * w,
                self.c - i * q,
            )
            for i in range(1, min(self.W // w, self.v // d, self.c // q) + 1)
        )


def verify(profile, primary):
    A, l, W, v, c, r, Z, moment, loss, limits = profile
    den, m4, W4, v4, _, b, _, L4, r4, s4 = primary
    k = N // den
    D = k - 1
    assert 6 <= k < A < N and N % den == 0
    assert l >= 4 and l <= m4 and l**3 <= 108 * (l - 3) ** 2
    assert D * v4 < L4 and L4 + (l - 1) * (A - D) <= m4 * A
    assert b >= 10 and 2 * v4 // l >= 2 and 10 * (v4 // l) + b * (W4 // l) >= 10 + 4 * b
    assert max(l * (10 * v4 + b * W4), 2 * W + v + 1, N) < base.BLS
    rows = list(base.fourth.layers(m4, W4, v4))
    assert sum(t[1] for t in rows) == r4
    assert sum(z * (L4 - D * t) for t, (z, _) in enumerate(rows)) == s4 > N * r4 + L4
    board = Board(8000, W, v, c).make()
    assert (board.r, board.z, board.moment) == (r, Z, moment)
    cuts = (
        [(2, 8, 2)]
        + [(d + 1, w, 1) for w, (d, _) in enumerate(limits, 4)]
        + [(1, 4 + len(limits), 1)]
    )
    assert max(board.loss(A, D, *cut) for cut in cuts) == loss
    surplus = 8000 * A * Z - D * moment - N * r - (A - D) * loss
    assert surplus > 0
    # Failure of the test on the very same support one error later.
    assert 8000 * (A - 1) * Z - D * moment - N * r <= (A - 1 - D) * max(
        board.loss(A - 1, D, *cut) for cut in cuts
    )
    costs = []
    for w, (d, step) in enumerate(limits, 4):
        assert d >= 1 and step >= 0 and 10 + 4 * step < base.BLS
        e = max(10, 10 * (d - 1) + (w - 3) * step)
        cost = Fraction(e**4, prod(10 + i * step for i in range(4)))
        # The direct chart applies if the leading coefficient omits Y3.
        # Otherwise the pole forces an additional proper cut of degree k*e.
        if w >= 7:
            assert 10 + 4 * step <= 4 * e and k * (d + 1) < base.BLS
            cost *= max(1, Fraction(A * (10 * d + w * step), N * (10 + 4 * step)))
        costs.append(cost)
    extra = max(costs) * Fraction(k * N, A) ** 4
    total = base.charge(den, A, W4, v4, l, b, W, v) + extra
    assert total < base.BLS
    print(
        "1/" + str(den),
        "safe",
        N - A,
        "surplus",
        surplus,
        "linear multiplier",
        ceil(max(costs)),
        "charge",
        ceil(total),
        "budget",
        base.BLS,
        flush=True,
    )


def direct(m, t, W, c):
    # Independent matrix: substitute Y0=T Y1-T²Y2+T³Y3-T⁴Y4+T⁵U4.
    p = 65537
    pivots = {}
    count = 0
    for i, j, h, r in product(range(t + 1), repeat=4):
        a = t - i - j - h - r
        if a < 0 or r > c or i + 2 * j + 3 * h + 4 * r > W:
            continue
        count += 1
        expansion = {}
        for b in range(a + 1):
            for d in range(a + 1 - b):
                for e in range(a + 1 - b - d):
                    for f in range(a + 1 - b - d - e):
                        g = a - b - d - e - f
                        exp = b + 2 * d + 3 * e + 4 * f + 5 * g
                        row = (i + b, j + d, h + e, r + f, g)
                        expansion[exp, row] = (
                            (-1) ** (d + f)
                            * comb(a, b)
                            * comb(a - b, d)
                            * comb(a - b - d, e)
                            * comb(f + g, f)
                        )
        for power in range(m):
            col = {
                (s + power, row): v % p
                for (s, row), v in expansion.items()
                if s + power < m
            }
            while col:
                top = min(col)
                coeff = col[top]
                if not coeff:
                    del col[top]
                elif top in pivots:
                    for key, v in pivots[top].items():
                        col[key] = (col.get(key, 0) - coeff * v) % p
                else:
                    inv = pow(coeff, -1, p)
                    pivots[top] = {k: v * inv % p for k, v in col.items()}
                    break
    return count, len(pivots)


def small():
    tests = 0
    for m, W, c in [
        (1, 0, 0),
        (3, 8, 0),
        (7, 5, 1),
        (9, 10, 2),
        (11, 12, 1),
        (13, 15, 3),
    ]:
        board = Board(m, W, 7, c)
        rank = 0
        for v in range(8):
            num, actual = direct(m, v, W, c)
            board.v = v
            board.make()
            assert board.count(v, W, c) - board.count(v - 1, W, c) == num
            assert board.r - rank >= actual
            rank = board.r
            tests += 1
        for t in range(m + W):
            lo, hi = max(1, t - m + 1), min(W + 1, W + 1 - m + t)
            running = 0
            for y in range(lo, hi):
                running += board.gain(t, y)
                assert running == board.save(t, lo, y + 1)
    print(tests, "degree layers checked by elimination", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    small()
    assert len(PROFILES) == len(base.fourth.PROFILES) == 4
    for row, old in zip(PROFILES, base.fourth.PROFILES):
        verify(row, old)
