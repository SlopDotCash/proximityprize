"""Exact arithmetic for a conditional multiplicity bound on the quarter quadratic."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: amplified_hankel.py")


from fractions import Fraction as F
from math import ceil, factorial, prod

if __package__:
    from . import graph_quarter as gq
else:
    import graph_quarter as gq

tq, sq = gq.tq, gq.sq
N, K, D = tq.N, tq.K, tq.D
A, U, SHIFT = 474340000, 405000, 32


def rising(x, n):
    return prod((x + i for i in range(n)), start=F(1))


def determinant(rows):
    answer = F(1)
    for i, row in enumerate(rows):
        assert row[i]
        answer *= row[i]
        for j in range(i + 1, len(rows)):
            ratio = rows[j][i] / row[i]
            rows[j] = [x - ratio * y for x, y in zip(rows[j], row, strict=True)]
    return answer


def symbols(saving=U, degree=23):
    """Small exact checks, plus bounds on all factors at production sizes."""
    largest = 8 * saving
    assert SHIFT + 2 * largest - 2 < K
    for odd in range(1, 2 * degree - 1, 2):
        for drop in (1, 2):
            beta = F(odd, 2) - drop
            x, y = SHIFT - beta, SHIFT + 1
            assert beta.denominator == 2 and beta < SHIFT
            # Odd numerators cannot vanish. Check the entire range by endpoints.
            for z in (x, y - x, -beta):
                assert z.denominator == 2
                assert (
                    2 * max(abs(z), abs(z + SHIFT + 2 * largest))
                    < 32 * saving + 200
                    < tq.BUDGET
                )
            for r in range(1, 8):
                seq = [rising(x, i) / rising(y, i) for i in range(2 * r - 1)]
                got = determinant([seq[i : i + r] for i in range(r)])
                assert got == prod(
                    factorial(i)
                    * rising(x, i)
                    * rising(y - x, i)
                    / rising(y, r + i - 1)
                    for i in range(r)
                )
    print(14 * (degree - 1), "shifted determinant checks passed")


def prior_and_low():
    """Use the stage caps of graph_quarter.retained, stopping before Final."""
    cap = gq.SPECIAL
    _, W, v, _, _ = cap
    assert cap == (24000000, 23457299, 42409669, 3915180, 115438928)
    assert 3 * D <= 4 * (A - D + 4 - U) and v <= K - 2600
    margin = sq.surplus(cap, A) - sq.late_loss(cap, (23, 11, 2), A, grade=23, saving=U)
    assert margin == 179978794498751780918087814766603829904982504
    print("low-contact margin", margin)
    pc = tq.pc
    B = F(K * N, A)
    K2 = 1 + 2 * B + 4 * B**2
    M = 4 * (K + 80) ** 3

    def three(s, t):
        assert s > t >= 4 and 24 * s >= 25 * (t + 1)
        return (pc.vol(3, s, t + 1) + pc.ci.second(4, s, t + 1, s, t, s, t)) * (
            M + K2
        ) + pc.vol(2, s, t + 1) * K2

    _, W0, v0, _, _ = tq.PRIMARY
    ell = tq.ELL
    assert (v0 // ell, W0 // ell, 2 * v0 // ell - 46, 2 * W0 // ell - 22) == (
        130,
        73,
        215,
        124,
    )
    base = pc.vol(4, v0, W0) * K2 + three(130, 73) + three(215, 124)
    costs = [
        M * pc.ci.second(4, s, t + 1, s, t, board[2], board[1])
        for (s, t), board in zip(
            ((107, 62), (41, 12), (24, 4)), (tq.EARLY, tq.MIDDLE, gq.LATE), strict=True
        )
    ]
    low = M * pc.ci.second(4, 23, 12, 23, 11, v, W)
    print("prior and low ceilings", *map(ceil, [base, *costs, low]))
    return base + sum(costs) + low


def verify():
    assert (N, K, D) == (2**30, 2**28, 2**28 - 1) and 0 < U < A - D
    symbols()
    prior = prior_and_low()
    degree = tq.old.ladder.ladder(23, 11, 2)
    assert degree == 39392
    for j in (2, 3, 4):
        h = j * U
        r = 2 * h
        level = r * (r - 1 + j + SHIFT)
        high = F(degree * level * (K + 4) ** 3, r - h)
        assert high == degree * (4 * h + 2 * j + 62) * (K + 4) ** 3
        total = ceil(prior + high)
        assert total <= tq.BUDGET
        print(
            "index, size, multiplicity, level, high, total",
            j,
            r,
            h,
            level,
            ceil(high),
            total,
        )
    assert total == 17459332059340435372412396308207122386
    print("conditional slack", tq.BUDGET - total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify()
