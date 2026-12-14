"""Two proper cuts at weight thirteen. See top-cubic-hit.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: top_cubic_hit.py")


from fractions import Fraction
from math import ceil

if __package__:
    from . import graded_hit_orders as gr
else:
    import graded_hit_orders as gr

N, K, D = gr.N, gr.K, gr.D
LO, HI = 474220000, 474400000
Q = Fraction(1961, 10000)
SAVING = 20000000
BOARD = (10000, 9748, 17667, 1390, 48220)


def contact():
    """Use the larger total degree and independent interval endpoints."""
    radius = 9 * D - 5 * HI - 9 - SAVING - 2 * (HI - N // 2)
    slack = radius**2 - 4 * N * (Q * N - LO + N // 4)
    assert radius > 0 and slack > 0
    return slack


def verify():
    assert 10000 < K < LO <= HI <= N <= 6 * LO and N <= 10 * (LO - K)
    m, W, v, c, C = BOARD
    z, p, u, rank = gr.sq.data(BOARD)
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    jumps = gr.tc.count(box, [gr.weight - W])
    box[1] = (0, 0)
    jumps += gr.tc.count(box, [gr.weight - W])
    scale = 13417
    variance = Q * N - Fraction(HI**2, N)
    assert variance > 0 and 0 < scale * HI < m * N and scale * jumps < 2 * z
    weighted = (m - 1) * LO + int(scale * variance)
    penalty = jumps * (Fraction(N, 8) + scale**2 * variance / 2)
    print("contact slack", contact(), "jumps", jumps, "weighted cutoff", weighted)
    # Both degrees use the larger loss at d=9, with graded reduction 20.
    box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, min(v // 9, W // 13, c // 3))]
    j = gr.step
    for cutoff, cost, saving, num, den in (
        (weighted, penalty, 0, 3, 4),
        (m * LO, 0, SAVING, 2, 3),
    ):
        eta = HI - D + 4 - saving
        assert 0 < cutoff + W < gr.tq.BUDGET and 0 < num * D <= den * eta < den * D
        cuts = [
            gr.total + 9 * j - v,
            gr.weight + 13 * j - W,
            gr.r + 3 * j - c,
            gr.total + 4 * gr.length + 20 * j - C,
            den * gr.total + (9 * den + num) * j - den * (cutoff + W + eta - 1) // D,
        ]
        loss = eta * gr.tc.count(box, cuts, k=100003)
        margin = cutoff * z - D * p + u - N * rank - cost - loss
        assert margin > 0
        print("saving", saving, "margin floor", margin // 1)

    for d in (9, 10):
        regular = 2 * gr.charge(d, 13, v, W)
        split = max(
            gr.tq.graph(i, w, 1) + gr.tq.partition(d - i, 13 - w, 2)
            for w in (4, 5)
            for i in range((w + 3) // 4, d - (13 - w + 3) // 4 + 1)
        )
        assert regular < 8 * 10**33 and split < 16 * 10**36
        print("degree", d, "regular", ceil(regular), "split", ceil(split))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    verify()
