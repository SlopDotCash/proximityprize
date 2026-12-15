"""Exact cubic comparisons for stopped-cubic.md. Run with assertions enabled."""

import argparse
from fractions import Fraction
from functools import cache
from math import ceil
from types import SimpleNamespace

if __package__:
    from . import graded_hit_orders as gr
    from .triangular_profiles import dimensions
else:
    import graded_hit_orders as gr
    from triangular_profiles import dimensions

N, K, D = gr.N, gr.K, gr.D
A = 474242855
GAMMA = A - D + 4
E = 870000000
S = Fraction(A, N)
VARIANCE = Fraction(19521, 100000) - S**2
CLIPPED = (1000000, 974800, 1766700, 139000, 4822000)
M, W, C, J = 12000000, 11500000, 1550000, 325000
V = M * A // D
t, x, p, r, j = gr.total, gr.length, gr.weight, gr.r, gr.step


def width_loss(d, cutoff, board, last, num, den, *, q=3):
    """Count positive widths through step last using slope num/den."""
    v, w, c, grade = board
    box = [(0, v), (0, w), (0, w), (0, w), (0, c), (1, last)]
    cuts = [
        p + 13 * j - w,
        r + q * j - c,
        den * t + (den * d + num) * j - den * (cutoff + w + GAMMA - 1) // D,
    ]
    if grade is not None:
        cuts += [t + d * j - v, t + 4 * x + 20 * j - grade]
    return GAMMA * gr.tc.count(box, cuts, k=100003)


def full(*, q=3, first=11, clipped=CLIPPED, slope=4):
    """Use the loss at the smallest total degree for both branches."""
    m, w, v, c, grade = clipped
    z, moment, weight, rank = gr.sq.data(clipped)
    box = [(0, 0), (0, w), (0, w), (0, w), (0, c), (0, 0)]
    jumps = gr.tc.count(box, [p - w])
    box[1] = (0, 0)
    jumps += gr.tc.count(box, [p - w])
    scale = 1342169
    assert 0 < scale * A < m * N and VARIANCE > 0
    weighted = (m - 1) * A + int(N * scale * VARIANCE)
    penalty = jumps * (Fraction(N, 8) + N * scale**2 * VARIANCE / 2)
    print("jumps, weighted cutoff", jumps, weighted)
    last = min(v // first, w // 13, c // q)
    for cutoff, cost, num, den in ((weighted, penalty, 3, 4), (m * A, 0, slope, 1)):
        assert 0 < cutoff + w < gr.tq.BUDGET
        loss = width_loss(first, cutoff, (v, w, c, grade), last, num, den, q=q)
        margin = cutoff * z - D * moment + weight - N * rank - cost - loss
        print("full slope, margin floor", Fraction(num, den), margin // 1, flush=True)
        assert margin > 0


def stopped(
    d,
    surplus,
    scale,
    *,
    q=3,
    limits=(W, C, J),
    excess_cap=E,
    linear=3250000,
    penalty=160000000,
):
    """Check the convex terminal envelope and the clipped quadratic vertices."""
    weight, cap, steps = limits
    b = d * D - 13 + GAMMA
    h = Fraction(b, A)
    v, w, c = V - d * steps, weight - 13 * steps, cap - q * steps
    assert min(v, w, c) > 0
    loss = width_loss(d, M * A, (V, weight, cap, None), steps, 3, 4, q=q)
    alpha = Fraction(linear * scale, N)
    beta = Fraction(penalty * scale, N)

    def terminal(excess):
        bound = M * A - steps * (b + excess) + w
        assert bound > 0
        z, moment, _ = dimensions(SimpleNamespace(v=min(v, bound // D), W=w, c=c))
        return bound * z - D * moment

    envelope = max(terminal(0), terminal(excess_cap) + alpha * excess_cap)
    constant = (surplus - loss - envelope) / Fraction(N)

    def test(g):
        order = M - steps * g
        rank = gr.tc.rank(order, w, v, c)[2] if order > 0 else 0
        a = alpha * (g - h)
        point = min(1, max(0, S - a / (2 * beta)))
        return rank + constant + a * point + beta * ((point - S) ** 2 - VARIANCE)

    value, site = min((test(g), g) for g in range((M + steps - 1) // steps + 1))
    print(d, "minimum at order", site, "normalized floor", N * value // scale)
    assert value > 0


@cache
def certificate():
    assert 10000 < K < A <= N <= 6 * A and N <= 10 * (A - K)
    assert 4 * GAMMA >= 3 * D and GAMMA + E >= 4 * D
    assert M * A + W < gr.tq.BUDGET and CLIPPED[1] <= W and CLIPPED[2] <= V
    full()
    z, moment, weight = dimensions(SimpleNamespace(v=V, W=W, c=C))
    surplus = M * A * z - D * moment + weight - N * gr.tc.rank(M, W, V, C)[2]
    bounds = {}
    for d in (11, 12):
        stopped(d, surplus, M * z)
        regular = gr.charge(d, 13, V, W)
        split = max(
            gr.tq.graph(i, w, 1) + gr.tq.partition(d - i, 13 - w, 2)
            for w in (4, 5)
            for i in range((w + 3) // 4, d - (13 - w + 3) // 4 + 1)
        )
        print(d, "regular, split", ceil(regular), ceil(split), flush=True)
        bounds[d] = ceil(max(regular, split))
        assert bounds[d] < gr.tq.BUDGET
    return bounds


def verify(agreements=A):
    """Select exactly A of the hits. Return ceilings before prior charges."""
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    assert A <= agreements <= N
    return certificate().copy()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("agreements", type=int, nargs="?", default=A)
    agreements = parser.parse_args().agreements
    if not A <= agreements <= N:
        parser.error(f"agreements must be between {A} and {N}")
    print(verify(agreements))
