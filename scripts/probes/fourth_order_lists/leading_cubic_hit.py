"""Exact regular cubic population checks for leading-cubic-hit.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: leading_cubic_hit.py")


from fractions import Fraction as F
from functools import cache

if __package__:
    from . import graded_hit_orders as gr
else:
    import graded_hit_orders as gr

N, K, D = gr.N, gr.K, gr.D
A, U, Q = 474000000, 42000000, F(49, 250)
SUPPORT = (2000, 1936, 3533, 273, 9640)
GAMMA = A - D + 4


@cache
def sources():
    """Check the missed-site inequality and both initial dimension bounds."""
    assert N == 2**30 and K == 2**28 and D == K - 1
    assert 10000 < K < A < N <= 6 * A and N <= 10 * (A - K)
    variance = Q * N - F(A**2, N)
    assert 20 * A <= 9 * N and 0 < 10 * variance < 2 * D - A - 8 - U
    m, W, _, c, _ = SUPPORT
    Z, P, Uw, R = gr.sq.data(SUPPORT)
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    J = gr.tc.count(box, [gr.weight - W])
    box[1] = (0, 0)
    J += gr.tc.count(box, [gr.weight - W])
    L = round(F(99 * Z, 100 * J))
    assert (J, L) == (23826900336, 2685) and 0 < L * A < m * N
    weighted = (m - 1) * A + int(L * variance)
    penalty = J * (F(N, 8) + L**2 * variance / 2)
    debit = D * P - Uw + N * R
    return (
        (m * A, m * A * Z - debit, GAMMA - U, 3, 5),
        (weighted, weighted * Z - debit - penalty, GAMMA, 3, 4),
    )


def margins(d):
    """Subtract all positive-width quotient losses in the two populations."""
    assert 14 <= d <= 17 and d - 3 < 15
    _, W, v, c, C = SUPPORT
    j = gr.step
    box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, min(v // d, W // 12, c // 3))]
    cuts = [
        gr.total + d * j - v,
        gr.weight + 12 * j - W,
        gr.r + 3 * j - c,
        gr.total + 4 * gr.length + max(d, 15) * j - C,
    ]
    for B, free, eta, num, den in sources():
        assert 0 < num * D <= den * eta and eta < D and 0 < B + W < 2**254
        width = den * gr.total + (den * d + num) * j - den * (B + W + eta - 1) // D
        margin = free - eta * gr.tc.count(box, cuts + [width], k=100003)
        assert margin > 0
        yield margin // 1


def charge(d):
    """Include the possible polynomial roots of the leading coefficient."""
    assert 14 <= d <= 17
    _, W, v, _, _ = SUPPORT
    assert max(2 * v, 2 * W) <= K - 2600
    proper = gr.charge(d, 12, v, W)
    assert proper == 4 * (K + 80) ** 3 * F(13**2, 24) * (
        13 * (d * W + 12 * v) + (3 * d - F(325, 12)) * 12 * W
    )
    assert 2 * proper == gr.charge(d, 12, 2 * v, 2 * W)
    bound = 2 * proper + d - 3
    assert 0 < bound < 2**254 and bound.denominator == 1
    return int(bound)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    gr.check_injection()
    print("cutoffs", [row[0] for row in sources()])
    print("d uniform weighted charge")
    for d in range(14, 18):
        print(d, *margins(d), charge(d), flush=True)


if __name__ == "__main__":
    verify()
