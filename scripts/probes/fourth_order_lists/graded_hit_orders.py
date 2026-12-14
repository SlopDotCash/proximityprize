"""Common graded orders and quarter-rate proper charges in graded-hit-orders.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: graded_hit_orders.py")


from fractions import Fraction
from functools import cache
from itertools import product
from math import ceil

if __package__:
    from . import shifted_quarter as sq
    from .triangular_contact import new
else:
    import shifted_quarter as sq
    from triangular_contact import new

tq, tc = sq.tq, sq.tc
N, K, D = tq.N, tq.K, tq.D
LO, HI = 474340000, 474345000
Q = Fraction(1953, 10000)
SMALL = (10000, 9773, 17667, 1631, 48207)
LARGE = (40000, 39092, 70668, 6526, 192828)
UNIFORM = (1000000, 977300, 1766700, 163150, 4820700)
OTHER = (1000000, 972830, 1766700, 166310, 4821100)
PRIOR = (42410400, 23457299)
b, i, j, a, r, step = (tc.LinearForm(e + (0,)) for e in tc.I)
length = i + j + a + r
total = b + length
weight = i + 2 * j + 3 * a + 4 * r


def small_columns(W, c, C):
    indices = product(range(W + 1), range(W // 2 + 1), range(W // 3 + 1), range(c + 1))
    for first, second, third, last in indices:
        end = W - 4 * last - 3 * third - 2 * second
        if first > end:
            continue
        x = first + second + third + last
        args = (first, second, third, last, end - first, c - last)
        for zeros in range(min(2 * W - x, C - 5 * x) + 1):
            h = (C - 5 * x - zeros) // 4
            full = clip = 0
            while new(zeros, *args, full + 1):
                full += 1
            while new(min(zeros, h), *args, clip + 1):
                clip += 1
            assert clip == min(full, 3 * h + min(h, c - last))
            image = first + (h + 1 if clip < full else 0)
            assert image <= end + 1
            yield zeros + clip, second, third, last, image


def check_injection():
    """Check clipped promotions and the proposed injection by enumeration."""
    cases = 0
    for W in range(3, 13):
        for c in range(W // 4 + 1):
            for C in range(2 * W, 6 * W + 1, W):
                columns = list(small_columns(W, c, C))
                assert len(columns) == len(set(columns))
                cases += len(columns)
    assert cases == 99250


@cache
def source(support, weighted):
    m, W, _, c, _ = support
    Z, P, U, R = sq.data(support)
    cutoff = m * LO
    penalty = 0
    if weighted:
        box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
        J = tc.count(box, [weight - W])
        box[1] = (0, 0)
        J += tc.count(box, [weight - W])
        L = round(Fraction(99 * Z, 100 * J))
        variance = Q * N - Fraction(HI**2, N)
        assert variance > 0 and 0 < L * HI < m * N
        cutoff += int(L * variance) - LO
        penalty = J * (Fraction(N, 8) + L**2 * variance / 2)
        print("common orders", support, "J,L,cutoff", J, L, cutoff, flush=True)
    assert 0 < cutoff + W < tq.BUDGET
    return cutoff, cutoff * Z - D * P + U - N * R - penalty


def compare(d, w, support, saving=0):
    """Upper bound the full quotient loss by counting positive widths."""
    _, W, v, c, C = support
    cutoff, free = source(support, not saving)
    eta = HI - D + 4 - saving
    num, den = (23, 30) if not saving else ((3, 4) if saving <= 4000000 else (7, 10))
    assert 0 < num * D <= den * eta and eta < D
    mu = max(d, 5 * (w // 3))
    box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, min(v // d, W // w, c // 2))]
    cuts = [
        total + d * step - v,
        weight + w * step - W,
        r + 2 * step - c,
        total + 4 * length + mu * step - C,
        den * total + (den * d + num) * step - den * (cutoff + W + eta - 1) // D,
    ]
    margin = free - eta * tc.count(box, cuts, k=100003)
    assert margin > 0
    return margin // 1


def charge(d, w, v, W):
    s = max(d, w + 1)
    assert max(v, W) <= K - 2600
    bound = 4 * (K + 80) ** 3 * tq.pc.ci.second(4, s, w + 1, d, w, v, W)
    assert 0 < bound < 2**254
    return bound


def split_charge(d, w):
    """Sum regular graph costs over every feasible last-linear split."""
    return max(
        tq.graph(u, h, 1) + tq.graph(d - u, w - h, 1)
        for h in range(4, w - 3)
        for u in range((h + 3) // 4, d - (w - h + 3) // 4 + 1)
    )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    assert 10000 < K < LO <= HI <= N <= 6 * LO and N <= 10 * (LO - K)
    check_injection()
    for d, w, support, uniform, saving in (
        (23, 11, SMALL, UNIFORM, 405000),
        (12, 13, SMALL, OTHER, 405000),
        (19, 12, SMALL, OTHER, 405000),
        (18, 12, SMALL, OTHER, 800000),
        (17, 12, LARGE, OTHER, 3300000),
        (16, 12, LARGE, OTHER, 6000000),
    ):
        margins = (compare(d, w, support), compare(d, w, uniform, saving))
        common = charge(d, w, support[2], support[1])
        complement = charge(d, w, uniform[2], uniform[1])
        joint = charge(d, w, support[2] + uniform[2], support[1] + uniform[1])
        assert common + complement == joint < tq.BUDGET
        print((d, w), margins, ceil(common), ceil(joint), flush=True)
        if (d, w) == (23, 11):
            v, W = PRIOR
            prior = charge(d, w, v, W)
            joint = charge(d, w, v + support[2], W + support[1])
            assert joint == prior + common
            split = split_charge(d, w)
            print(
                "prior, additive, retained split", ceil(prior), ceil(joint), ceil(split)
            )
            assert max(joint, common + complement, split) < tq.BUDGET
    for d in (20, 21):
        common = charge(d, 12, SMALL[2], SMALL[1])
        joint = common + charge(d, 12, OTHER[2], OTHER[1])
        assert joint < tq.BUDGET
        print((d, 12), "by monotonicity", ceil(common), ceil(joint))


if __name__ == "__main__":
    main()
