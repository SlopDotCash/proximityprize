"""Exact simultaneous filtration and width correction for joint-quarter.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: joint_quarter.py")


import json
from fractions import Fraction
from functools import cache
from itertools import combinations, pairwise, product
from math import ceil

if __package__:
    from . import isolated_quarter as iq
else:
    import isolated_quarter as iq

A = 474549309
N, K, D = iq.N, iq.K, iq.D
B = Fraction(K * N, A)
# The progression step clears every width breakpoint and partition period.
STEP = 240
TERMS = [
    (1 + j, sum(subset), (-1) ** j)
    for j in range(4)
    for subset in combinations((1, 2, 3), j)
]


@cache
def partitions(*weights):
    """Coefficients with the slack factor 1/(1-z) included."""
    table = [1] * (8 * 7 * STEP + 1)
    for weight in weights:
        for i in range(weight, len(table)):
            table[i] += table[i - weight]
    return table


def intervals(caps, slopes):
    """Return the successive starting indices and exclusive cutoff."""
    cuts = [0]
    for j in range(1, len(slopes)):
        cuts.append((caps[j] - caps[j - 1]) // (slopes[j] - slopes[j - 1]) + 1)
    stop = min(v // k for v, k in zip(caps, slopes)) + 1
    assert cuts == sorted(cuts)
    return [min(cut, stop) for cut in cuts] + [stop]


def certify(caps, shifts, slopes):
    """Check that the same tail formulas hold forever along this progression."""
    w, dw = caps[-1], shifts[-1]
    caps, shifts = caps[:-1], shifts[:-1]
    assert min(caps) >= 0 and min(shifts) >= 0
    # The last width bound continues to give the earliest cutoff.
    assert all(v % k == 0 for v, k in zip(shifts, slopes))
    for row in (caps, shifts):
        assert row[-1] // slopes[-1] == min(v // k for v, k in zip(row, slopes))
    # Raw breakpoints move by integral, ordered increments. Check that
    # clipping each one at the cutoff is stable at every later step.
    stop = caps[-1] // slopes[-1] + 1
    speed = shifts[-1] // slopes[-1]
    moves = [0]
    for j in range(1, len(slopes)):
        den = slopes[j] - slopes[j - 1]
        pos = (caps[j] - caps[j - 1]) // den + 1
        move, rem = divmod(shifts[j] - shifts[j - 1], den)
        assert rem == 0 and moves[-1] <= move <= speed
        assert pos <= stop or move == speed
        moves.append(move)
    moves.append(speed)
    for start, move in zip(intervals(caps, slopes), moves):
        for b, offset, _ in TERMS:
            delta = dw - b * move
            assert delta % 12 == 0
            for shift in (offset, offset + b):
                arg = w - b * start - shift
                assert delta == 0 or (arg >= 0) == (delta > 0)


def ambient(caps, slopes):
    """Sum affine widths against the eight signed partition terms."""
    w = caps[-1]
    cuts = intervals(caps[:-1], slopes)
    total = 0
    for b, offset, sign in TERMS:
        H = partitions(1, 2, 3, b)
        J = partitions(1, 2, 3, b, b)
        for j, k in enumerate(slopes):
            for start, direction in ((cuts[j], 1), (cuts[j + 1], -1)):
                arg = w - offset - b * start
                if arg >= 0:
                    tail = (caps[j] + 1 - k * start) * H[arg]
                    if arg >= b:
                        tail -= k * J[arg - b]
                    total += sign * direction * tail
    return total


def direct(caps, slopes):
    """Cross-check the interval summation one positive-slot degree at a time."""
    F = partitions(1, 2, 3)
    w = caps[-1]
    count = 0
    for x in range(w + 1):
        width = 1 + min(v - k * x for v, k in zip(caps[:-1], slopes))
        if width <= 0:
            break
        count += width * sum(
            sign * F[t] for b, off, sign in TERMS if (t := w - b * x - off) >= 0
        )
    return count


def leading(values, order):
    """Normalized coefficient, using the proved degree bound of five."""
    assert len(values) == 6
    for _ in range(order):
        values = [v - u for u, v in pairwise(values)]
    assert len(set(values)) == 1
    return Fraction(values[0], STEP**order)


def graph(mu, nu=None):
    """Normalize the hypersurface term and average the graph-relation term."""
    assert 32 <= mu <= 36
    if nu is None:
        slopes = (1, 5)
        degrees = (18, mu)
    else:
        assert mu == 36 and 22 <= nu <= 26
        slopes = (1, 3, 5)
        degrees = (18, nu, mu)
    increments = tuple(v - 1 for v in degrees) + (8,)
    relation = tuple(v - k for v, k in zip(degrees, slopes)) + (7,)
    equation = degrees + (11,)
    shifts = tuple(STEP * x for x in increments)

    def caps(i, s, j):
        return tuple(
            i * x - s * y - j * z for x, y, z in zip(increments, relation, equation)
        )

    def h(i, s):
        return ambient(caps(i, s, 0), slopes) - ambient(caps(i, s, 1), slopes)

    first = set()
    second = []
    for i in range(STEP, 2 * STEP):
        for s, j in product(range(2), repeat=2):
            row = caps(i, s, j)
            certify(row, shifts, slopes)
            if i in (STEP, STEP + 1):
                assert ambient(row, slopes) == direct(row, slopes)
        levels = range(i, i + 6 * STEP, STEP)
        xs = [h(lvl, 0) for lvl in levels]
        ys = [v - h(lvl, 1) for v, lvl in zip(xs, levels)]
        first.add(leading(xs, 4))
        second.append(leading(ys, 3))
    assert len(first) == 1
    if mu == 32:
        assert len(set(second)) > 1
    return first.pop() + sum(second) / STEP


def special_volume():
    lifted, _ = iq.check_tilt(32, 5)
    joint = {mu: graph(mu) for mu in range(32, 37)}
    # A term attaining mu=36 also has t+2x>=22. All terms have t+2x<=26.
    feasible = [
        (t + 4 * x, t + 2 * x)
        for t in range(19)
        for x in range(t + 1)
        if t + 4 * x <= 36
    ]
    assert (
        min(v for u, v in feasible if u == 36) == 22
        and max(v for _, v in feasible) == 26
    )
    refined = {nu: graph(36, nu) for nu in range(22, 27)}
    value = max(lifted, *[joint[m] for m in range(32, 36)], *refined.values())
    assert value == Fraction(54665, 2) < joint[36]
    return value, {
        "lifted": str(lifted),
        "joint": {m: str(x) for m, x in joint.items()},
        "refined": {v: str(x) for v, x in refined.items()},
    }


def isolated():
    board = iq.ct.Board(*iq.AUX["isolated"])
    data = iq.ct.audit(board)
    assert board.m * A + board.W < iq.BUDGET
    W, c, C = board.W, board.c, board.tilt[2]

    def test(a, mu):
        surplus = (
            board.m * a * data["jets"]
            - D * data["moment"]
            + data["weight_moment"]
            - N * data["rank"]
        )
        loss = board.graded_loss(a, D, *iq.SPECIAL, a - D + 4, 0, mu)
        refund = 0
        for t in range((board.m * a + W) // D + 1, board.v + 1):
            count = board.prefix(t, W, c, C) - board.prefix(t - 1, W, c, C)
            assert count >= 0
            refund += (D * t - board.m * a - W) * count
        return {
            "agreements": a,
            "mu": mu,
            "surplus": surplus,
            "loss": loss,
            "refund": refund,
            "margin": surplus + refund - loss,
        }

    current = test(A, 37)
    previous = test(A - 1, 37)
    control = test(474549490, 32)
    assert previous["margin"] < 0 < current["margin"]
    assert 0 < control["margin"] < control["refund"]
    return dict(data, tests=[current], previous=previous, control=control)


@cache
def singular(d, w):
    E, G = d - 1, w - 4
    assert 1 <= G <= E and 36 * E >= 25 * G
    return iq.ci.second(4, E, G, d, w, E, G) * sum((2 * B) ** i for i in range(4))


def charges(volume):
    cells = list(iq.products(volume))
    assert len({cell for cell, _ in cells}) == len(cells)
    cleanup = iq.deletion(B, 43, 14, "early")
    best = {}
    rows = 0
    for (d, w, q), degree in cells:
        points = degree * (K + 4) ** 4
        for r in range(w, iq.W0 + 1):
            if 0 < r - w < 4:
                continue
            rows += 1
            cost = iq.outside(A, d, r)
            initial = singular(iq.D0, iq.W0)
            deleted = 0
            if r > w:
                deleted = (
                    iq.deletion(B, iq.D0 - d, r - w, "early")
                    + iq.deletion(B, 59, 23, "middle")
                    + iq.deletion(B, 43, 14, "late")
                )
                if w <= 7:
                    deleted += iq.deletion(B, 18, 11, "isolated")
            elif (d, w, q) == iq.SPECIAL:
                v, W = iq.PRIMARY[2] - iq.ELL * d, iq.PRIMARY[1] - iq.ELL * r
                assert (v, W) == (3464, 1901)
                pinned = iq.ct.tc.cross_order.fourth.cost(
                    4, A, W, v, iq.ELL, iq.POWER, pinned=True
                )[0]
                assert pinned <= cost
                cost = pinned
                initial = singular(d, w)
            parts = (cost, initial, deleted, cleanup, points)
            assert all(isinstance(x, (Fraction, int)) for x in parts)
            row = (sum(parts), (d, w, q, r), degree, parts)
            if q not in best or row > best[q]:
                best[q] = row
    assert (len(cells), rows) == (457, 26339)
    total, cell, _, _ = max(best.values())
    assert cell == (*iq.SPECIAL, 11) and ceil(total) < iq.BUDGET
    maxima = [
        {
            "cell": cell,
            "volume": str(degree),
            "parts": list(map(ceil, parts)),
            "ceiling": ceil(cost),
        }
        for cost, cell, degree, parts in best.values()
    ]
    return {
        "products": len(cells),
        "rows": rows,
        "maxima": maxima,
        "ceiling": ceil(total),
        "budget": iq.BUDGET,
        "slack": iq.BUDGET - ceil(total),
    }


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    volume, graphs = special_volume()
    auxiliary = {key: iq.auxiliary(key, A, 37) for key in ("early", "middle", "late")}
    auxiliary["isolated"] = isolated()
    result = {
        "agreements": A,
        "safe_errors": N - A,
        "first_failure_floor": N - A + 1,
        "primary": iq.primary(A),
        "graphs": graphs,
        "charges": charges(volume),
        "auxiliaries": auxiliary,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
