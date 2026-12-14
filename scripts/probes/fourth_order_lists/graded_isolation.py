"""Recompute the graded half-rate isolation certificate in graded-isolation.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: graded_isolation.py")


import json
from fractions import Fraction
from functools import cache
from itertools import pairwise, product
from math import ceil

if __package__:
    from . import isolated_half as ih
    from .graded_tilt import Graded
else:
    import isolated_half as ih
    from graded_tilt import Graded

ct, ci = ih.ct, ih.ci
N, K, D = ih.N, ih.K, ih.D
A, ELL, U = 723449485, 35, 10000000
CAPS = (26, 24, 21, 18, 13, 7)
GAMMA = A - D + 4
LIGHT = ((1000, 724, 1348, 100), (3, 2, 4721))
MIDDLE = ((6000, 4344, 8088, 570), (3, 2, 28326))
LINEAR = ct.AUXILIARIES[0]["linear"]
ISOLATED = ct.AUXILIARIES[0]["isolated"]


def graph_count(r, shift):
    """Count filtered monomials before or after allowing for a multiple of H."""
    limit = 5 * r - 8 * shift
    if limit < 0:
        return 0
    counts = [1] + [0] * limit
    factors = [0] * (limit + 1)
    for j in range(1, 5):
        for a in range(j, limit + 1):
            counts[a] += counts[a - j]
            factors[a] += factors[a - j] + counts[a - j]
    total = 0
    for a in range(limit + 1):
        top = min(12 * r - 13 * shift, (49 * r - 56 * shift - a) // 4)
        assert top >= a
        total += (top + 1) * counts[a] - factors[a]
    return total


def graph_degree():
    """Evaluate the leading coefficient and check small counts independently."""
    for r in range(1, 6):
        for shift in (0, 1):
            limit = 5 * r - 8 * shift
            direct = 0
            for exps in product(*(range(limit // j + 1) for j in range(1, 5))):
                a = sum(j * count for j, count in enumerate(exps, 1))
                if a <= limit:
                    for t in range(sum(exps), 12 * r - 13 * shift + 1):
                        direct += 4 * t + a <= 49 * r - 56 * shift
            assert graph_count(r, shift) == direct

    common = Fraction(13 + 14 * (5**4 - 1), 24)
    top = Fraction(8 * 5**3, 6) * (11 - 5 * Fraction(25, 48))
    degree = common + top
    old = ci.fi.volume(4, 13, 8)
    assert degree == old + Fraction(5**4 - 1, 24) - Fraction(8 * 5**3, 6)
    # These finite differences are controls. The asymptotic proof is in the note.
    for start in (2, 13, 24, 35):
        diffs = [
            graph_count(r, 0) - graph_count(r, 1) for r in range(start, start + 49, 12)
        ]
        for _ in range(4):
            diffs = [b - a for a, b in pairwise(diffs)]
        assert Fraction(diffs[0], 12**4) == degree
    return degree


def correction(board, agreement):
    """Guaranteed positive-part correction from the discarded signed widths."""
    m, W, v, c = board.m, board.W, board.v, board.c
    lo = (m * agreement + W) // D
    assert lo < v
    # Use the original clipped support, before any quotient has been removed.
    previous = board.clipped_count(lo, W, c, 0)
    total = 0
    for t in range(lo + 1, v + 1):
        count = board.clipped_count(t, W, c, 0)
        assert count >= previous
        total += (count - previous) * (D * t - m * agreement - W)
        previous = count
    return total


def auxiliary(spec, cuts, graded=False):
    support, tilt = spec
    m, W, v, c = support
    board = ct.cr.Capped(*support, tilt)
    data = ct.audit(board, tilt)
    z = data["jets"]
    assert z == board.clipped_count(v, W, c, 0)
    signed = m * A * z - D * data["moment"] + data["weight_moment"] - N * data["rank"]
    extra = correction(board, A) if graded else 0
    surplus = signed + extra
    tests = []
    for cut in cuts:
        d, w, q, gap, excess = cut
        assert 0 < gap < D and excess >= 0
        if graded:
            assert (d, w, q, gap, excess) == (13, 8, 1, GAMMA, 0)
            chain = Graded(*support, tilt)
            loss = chain.graded_loss(A, D, *cut, 43)
            old_extra = correction(board, A - 1)
            old_loss = chain.graded_loss(A - 1, D, d, w, q, gap - 1, excess, 43)
            old_margin = signed - m * z + old_extra - old_loss
            assert old_margin < 0
            data.update(
                mu=43,
                previous_correction=old_extra,
                previous_loss=old_loss,
                previous_margin=old_margin,
            )
        else:
            loss = board.loss(A, D, *cut)
        assert loss < surplus
        tests.append({"cut": cut, "loss": loss, "margin": surplus - loss})
    return dict(data, signed=signed, correction=extra, surplus=surplus, tests=tests)


def charges(degree):
    B = Fraction(K * N, A)
    _, W, v, _ = ih.PRIMARY
    d0, w0 = v // ELL, W // ELL

    @cache
    def outside(r):
        weight = max(4 * ELL, W - ELL * r)
        assert 4 * ELL <= weight <= W
        assert 10 * d0 + ih.POWER * (weight // ELL) >= 10 + 4 * ih.POWER
        args = (2, A, weight, v, ELL, ih.POWER)
        off = ih.tc.cross_order.charge(*args, 0, 0) / 2
        assert ih.tc.cross_order.fourth.cost(*args, pinned=True)[0] <= off
        return off

    def deletion(s, t, spec):
        assert s >= t >= 0
        _, weight, total, _ = spec[0]
        return B**3 * ci.deletion(s, t, total, weight)

    E, F = d0 - 1, w0 - 4
    assert 1 <= F <= E and 36 * E >= 25 * F
    singular = ci.second(4, E, F, d0, w0, E, F) * sum((2 * B) ** i for i in range(4))
    exceptions = (1 + w0) * N**2
    assert all(LIGHT[0][j] <= MIDDLE[0][j] <= LINEAR[0][j] for j in (1, 2))
    plain = outside(0) + singular + exceptions
    plain += deletion(d0, w0, LINEAR) + deletion(13, 8, ISOLATED)
    rows = []
    for volume, d, w in ih.volumes(CAPS):
        if (d, w) == (13, 8):
            volume = degree
        earlier = LIGHT if w >= 8 else MIDDLE
        for r in range(w, w0 + 1):
            if 0 < r - w < 4:
                continue
            parts = (
                outside(r),
                singular,
                exceptions,
                deletion(d0 - d, r - w, earlier),
                deletion(max(d, w), w, LIGHT),
                volume * (K + 4) ** 4,
            )
            assert all(isinstance(x, (int, Fraction)) for x in parts)
            rows.append((sum(parts), (d, w, r), volume, parts))
    split, cell, volume, parts = max(rows)
    ceiling = ceil(max(plain, split))
    assert len(rows) == 4139 and cell == (13, 8, 8) and volume == degree
    assert ceiling < ih.BUDGET
    return {
        "limits": (d0, w0),
        "rows": len(rows),
        "cell": cell,
        "volume": str(volume),
        "parts": list(map(ceil, parts)),
        "plain": ceil(plain),
        "split": ceil(split),
        "ceiling": ceiling,
        "budget": ih.BUDGET,
        "slack": ih.BUDGET - ceiling,
    }


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert 0 < U < GAMMA < D
    primary = ih.PRIMARY, ct.PRIMARY_TILTS[0]
    for support, tilt in (primary, LIGHT, MIDDLE, LINEAR, ISOLATED):
        m, W, v, c = support
        assert 0 < 4 * c <= W and tilt[:2] == (3, 2) and tilt[2] >= 3 * v
        assert max(m * A, v + 2 * W + 1, tilt[2]) < ih.BUDGET
    # Only the low-contact test moves out of the original higher-product suite.
    *middle, low = ih.cuts("higher", A, U, CAPS)
    assert len(middle) == 4 and low == (1, 4, 1, 4, 0)
    degree = graph_degree()
    result = {
        "agreements": A,
        "safe_errors": N - A,
        "first_failure_floor": N - A + 1,
        "threshold": U,
        "caps": CAPS,
        "graph_degree": str(degree),
        "primary": ih.primary(A, ELL),
        "light": auxiliary(LIGHT, [(3, 12, 2, GAMMA, 0), low]),
        "middle": auxiliary(MIDDLE, middle),
        "linear": ih.auxiliary("linear", A, U, CAPS),
        "isolated": auxiliary(ISOLATED, [(13, 8, 1, GAMMA, 0)], graded=True),
        "charges": charges(degree),
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
