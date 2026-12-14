"""Recompute the half-rate isolated-point bound in isolated-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: isolated_half.py")


import json
from fractions import Fraction
from functools import cache
from math import ceil

if __package__:
    from . import clipped_terminal as ct
else:
    import clipped_terminal as ct

tc, ci = ct.tc, ct.tc.ci
N, BUDGET = ct.N, ct.BUDGET
K = N // 2
D = K - 1
POWER = 47
PRIMARY = (2330, 1714, 3100, 428)
# Agreement, primary multiplicity, first derivative threshold and terminal caps.
PROFILES = (
    (723528464, 36, 21000000, (25, 23, 20, 16, 11, 4)),
    (723491824, 35, 21000000, (25, 23, 20, 17, 12, 5)),
    (723471824, 35, 12000000, (26, 24, 21, 18, 12, 6)),
)


def primary(A, ell):
    d0, w0 = PRIMARY[2] // ell, PRIMARY[1] // ell
    m, W, v, c = PRIMARY
    assert N == 2**30 and 6 <= K < A < N and 0 < A - D < N // 4
    assert 4 <= ell <= m and ell**3 <= 54 * (ell - 3) ** 2
    assert POWER >= 10 and 2 * v // ell >= 2 and 10 * d0 + POWER * w0 >= 10 + 4 * POWER
    assert d0 <= 150 and N**2 - 9 >= N * (A - D)
    cutoff = m * A - (ell - 1) * (A - D)
    assert (
        max(
            ell * (10 * v + POWER * W),
            v + 2 * W + 1,
            m,
            N,
            cutoff + 5,
            3 * (K + 1) * (d0 + 1),
        )
        < BUDGET
    )
    data = ct.audit(ct.cr.tq.Board(m, W, v, c), ct.PRIMARY_TILTS[0])
    margin = cutoff * (data["jets"] - 1) - D * data["moment"] - N * data["rank"]
    previous = margin - (m - ell + 1) * (data["jets"] - 1)
    assert cutoff > D * v and margin > 0
    if ell == 36:
        assert previous < 0
    return dict(
        data, cutoff=cutoff, margin=margin, previous=previous, ell=ell, power=POWER
    )


def cuts(key, A, u, caps):
    gamma = A - D + 4
    if key == "higher":
        yield 2, 8, 2, ci.fi.gamma(A, D) + 8, 0
        yield 12, 8, 2, gamma, 0
        assert 0 < u < gamma
        yield 3, 9, 2, gamma - u, 0
        yield 3, 9, 2, gamma, D - 4 + 4 * (A - u) - (3 * D - 9)
        # Low-contact trajectories on the last linear factor.
        yield 1, 4, 1, 4, 0
    else:
        assert key == "linear"
        for w, cap in enumerate(caps, 4):
            yield cap + 1, w, 1, gamma, 0
        yield 3, 10, 1, gamma, 0


def auxiliary(key, A, u, caps):
    (m, W, v, c), tilt = ct.AUXILIARIES[0][key]
    assert tilt[:2] == (3, 2) and max(m, v + 2 * W + 1) < BUDGET
    board = ct.cr.Capped(m, W, v, c, tilt)
    data = ct.audit(board, tilt)
    assert data["jets"] == board.clipped_count(v, W, c, 0)
    # The true source uses positive parts, so the signed sum is a lower bound.
    assert D * v > m * A
    surplus = (
        m * A * data["jets"]
        - D * data["moment"]
        + data["weight_moment"]
        - N * data["rank"]
    )
    tests = []
    for cut in cuts(key, A, u, caps):
        assert 0 < cut[3] < D and cut[4] >= 0
        loss = board.loss(A, D, *cut)
        assert loss < surplus
        tests.append({"cut": cut, "loss": loss, "margin": surplus - loss})
    return dict(data, surplus=surplus, tests=tests)


def volumes(caps):
    for w, cap in enumerate(caps, 4):
        for d in range((w + 3) // 4, cap + 1):
            volume = ci.fi.volume(4, d, w)
            assert volume == ci.first(4, max(1, d - 1), w - 3, d, w)
            yield volume, d, w


def charges(A, ell, caps):
    B = Fraction(K * N, A)
    d0, w0 = PRIMARY[2] // ell, PRIMARY[1] // ell
    _, W, v, _ = ct.SUPPORTS[0]["higher"]
    _, large_W, large_v, _ = ct.SUPPORTS[0]["linear"]
    assert W <= large_W and v <= large_v

    @cache
    def outside(r):
        weight = max(4 * ell, PRIMARY[1] - ell * r)
        assert (
            4 * ell <= weight <= PRIMARY[1]
            and 10 * d0 + POWER * (weight // ell) >= 10 + 4 * POWER
        )
        args = (2, A, weight, PRIMARY[2], ell, POWER)
        off = tc.cross_order.charge(*args, 0, 0) / 2
        assert tc.cross_order.fourth.cost(*args, pinned=True)[0] <= off
        return off

    exceptions = (1 + w0) * N**2
    # Also covers the case in which the higher products alone exhaust the list.
    linear = ceil(
        outside(0) + exceptions + ci.deletion(d0, w0, large_v, large_W) * B**3
    )
    pairs = list(volumes(caps))
    if ell == 36:
        volume, d, w = max(pairs)
        assert (volume, d, w) == (Fraction(109375, 72), 11, 8)
        deletion = ci.deletion(d0, w0, v, W) * B**3
        points = volume * (K + 4) ** 4
        split = ceil(outside(0) + exceptions + deletion + points)
        data = {
            "cell": (d, w),
            "volume": str(volume),
            "deletion": ceil(deletion),
            "points": ceil(points),
        }
    else:
        E, F = d0 - 1, w0 - 4
        assert 1 <= F <= E and 36 * E >= 25 * F
        singular = ci.second(4, E, F, d0, w0, E, F) * sum(
            (2 * B) ** i for i in range(4)
        )
        rows = []
        for volume, d, w in pairs:
            points = volume * (K + 4) ** 4
            last = ci.deletion(max(d, w), w, v, W) * B**3
            for r in range(w, w0 + 1):
                if 0 < r - w < 4:
                    continue
                earlier = ci.deletion(max(d0 - d, r - w), r - w, v, W) * B**3
                parts = (outside(r), singular, exceptions, earlier, last, points)
                assert all(isinstance(x, (int, Fraction)) for x in parts)
                rows.append((sum(parts), (d, w, r), volume, parts))
        total, cell, volume, parts = max(rows)
        assert cell == (12, 8, 48) and volume == Fraction(61625, 36)
        split = ceil(total)
        data = {
            "cell": cell,
            "volume": str(volume),
            "rows": len(rows),
            "parts": list(map(ceil, parts)),
        }
    ceiling = max(linear, split)
    assert ceiling < BUDGET
    return dict(
        data,
        pairs=len(pairs),
        outside=ceil(outside(0)),
        exceptions=exceptions,
        linear=linear,
        split=split,
        ceiling=ceiling,
        budget=BUDGET,
        slack=BUDGET - ceiling,
    )


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for A, ell, u, caps in PROFILES:
        result = {
            "agreements": A,
            "safe_errors": N - A,
            "first_failure_floor": N - A + 1,
            "threshold": u,
            "caps": caps,
            "primary": primary(A, ell),
            "small": auxiliary("higher", A, u, caps),
            "large": auxiliary("linear", A, u, caps),
            "charges": charges(A, ell, caps),
        }
        print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
