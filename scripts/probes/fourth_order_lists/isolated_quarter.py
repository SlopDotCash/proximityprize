"""Recompute the quarter-rate certificate in isolated-quarter.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: isolated_quarter.py")


import json
from fractions import Fraction
from functools import cache
from math import ceil, comb

if __package__:
    from . import clipped_tangent as ct
    from . import separant_caps as sc
else:
    import clipped_tangent as ct
    import separant_caps as sc

N, K, D, BUDGET, ci = ct.N, ct.K, ct.D, ct.BUDGET, ct.ci
ELL, POWER = 33, 51
PRIMARY = ct.PRIMARY
D0, W0 = PRIMARY[2] // ELL, PRIMARY[1] // ELL
# Each support gives m, W, v, c, C for t+4x <= C.
AUX = {
    "early": (500, 488, 884, 90, 2420),
    "middle": (1800, 1750, 3182, 300, 8712),
    "late": (15000, 14580, 26520, 2400, 72600),
    "isolated": (200000, 194200, 353600, 32000, 966000),
}
# Total-degree caps starting at weight 4q. The tilted cell is additional.
CAPS = {
    1: (43, 43, 43, 43, 43, 33, 28, 23, 18, 14, 12),
    2: (35, 27, 23, 17, 12, 10, 8),
    3: (9, 7, 5),
}
SPECIAL = (18, 11, 2)
# Agreements, isolated quotient threshold, coordinate power.
PROFILES = ((474549491, 32, 5), (474549460, 33, 3))


def primary(A):
    m, W, v, _, _ = PRIMARY
    assert (N, K, D) == (2**30, 2**28, K - 1) and 6 <= K < A < N and 0 < A - D + 4 < D
    assert (D0, W0) == (122, 68) and 4 <= ELL <= m and ELL**3 <= 54 * (ELL - 3) ** 2
    assert POWER >= 10 and 4 * ELL <= W
    L = m * A - (ELL - 1) * (A - D)
    assert max(N, ELL * (10 * v + POWER * W), 3 * (K + 1) * (D0 + 1), L + 5) < BUDGET
    data = ct.audit(ct.Board(*PRIMARY))
    margin = L * (data["jets"] - 1) - D * data["moment"] - N * data["rank"]
    assert L > D * v and margin > 0
    return dict(data, cutoff=L, width=L - D * v, margin=margin, ell=ELL, power=POWER)


def boundaries(key):
    if key == "early":
        yield (60, 4, 1)
        yield (6, 24, 1)
    elif key == "middle":
        yield (44, 4, 1)
        yield (4, 15, 1)
    elif key == "late":
        for q, caps in CAPS.items():
            assert len(caps) + 4 * q == 15
            for w, cap in enumerate(caps, 4 * q):
                if cap < 43:
                    d = cap + 1
                    if (d, w, q) == SPECIAL:
                        d += 1
                    yield d, w, q
    else:
        assert key == "isolated"
        yield SPECIAL


def auxiliary(key, A, threshold):
    gamma = A - D + 4
    board = ct.Board(*AUX[key])
    data = ct.audit(board)
    assert board.m * A + board.W < BUDGET
    # Signed initial widths are lower bounds even when some are negative.
    slope = board.m * data["jets"]
    surplus = A * slope - D * data["moment"] + data["weight_moment"] - N * data["rank"]

    def test(degrees, a=A, gap=gamma):
        mu = threshold if key == "isolated" else degrees[0]
        loss = board.graded_loss(a, D, *degrees, gap, 0, mu)
        return {
            "degrees": degrees,
            "gap": gap,
            "mu": mu,
            "loss": loss,
            "margin": surplus - (A - a) * slope - loss,
        }

    tests = [test(degrees) for degrees in boundaries(key)]
    if key == "early":
        tests.append(test((1, 4, 1), gap=4))
    assert all(row["margin"] > 0 for row in tests)
    if key == "isolated":
        data["previous"] = test(SPECIAL, A - 1, gamma - 1)
        assert data["previous"]["margin"] < 0
    return dict(data, surplus=surplus, tests=tests)


def tilted_terms(nu, power):
    E, G = nu - 1, 8 * power
    return ci.first(4, E, G, nu, 11 * power), ci.second(
        4, E, G, nu, 11 * power, nu - power, 7 * power
    )


def check_tilt(threshold, power):
    """Compare both directional terms with exact monomial differences."""
    # Bound the secondary grading monomial by monomial.
    limit = max(
        t + (power - 1) * x
        for t in range(SPECIAL[0] + 1)
        for x in range(t + 1)
        if t + 4 * x < threshold
    )
    step = 12
    size = 8 * power * (108 + 4 * step)
    board = ct.cr.tq.Board(1, size, size, size // 4)

    def difference(order, start, func):
        return Fraction(
            sum(
                (-1) ** (order - i) * comb(order, i) * func(start + i * step)
                for i in range(order + 1)
            ),
            step**order,
        )

    def check(nu):
        def h(i, j=0):
            d = i * (nu - 1) - j * (nu - power)
            w = power * (8 * i - 7 * j)
            assert 0 <= w <= size
            return board.count(d, w, size // 4) - board.count(
                d - nu, w - 11 * power, size // 4
            )

        hypersurface, relations = tilted_terms(nu, power)
        for start in (96, 108):
            assert difference(4, start, h) == hypersurface
            assert difference(3, start, lambda i: h(i) - h(i, 1)) == relations
        return (hypersurface + relations) / power**4

    volume, nu = max((check(i), i) for i in range(SPECIAL[0], limit + 1))
    assert nu == limit
    assert (volume, nu) == {
        5: (Fraction(391744, 15), 31),
        3: (Fraction(1423729, 54), 24),
    }[power]
    return volume, limit


def products(tilted_volume):
    yield (0, 0, 0), Fraction(0)
    for q, caps in CAPS.items():
        for w, limit in enumerate(caps, 4 * q):
            for d in range((w + 3) // 4, limit + 1):
                if q == 1:
                    volume = ci.fi.volume(4, d, w)
                elif q == 2:
                    volume = sc.separant(d, w)
                else:
                    assert q == 3
                    # The retained c5 graph has the same formula at q=3.
                    volume = ci.quadratic(d, w)
                yield (d, w, q), volume
    yield SPECIAL, tilted_volume


@cache
def outside(A, d, r):
    v = PRIMARY[2] - ELL * d
    W = max(4 * ELL, PRIMARY[1] - ELL * r)
    assert (
        v >= W
        and 2 * v // ELL >= 2
        and 10 * (v // ELL) + POWER * (W // ELL) >= 10 + 4 * POWER
    )
    args = (4, A, W, v, ELL, POWER)
    cost = ct.tc.cross_order.charge(*args, 0, 0) / 2
    assert ct.tc.cross_order.fourth.cost(*args, pinned=True)[0] <= cost
    return cost


@cache
def deletion(B, s, t, key):
    _, W, v, _, _ = AUX[key]
    return sc.deletion(s, t, v, W) * B**3


def charges(A, tilted_volume):
    B = Fraction(K * N, A)
    E, G = D0 - 1, W0 - 4
    assert 1 <= G <= E and 36 * E >= 25 * G
    singular = ci.second(4, E, G, D0, W0, E, G) * sum((2 * B) ** j for j in range(4))
    best = {}
    cells = list(products(tilted_volume))
    count = 0
    for (d, w, q), volume in cells:
        points = volume * (K + 4) ** 4
        for r in range(w, W0 + 1):
            if 0 < r - w < 4:
                continue
            count += 1
            parts = (
                outside(A, d, r),
                singular,
                deletion(B, D0 - d, r - w, "early"),
                deletion(B, 59, 23, "middle"),
                deletion(B, 43, 14, "late"),
                deletion(B, 18, 11, "isolated") if w <= 7 else 0,
                deletion(B, 43, 14, "early"),
                points,
            )
            assert all(isinstance(x, (Fraction, int)) for x in parts)
            row = (sum(parts), (d, w, q, r), volume, parts)
            if q not in best or row > best[q]:
                best[q] = row
    assert (len(cells), count) == (457, 26339)
    total, cell, _, _ = max(best.values())
    assert cell == (17, 11, 2, 11) and ceil(total) < BUDGET
    maxima = [
        {
            "cell": cell,
            "volume": str(volume),
            "parts": list(map(ceil, parts)),
            "ceiling": ceil(cost),
        }
        for cost, cell, volume, parts in best.values()
    ]
    return {
        "products": len(cells),
        "rows": count,
        "maxima": maxima,
        "ceiling": ceil(total),
        "budget": BUDGET,
        "slack": BUDGET - ceil(total),
    }


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for A, threshold, power in PROFILES:
        volume, limit = check_tilt(threshold, power)
        result = {
            "agreements": A,
            "safe_errors": N - A,
            "first_failure_floor": N - A + 1,
            "primary": primary(A),
            "caps": CAPS,
            "lift": {"power": power, "limit": limit, "volume": str(volume)},
            "charges": charges(A, volume),
            "auxiliaries": {key: auxiliary(key, A, threshold) for key in AUX},
        }
        print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
