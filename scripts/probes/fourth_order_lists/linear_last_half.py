"""Regular linear factors at 723050000 hits. See linear-last-half.md."""

import argparse

if __package__:
    from . import linear_w_half as prior
    from . import seventeen_ranges as ranges
else:
    import linear_w_half as prior
    import seventeen_ranges as ranges

A = 723050000
K, N, D, ep = ranges.K, ranges.N, ranges.D, ranges.ep
GAMMA = A - D + 4
SUPPORT = (240000, 176511, 322023, 33030, 1131402)
# Minimum normalized floors at prior.A from linear_w_half.signed().
SIGNED = {
    (18, 8): 38146,
    (19, 8): 91401,
    (20, 8): 200322,
    (8, 10): 285684,
    (9, 10): 228923,
    (10, 10): 60653,
}
UNIFORM = {(21, 8): 3384, (11, 10): 10238}
COST = 170273715509565159641408331791786666


def charge(d, w, v, W):
    """Regular open, two proper equations, filtration (d-1,w-3)."""
    E, G = d - 1, w - 3
    assert E >= G >= 4 and 36 * E > 25 * G
    assert max(v, W, d, w) < K - 2600
    numerator = ep.pc.phi288(E, G, d, w, v, W) * (K + 80) ** 3
    assert 0 < numerator < 288 * ep.BUDGET
    return numerator // 288


def verify(full=False):
    """With full=True also rerun both referenced contact certificates."""
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (K, N, D, GAMMA) == (2**29, 2**30, 2**29 - 1, 186179093)
    assert prior.D == D and prior.A - A == 10000 and ranges.A < A
    assert K > 10000 and 6 * A >= N and 10 * (A - K) >= N and K + 1300 < ep.BUDGET
    if full:
        ranges.verify()
        prior.signed()

    _, W, v, _, _ = ranges.SUPPORT
    costs = {(17, 8): 8 * charge(17, 8, v, W) + 14}
    assert costs[17, 8] == ranges.COST and (8 * v, 8 * W) == (265280, 144184)
    print("ranges", 17, 8, costs[17, 8])
    for (d, w), old_floor in SIGNED.items():
        floor = old_floor - (prior.A - A)
        assert floor > 0
        pairs = set()
        for mu in range(3 * d, min(5 * d, 3 * d + 2 * w) + 1):
            (_, weight, _, _), _, scale = prior.profile(d, w, mu)
            pairs.add((6800000 // scale, weight // scale))
        ((v, W),) = pairs
        assert v <= 3400000 and W <= 1965150
        costs[d, w] = charge(d, w, v, W)
        print("signed", d, w, floor, v, W, costs[d, w])

    m, W, v, _, _ = SUPPORT
    with ranges.wc.parameters(A):
        ranges.wc.support(SUPPORT)
        z, rank, surplus = ranges.wc.p.source(SUPPORT)
    assert (z, rank, surplus) == (
        410234588811042184976017,
        26113052380323436437190613404,
        251516640098323222004762956984348394,
    )
    for (d, w), expected in UNIFORM.items():
        layers = ep.mass(SUPPORT, 1, d, w, 1)[2]
        floor = (surplus - GAMMA * layers) // (m * z)
        assert floor == expected > 0
        costs[d, w] = charge(d, w, v, W)
        print("uniform", d, w, floor, layers, costs[d, w])
    assert set(costs) == {(d, 8) for d in range(17, 22)} | {
        (d, 10) for d in range(8, 12)
    }
    assert max(costs.values()) == costs[20, 8] == COST
    return COST


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--full", action="count", help="Replay inherited probes too"
    )
    full = parser.parse_args().full
    if full and full > 1:
        parser.error("--full may be given at most once")
    verify(bool(full))
