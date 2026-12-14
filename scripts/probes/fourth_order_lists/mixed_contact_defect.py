"""Two site orders and the exact integer loss in mixed-contact-defect.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: mixed_contact_defect.py")


from math import ceil
from types import SimpleNamespace

if __package__:
    from . import active_products as ap
else:
    import active_products as ap

A, D, N, hl, ep = ap.A, ap.D, ap.N, ap.hl, ap.ep
V, W = 13470, 5950
LOW, HIGH = 8938, 10672
EXCESS = (46502161, 93010517, 139525071)


def costs():
    profile = SimpleNamespace(W=W, v=V, c=0)
    z, total, weight = hl.dimensions(profile)
    assert (z, total, weight) == (
        62975692107264,
        507309354616255016,
        276244281572132112,
    )

    def rank(m):
        val = hl.rank(m, W, V, 0)[2]
        assert val == hl.rank(m, W, V, 0, k=100003)[2]
        return val

    low, high = rank(LOW), rank(HIGH)
    assert (low, high) == (129909300756084106, 201533503365613019)
    debt = D * total - weight + N * low - LOW * A * z
    miss = high - low
    gain = z * (HIGH - LOW) - miss
    assert (debt, gain, miss) == (
        5451681212297025045956808,
        37575647504466863,
        71624202609528913,
    )
    assert 0 < gain < miss < 2 * gain
    return debt, gain, miss


def height():
    debt, gain, miss = costs()
    for q, E in enumerate(EXCESS, 1):
        assert E == ceil(ap.layer(ap.Q, q, 4 * q, q, (38 * q, 7)))
        a = q * (D - 4) + E - (q - 1) * A
        price = 2 if q == 3 else 1
        worst = (A - a) // price if gain * price < miss else 0
        margin = gain * (a + price * worst) - debt - miss * worst
        assert margin > 0
        print(
            "last degree, miss cost, forced offset, least margin", q, price, a, margin
        )

    # A surviving cubic with M=13 or 14 has one root at every high miss.
    prev = 0
    for E, slope, target in (
        (139525071, (179, 10), 9499842504),
        (142288573, (18, 1), 9526145382),
        (142420858, None, 9527404462),
    ):
        if prev:
            assert E == ceil(ap.layer(ap.Q, 16, 12, 3, prev))
        a = 3 * (D - 4) + E - 2 * A
        x = -(-(a * gain - debt) // (miss - gain))
        assert (x - 1) * (miss - gain) < a * gain - debt <= x * (miss - gain)
        lower = 15 * (D - 4) + 4 * E + 5 * x
        assert lower == target
        print("E, high misses, high sites, height", E, x, a + 2 * x, lower)
        if slope:
            num, den = slope
            assert den * (lower + E - 1 + 12) >= num * D
        prev = slope
    assert (x, a + 2 * x) == (180931485, 670896549)
    assert 17 * D - 12 + a + 2 * x == 9797702024
    assert lower < 18 * D - 12 == 9663676386


def population():
    # The upper bound may charge a different order-three polynomial per factor.
    caps = ap.ROOT[1] + 5 * 56 + V, ap.ROOT[0] + 5 * 18 + W
    assert caps == (336508, 186088)
    assert all(a <= b for a, b in zip(caps, ep.E_CAPS[1]))
    base = ep.pc.vol(4, ep.X, ep.Y) * ep.K2
    totals = []
    for w in range(4, 60):
        outside = base + ep.reduced(ep.Y - ep.ELL * w)[0]
        outside += ep.lead(129, w) + ep.phi(129, w, ep.X + 129, ep.Y + w) * (
            ep.GRAPH + ep.K2
        )
        for j, d in ep.DEGREES.items():
            if j == w or j <= w - 4:
                total = outside + ep.phi(max(d, j + 1), j, *caps) * ep.GRAPH
                totals.append((ceil(total), w, j))
    discarded, w, j = max(totals)
    left = ep.BUDGET + 1 - discarded
    assert (discarded, w, j) == (6480995765648818804262219516799435850, 59, 20)
    assert (left + 2) // 3 == 49204730618769945874853311670034029546
    assert 20 * discarded < ep.BUDGET
    print(
        "discarded, weights, left, one factor", discarded, w, j, left, (left + 2) // 3
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    height()
    population()
