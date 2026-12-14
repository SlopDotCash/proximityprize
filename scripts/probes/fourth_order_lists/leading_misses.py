"""Half-rate leading coefficients and missed high sites. See leading-misses.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: leading_misses.py")


from math import ceil

if __package__:
    from . import mixed_contact_defect as defect
else:
    import mixed_contact_defect as defect

A, D, N = defect.A, defect.D, defect.N
ap, ep = defect.ap, defect.ep
W, V = defect.W, defect.V
OFFSETS = (583373068, 444752331, 306137792)
UPPER = (387336156, 387336156, 129581752)


def prices():
    """Bound r-Jx using r<=A, for two further pairs of orders."""
    debt, gain, miss = defect.costs()
    z, total, weight = 62975692107264, 507309354616255016, 276244281572132112

    def rank(m):
        result = ep.hl.rank(m, W, V, 0)[2]
        assert result == ep.hl.rank(m, W, V, 0, k=100003)[2]
        return result

    for j, lo, hi, upper in ((1, 6022, 10166, UPPER[0]), (2, 9064, 10790, UPPER[2])):
        low, high = rank(lo), rank(hi)
        a = (hi - lo) * z - (high - low)
        b = high - low
        c = D * total - weight + N * low - lo * A * z
        assert 0 < j * a < b and c > 0
        assert ((b - j * a) * A + j * c) // b == upper
        print("miss price, orders, gain, miss, debt, upper", j, lo, hi, a, b, c, upper)
    for q, e in enumerate(defect.EXCESS, 1):
        assert ceil(ap.layer(ap.Q, q, 4 * q, q, (38 * q, 7))) == e
        lower = q * (D - 4) + e - (q - 1) * A
        assert lower == OFFSETS[q - 1] > UPPER[q - 1]
        print("last degree, forced offset and deficit", q, lower, lower - UPPER[q - 1])
    return debt, gain, miss


def height(debt, gain, miss):
    """If sigma+v <= 14, every missed high site supplies one root."""

    def update(e):
        a = 3 * (D - 4) + e - 2 * A
        x = -(-(a * gain - debt) // (miss - gain))
        delta = 15 * (D - 4) + 4 * e + 5 * x
        assert x > 0
        return x, a + 2 * x, delta

    e0 = defect.EXCESS[2]
    assert update(e0) == (177735723, 661609238, 9499842504)
    assert 10 * (update(e0)[2] + 12 + e0 - 1) >= 179 * D
    for v in range(6):
        d, w = 16 - v, 12 + v
        first = (179, 10) if v == 0 else (17, 1)
        e = ceil(ap.layer(ap.Q, d, w, 3, first))
        x, h, delta = update(e)
        assert delta + w + e - 1 >= 18 * D
        second = ceil(ap.layer(ap.W if v == 5 else ap.Q, d, w, 3, (18, 1)))
        print("weight, first excess, next excess", w, e, second)
        if v == 5:
            assert second == 185455316 > ap.GAMMA
        else:
            assert second >= 142420858
            x, h, delta = update(second)
            assert delta >= 9527404462 and x >= 180931485
            print("misses, high, discounted degree", x, h, delta)


def product():
    """Independent small cofactor used in the residual-deletions schedule."""
    hl = ep.hl
    spec = hl.M, hl.W, hl.V, hl.C, hl.H
    assert spec == (2480, 1843, 3317, 401, 11681)
    ep.cp.verify()
    for q in (1, 2, 3):
        for w in (4 * q, 4 * q + 1):
            shifted = ep.mass(spec, 1, (w + 3) // 4, w, q)[2]
            excess = -(-ep.cp.SURPLUS // shifted)
            lower = q * (D - 4) + excess - (q - 1) * A
            assert lower > UPPER[q - 1]
            print(
                "last degree, weight, shifted, excess, offset",
                q,
                w,
                shifted,
                excess,
                lower,
            )
    aux = hl.V + 64 + V, hl.W + 20 + W
    assert aux == (16851, 7813)
    assert aux[0] <= 129200 and aux[1] <= 70700
    cost = max(
        ceil(ep.GRAPH * ep.phi(max(d, j + 1), j, *aux)) for j, d in ep.DEGREES.items()
    )
    assert cost == 102596948267690342251515411155869696
    print("extra deletion caps and standalone charge", aux, cost)


def boundaries():
    """At the first degree without exclusion, failure requires a pure ordinate term."""
    for q, j in ((1, 1), (2, 1), (3, 2)):
        minimum = 5 * q - 2 * (j - 1)
        for w in range(4 * q, 18):
            v = w - 4 * q
            d = minimum + q - v
            if d < q:
                continue
            possible = [
                (t, k, u)
                for t in range(q, d + 1)
                for k in range(v + 1)
                for u in range(j)
                if t - q - k + v + 2 * u >= 5 * q
            ]
            assert possible == [(d, 0, j - 1)]
    # Count the newly excluded triples in the earlier residual table.
    count = 0
    for q, low, w0 in ((2, (9, 6, 6, 5, 8, 10, 14, 18), 8), (3, (8, 10, 14, 18), 12)):
        for w, d in enumerate(low, w0):
            start = max(d, (12 if q == 2 else 16) - (w - 4 * q))
            count += start - d
            print("new lower endpoint", q, w, start)
    assert count == 29


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, A, D, V, W) == (2**30, 722000000, 2**29 - 1, 13470, 5950)
    height(*prices())
    boundaries()
    product()
    defect.population()


if __name__ == "__main__":
    verify()
