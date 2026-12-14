"""Half-rate residual deletion tests at 722 million agreements. See residual-deletions.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: residual_deletions.py")


from fractions import Fraction
from math import ceil
from unittest.mock import patch

if __package__:
    from . import eliminant_population as ep
    from . import isolated_low, stronger_half
    from . import signed_half as sh
else:
    import eliminant_population as ep
    import isolated_low
    import signed_half as sh
    import stronger_half

A, D, N, G = ep.A, ep.D, ep.N, ep.cp.GAMMA
ORDINARY = (96000, 70700, 129200, 14200, 453000)
HIGH = dict(
    enumerate((59, 57, 55, 53, 51, 49, 47, 44, 41, 38, 35, 30, 25, 19, 11, 5), 4)
)
LOW = dict(enumerate((4, 7, 9, 13, 17, 24, 18, 10), 11))
PLAIN = dict(enumerate((2, 4, 7, 9, 12, 15, 18, 10), 11))
s = sh.s


def signed(d, w, mu):
    """No last-degree facet. Use a grade facet only near the boundary."""
    m = 64000
    if mu is None:
        v = 85000
        W = 38000 + min(8500, round(Fraction(5300 * d, w)))
        C = 5 * v
        mu = 5 * d
    else:
        v = 86000
        W = 39000 + 4000 * d // w
        C = 298000 if w == 11 or (w, d) == (12, 7) else 302000
    full = W, v, W // 4, C
    rest = W - w, v - d, (W - w) // 4, C - mu
    assert C - mu >= 3 * (v - d) and 0 < W <= 46500 and W < v <= 86000
    z, P, U = s.dimensions(*full)
    y, p, u = s.dimensions(*rest)
    base = d * D - w + G
    g = base // A
    seed = y // (z - y)

    def price(offset):
        def cost(alpha, i):
            order = m + offset + (g - i) * alpha
            return N * (s.rank(order, *full) - s.rank(order - i, *rest))

        diff = (cost(seed, g) - cost(seed, g + 1)) // (A * (z - y))
        alpha = seed - max(0, diff)
        b = m + offset + g * alpha
        assert 0 < alpha <= seed and b > (alpha + 1) * (d + w) and b * A < ep.BUDGET
        F = (b * A - alpha * base) * (z - y) - D * (P - p) + U - u + (base - G) * y
        indices = sorted(range(d + w + 1), key=lambda i: abs(i - g))
        margin = F
        for i in indices:
            margin = min(margin, F - cost(alpha, i))
            if margin <= 0:
                break
        return margin // (b * (z - y))

    # A failed candidate can stop early. A positive one checked every contact.
    best = -(10**9)
    for offset in (0, seed, seed // 2, -seed // 2, 3 * seed // 2):
        best = max(best, price(offset))
        if best > 0:
            break
    assert best > 0, (w, d, mu, best)
    return best


def low():
    tests = contacts = 0
    for w, end in reversed(LOW.items()):
        for d in range((w + 3) // 4, end + 1):
            grades = (
                [None]
                if d <= PLAIN[w]
                else range(max(3 * d, 5 * ((w + 3) // 4)), 3 * d + 2 * min(d, w) + 1)
            )
            # A term of degree d has grade 5d minus an even number.
            # Terms of lower degree have grade at most 5d-5.
            grades = [mu for mu in grades if mu != 5 * d - 1]
            floor = min(signed(d, w, mu) for mu in grades)
            tests += len(grades)
            contacts += (d + w + 1) * len(grades)
            print("signed", w, d, len(grades), floor, flush=True)

    assert (tests, contacts) == (663, 20838)
    print("signed profiles and contact checks", tests, contacts)


def high():
    m, W, v, c, C = ORDINARY
    z, p, u = s.dimensions(W, v, c, C)
    S = m * A * z - D * p + u - N * s.rank(m, W, v, c, C)
    assert S > 0
    for w, d in HIGH.items():
        layers = ep.mass(ORDINARY, 1, d, w, 1)[2]
        assert S > G * layers
        print("ordinary", w, d, (S - G * layers) // (m * z), flush=True)


def population():
    assert (A, D, N, G) == (722000000, 2**29 - 1, 2**30, 185129093)
    assert 0 < G < D and max(ORDINARY) < ep.k - 2600 and 96000 * A < ep.BUDGET
    assert HIGH[19] == 5 and max(ep.DEGREES) == 20
    assert all(LOW[w] + 1 == HIGH[w] for w in range(16, 19))
    assert all(PLAIN[w] <= LOW[w] for w in LOW)

    def charge(v, W):
        return max(
            ceil(ep.GRAPH * ep.phi(max(d, w + 1), w, v, W))
            for w, d in ep.DEGREES.items()
        )

    assert charge(86000, 46500) == 565107655898621037598608470888448000
    cuts = charge(129200, 70700)
    assert cuts == 854248302679247313960229538420326400
    used = 6151643327401299997273036815744444725 + cuts
    remaining = ep.BUDGET + 1 - used
    assert remaining == 147089295991878109117588888172736753361
    print("used, remaining, third", used, remaining, (remaining + 2) // 3, flush=True)
    # The refined one-factor bounds here require last degree one.
    extra = {
        (d, w): cost
        for cost, d, w in stronger_half.isolated_charges()
        if (w == 8 and 12 <= d <= 15) or (w == 9 and d in (8, 9))
    }
    least_weight = 20
    least_cubic = 64
    for w in range(4, 16):
        for q in range(1, w // 4 + 1):
            survivors = []
            for d in range((w - q + 2) // 3, HIGH[w]):
                if d <= LOW.get(w, 0):
                    continue
                cost = isolated_low.partitions(d, w, q) * (ep.k + 4) ** 4
                if q == 1 and (d, w) in extra:
                    cost = min(cost, extra[d, w])
                if ceil(cost) >= remaining:
                    survivors.append(d)
            if survivors:
                assert survivors == list(range(survivors[0], HIGH[w]))
                least_weight = min(least_weight, w)
                if q == 3:
                    least_cubic = min(least_cubic, survivors[0])
                print("survivor", w, q, survivors[0], survivors[-1], flush=True)
    assert (least_weight, least_cubic) == (7, 8)
    # A nonempty deletion leaves at least seven weight units unspent.
    prior = 6151643327401299997273036815744444725
    high_prior = 5181988851758978039984195053214857149
    assert high_prior + cuts < prior
    residual = ep.BUDGET + 1 - prior
    assert residual == 147943544294557356431549117711157079761
    partial = max(
        ceil(ep.GRAPH * ep.phi(max(d - 8, j - 11), j - 12, 129200, 70700))
        for j, d in ep.DEGREES.items()
        if j >= 16
    )
    assert partial == 27429312774559197281743734530457600
    one = min((residual + 1) // 2, (ep.BUDGET + 1 - high_prior - partial + 2) // 3)
    assert one == 49628589819141706397185405246385403246
    print("refined remaining and single factor", residual, one)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    population()
    high()
    counter = sh.prices.cached_counter()
    with (
        patch.object(sh.h.tc, "count", counter),
        patch.object(sh.triangular_profiles, "count", counter),
    ):
        low()


if __name__ == "__main__":
    verify()
