#!/usr/bin/env python3
"""Regular MCA pricing with simultaneous Taylor base conditions (#4782).

The written geometric input is mca-taylor-base-loci.md. This program checks
volume arithmetic and reruns the cited profiles, preserving their routing.
Run with assertions enabled because the eighth-rate dependency uses them.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import ceil

import probe_pp26_eighth as eight
import probe_sixteenth_scaled_windows as scaled


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def polynomial(h, v, w, *last):
    """216 times the normalized five-volume."""
    out = (360 * (2*h*v - v*v) * w**3 - 330*h*w**4 + 85*w**5)
    if last:
        (third,) = last
        out -= polynomial(h-third, v-third, w-3*third)
    return out


def population(h, v, w, *last):
    """Sum actual integer layers. Sum the first-jet exponent algebraically."""
    limit = last[0] if last else w // 3
    require(h >= v >= w >= 3*limit >= 0, (h, v, w, last))
    twice = 0
    for third in range(limit + 1):
        for j in range((w-3*third)//2 + 1):
            m = w - 3*third - 2*j
            a, b = v-j-third+1, 2*h+2-v-third-j
            twice += (m+1)*a*b - (a+b)*m*(m+1)//2 + m*(m+1)*(2*m+1)//6
    require(twice % 2 == 0, "parity")
    return twice // 2


def data(h, d, w, a):
    g, s = (h, d, w), (h-1, d-1, w-3)
    r, e = (h, d, w+1), (h-1, d-1, w-2)
    if a == 1 and w >= 6:
        g, s, r, e = g+(1,), s+(0,), r+(2,), e+(1,)
    for v in (g, s, r, e):
        require(v[0] > v[1] >= v[2] >= 3*sum(v[3:]), v)
    require(all(x <= 2*y for x, y in zip(r, e, strict=True)), (g, e))
    return g, s, r, e


def exact(h, d, w, a, multiplier=0, offset=0):
    """Inclusion-exclusion on the polynomial, or on literal covered counts."""
    g, s, r, e = data(h, d, w, a)

    def mixed(*args):
        result = 0
        for bits in product(range(2), repeat=5):
            v = [sum(x*b for x, b in zip(xs, bits, strict=True)) + offset*y
                 for xs, y in zip(zip(*args, strict=True), e, strict=True)]
            result += (-1)**(5-sum(bits)) * (
                population(*(x*multiplier for x in v)) if multiplier else polynomial(*v)
            )
        return Q(result, multiplier**5 if multiplier else 216*120)

    t = mixed(g, e, e, e, e)
    j = mixed(g, s, r, e, e)
    if a == 2:
        t += mixed(g, s, e, e, e)
        j *= 2
    return t, j


@cache
def coefficient_pair(d, w, a):
    # At most one H coordinate appears in every term of the five-volume.
    x = exact(d+1, d, w, a)
    y = exact(d+2, d, w, a)
    return x, tuple(v-u for u, v in zip(x, y, strict=True))


def proposed(k, hits, h, d, w, a, old):
    if not (a in (1, 2) and (6 <= w <= 8 or (a == 1 and w in (5, 9))) and h > d > w):
        return old
    q = (k-a-1+2)//3
    if k < 4 or (a == 2 and d < w+2):
        return old
    if (k+2-q)*(h-1) < 2**30-hits+1:
        return old
    x, dx = coefficient_pair(d, w, a)
    t, j = (u+(h-d-1)*v for u, v in zip(x, dx, strict=True))
    require(t > 0 and 0 < j < 6*t, (h, d, w, a, t, j))
    return ceil((k+2)**4*t - (k-a-1)**4*j/6)


def controls():
    rows = (
        (274, 9, 6, 1, 27, Q(3573025, 8), Q(4386521, 8),
         115282718335872448338277821101482534223),
        (458, 20, 7, 2, 26, Q(524715875, 72), Q(250680410, 27),
         116427353016181800195975831607471290029),
        (456, 20, 7, 2, 26, Q(522365035, 72), Q(249557324, 27),
         115905731404308491931513742811125910829),
    )
    for h, d, w, a, exponent, t, j, price in rows:
        shape = (h, d, w, a)
        require(exact(*shape) == (t, j), shape)
        for offset in (0, 1):
            require(exact(*shape, 2 if a == 1 else 6, offset) == (t, j), shape)
        require(proposed(2**exponent, 0, *shape, 0) == price, shape)
        print("mixed volumes, lattice differences and charge", shape, t, j, price)
    for w, a in product(range(6, 9), (1, 2)):
        require(exact(19, 13, w, a) == exact(19, 13, w, a, 2 if a == 1 else 6), (w, a))
    for w, scale in ((5, 6), (9, 2)):
        require(exact(539, 17, w, 1) == exact(539, 17, w, 1, scale), w)
    require(proposed(2**26, 0, 13, 13, 7, 2, 100) == 100, "strict chamber")


def eighth():
    # Recheck every old decision, then replace the terminal term on direct
    # routes. The surviving composite maximum includes every other route.
    e = eight
    e.controls()
    tests, caps = e.uniform()
    rows = e.profiles()
    fees = []
    checks = 0
    for name, row in rows.items():
        for z in ((2, 3) if row[:2] == (6, 1) else (None,)):
            count, _, price = e.signed(name, row, z)
            checks += count
            fees.append(price)
    require(checks == 15296, checks)
    counts, _ = e.coverage(rows, tests, caps, fees)
    largest = (0,)
    direct = changes = 0
    for w in range(3, 8):
        for a in range(1, w//3+1):
            for d in range((w+2)//3, 33):
                for h in range(d, 561):
                    total = e.direct_total(h, d, w, a)
                    if total > e.B:
                        continue
                    direct += 1
                    pre = e.prefix((h, d, w))
                    cost = proposed(e.k, e.A, h, d, w, a, total-pre)
                    changes += pre + cost < total
                    largest = max(largest, (min(total, pre+cost), h, d, w, a))
    require(direct == counts[0] and largest[0] <= e.B, (direct, largest))
    trial = e.prefix((274, 9, 6)) + proposed(e.k, e.A, 274, 9, 6, 1, 0)
    require(trial < e.B < e.direct_total(274, 9, 6, 1), trial)
    fallback = e.prefix((0, 0, 0)) + max(
        *fees,
        *(e.c.mixed(e.k, e.A, (560, 32, w), u)
          for w, u in zip((7, 5), caps[-2:], strict=True)),
        *(e.c.hc.direct5(e.k, e.A, *box) for box in e.prior.old.boxes + [(282, 15)]),
    )
    # The pair alternative is unchanged. Recompute the two-dimensional
    # prefix maximum, checking all possible shared heights and degrees.
    def small(h, d, w):
        return e.ac.cost(e.k, e.A, h, d, w) if 1 <= d <= h else 0
    low = {}
    for h in range(561):
        for d in range(33):
            low[h, d] = max(low.get((h-1, d), 0), low.get((h, d-1), 0), small(h, d, 3))
    pair = e.prefix((0, 0, 0)) + max(
        2*low[560, 32],
        max(small(h, d, 4)+low[560-h, 32-d] for d in range(2, 33) for h in range(d, 561))
    )
    require(max(fallback, pair, largest[0]) <= e.B, "eighth complete bill")
    print("eighth non-direct envelope", fallback, "pair", pair)
    print("eighth direct", direct, "improved", changes, "peak", largest)
    print("former E1 boundary direct alternative", trial)


def sixteenth():
    c = scaled.c
    scaled.configure(213600000)
    c.controls()  # includes the contact-eight negative control
    c.signed_intervals()
    caps = c.check_uniform()
    rows = {row[0]: row for row in c.UNIFORM}
    require(all(x >= y for x, y in zip(caps["early"], caps["early_height"], strict=True)),
            "early envelope")
    require(rows["early_height"][-1] + rows["early"][-1] == c.trans(2200, 85, 24),
            "early transition")
    require(rows["early_height"][-1][0][0] > c.g2[0], "early height vs terminal")
    c.finish(caps, direct_bound=proposed)
    for body in c.COUNT_CASES:
        require(c.count(*body) == c.alternative_population(*body), body)
    print("independent counts", len(c.POPULATION_CASES), len(c.COUNT_CASES))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O for the eighth-rate checks")
    controls()
    eighth()
    sixteenth()
