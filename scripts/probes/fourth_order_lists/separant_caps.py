"""Regenerate two list bounds using the regular quadratic separant graph.

Run python3 -B separant_caps.py with assertions enabled. Each JSON line
includes all interpolation tests, the maximizing cell and an adjacent
agreement control. All ranks are recomputed on the specified supports.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: separant_caps.py")


import json
from fractions import Fraction
from functools import cache
from math import ceil, comb

if __package__:
    from . import tangent_caps as tangent
else:
    import tangent_caps as tangent

ci, tc, N = tangent.ci, tangent.tc, tangent.N

# Rate denominator, A, primary (m,W,v,c,ell,b), early (m,W,c),
# transition (h,s,t), late (m,W,c), and degree caps starting at weight 4q.
PROFILES = (
    (
        8,
        312360050,
        (2352, 2799, 5399, 442, 47, 51),
        (11035, 13030, 1827),
        (6, 65, 18),
        (66000, 78200, 10700),
        ((45, 43, 42, 39, 35, 25, 18, 14, 11, 10), (33, 19, 12, 9, 8, 7), ()),
    ),
    (
        16,
        205994970,
        (1962, 2813, 5921, 414, 39, 58),
        (10805, 15441, 2135),
        (6, 90, 24),
        (64800, 92700, 12900),
        (
            (60, 58, 56, 53, 50, 47, 43, 31, 24, 19, 16, 12),
            (45, 40, 34, 26, 19, 14, 11, 9),
            (11, 6, 5),
        ),
    ),
)


def separant(d, w):
    """The hypersurface term plus the leading graph-relation difference."""
    E, G = d - 1, w - 3
    return ci.first(4, E, G, d, w) + ci.second(4, E, G, d, w, E, G - 1)


@cache
def multiplier(A, k, d, w, q):
    """Maximum over the irreducible case and all feasible factor splits."""
    assert 1 <= q <= 3 and 4 * q <= w <= 4 * d
    if q == 1:
        return ci.linear(A, d, w)

    # The c5 construction uses the same degree formula at last degree 3.
    proper = ci.quadratic(d, w)
    if q == 2:
        proper = min(proper, separant(d, w))
    # Clear denominators only where the leading coefficient is nonzero.
    # Its zero locus costs an additional proper section of filtration level 1.
    # volume(3,E+1,G+3) gives V_3(E,G). For cubics allow one extra
    # total degree per level, so B^r times the r-th space fits as well.
    E = max(1, d - q + int(q == 3))
    G = w - 4 * q + 1
    invariant = q * ci.fi.volume(3, E + 1, G + 3) + Fraction(A, k * N) * proper
    bound = max(Fraction(A, N) * proper, invariant)
    # Every reducible product of last degree 2 or 3 has a linear factor.
    for u in range(4, w - 4 * (q - 1) + 1):
        for j in range((u + 3) // 4, d - (w - u + 3) // 4 + 1):
            bound = max(
                bound, multiplier(A, k, j, u, 1) + multiplier(A, k, d - j, w - u, q - 1)
            )
    return bound


def deletion(s, t, v, W):
    """Enlarge s into the nonnegative chamber, then take the cheaper bound."""
    if t < 4:
        return Fraction(0)
    s = max(s, t)
    E, G = s - 1, t - 3
    assert E >= G >= 1
    level = max(Fraction(s, E), Fraction(t + 1, G))
    cylinder = 4 * level * ci.second(4, E, G, s, t, v, W)
    assert cylinder >= 0
    return min(ci.deletion(s, t, v, W), cylinder)


def boundaries(den, caps, A, D):
    gamma = A - D + 4
    # The first omitted cubic weight also covers q>=4.
    assert len(caps) == 3 and 12 + len(caps[2]) <= 16
    for q, limits in enumerate(caps, 1):
        for w, top in enumerate((*limits, 0), 4 * q):
            d = max(top + 1, (w + 3) // 4)
            cut = (d, w, q)
            if den == 8 and cut == (13, 10, 2):
                u = 5_000_000
                assert 0 < u < gamma
                yield cut, "low-contact", gamma - u, 0
                yield (
                    cut,
                    "high-degree",
                    gamma,
                    D - 4 + 4 * (A - u) + 5 * max(0, D - 4 - u),
                )
            else:
                yield cut, "ordinary", gamma, 0


def late_phase(den, A, D, large, caps):
    board, audit = tangent.auxiliary(large, A, D)
    tests = [
        tangent.test(board, A, D, audit["surplus"], *case)
        for case in boundaries(den, caps, A, D)
    ]
    critical = min(tests, key=lambda row: row["margin"])
    assert critical["margin"] > 0 and len(tests) == (20 if den == 8 else 26)
    audit.update(tests=tests, critical=critical)
    if den == 16:
        assert board.m * (A - 1) // D == board.v and critical["branch"] == "ordinary"
        previous = tangent.test(
            board,
            A - 1,
            D,
            audit["surplus"] - board.m * audit["jets"],
            critical["cut"],
            "ordinary",
            A - 1 - D + 4,
        )
        assert previous["margin"] <= 0
        audit["previous"] = previous
    return audit


def products(caps):
    yield 0, 0, 0
    for q, limits in enumerate(caps, 1):
        for w, top in enumerate(limits, 4 * q):
            assert 4 * top >= w
            for d in range((w + 3) // 4, top + 1):
                yield d, w, q


def charges(den, A, first, early, late, phase, caps):
    k = N // den
    B = Fraction(k * N, A)
    h, s, t = phase
    d0, w0, q0 = first["degree_caps"]
    _, W, v, _ = first["support"]
    _, We, ve, _ = early["support"]
    _, Wl, vl, _ = late["support"]
    assert 2 * (Wl + t) + vl + s + 1 < tc.BUDGET
    args = (den, A, W, v, first["ell"], first["power"])
    off = tc.cross_order.charge(*args, 0, 0) / 2
    assert tc.cross_order.fourth.cost(*args, pinned=True)[0] <= off
    maximum = Fraction(0)
    for cells, (d, w, q) in enumerate(products(caps), 1):
        assert d <= s <= d0 and w <= t <= w0 and q <= q0
        early_cost = deletion(d0 - d, w0 - w, ve, We) * B**3 / (h + 1)
        late_cost = deletion(s - d, t - w, vl + s, Wl + t) * B**3
        factor = multiplier(A, k, d, w, q) if q else Fraction(0)
        total = off + early_cost + late_cost + factor * B**4
        if total > maximum:
            maximum = total
            active = {
                "degrees": (d, w, q),
                "multiplier": str(factor),
                "off": str(off),
                "early": str(early_cost),
                "late": str(late_cost),
                "terminal": str(factor * B**4),
            }
    assert cells == (344 if den == 8 else 643) and ceil(maximum) < tc.BUDGET
    return {
        "cells": cells,
        "active": active,
        "total": str(maximum),
        "ceiling": ceil(maximum),
        "slack": tc.BUDGET - ceil(maximum),
    }


def certify(den, A, primary, small, phase, large, caps):
    if not __debug__:
        raise RuntimeError("Certificate checks require assertions")
    k = N // den
    D = k - 1
    assert N % den == 0 and 6 <= k < A < N
    first = tangent.primary_source(primary, A, D)
    assert (k + 1) * 3 * (first["degree_caps"][0] + 1) < tc.BUDGET
    if den == 8:
        previous = first["contact"] - primary[0] + first["ell"] - 1
        assert previous < 0
        first["previous_contact"] = previous
    early = tangent.early_phase(small, phase, first, A, D)
    late = late_phase(den, A, D, large, caps)
    return {
        "rate": den,
        "A": A,
        "first_failure_at_least": N - A + 1,
        "primary": first,
        "transition": phase[1:],
        "early": early,
        "late": late,
        "caps": caps,
        "budget": tc.BUDGET,
        "charges": charges(den, A, first, early, late, phase, caps),
    }


def check_graph():
    """Check the graph Hilbert bound by fourth differences at period twelve."""
    pairs = {
        (d, w) for profile in PROFILES for d, w, q in products(profile[-1]) if q == 2
    }
    # Weights 1 through 4 have lcm 12. The last-coordinate cap below
    # is deliberately loose so that the ordinary two-cap count is used.
    limit = 9 * 12 * max(w - 3 for d, w in pairs)
    board = tangent.cr.tq.Board(1, limit, limit, limit)

    def count(a, b):
        return 0 if min(a, b) < 0 else board.count(a, b, limit)

    for d, w in sorted(pairs):
        E, G = d - 1, w - 3
        accumulated = 0
        samples = []
        for i in range(9 * 12 + 1):
            a, b = i * E, i * G
            h = count(a, b) - count(a - d, b - w)
            if i >= 4 * 12 and i % 12 == 0:
                samples.append(h + accumulated)
            # Subtract only the chosen multiples with leading coefficient S.
            a, b = a - E, b - G + 1
            accumulated += h - (count(a, b) - count(a - d, b - w))
        for shift in (0, 1):
            delta = sum((-1) ** j * comb(4, j) * samples[shift + j] for j in range(5))
            assert Fraction(delta, 12**4) == separant(d, w), (d, w)
    return len(pairs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Certificate checks require assertions")
    check_graph()
    for profile in PROFILES:
        print(json.dumps(certify(*profile)), flush=True)
