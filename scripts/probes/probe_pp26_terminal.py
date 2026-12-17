"""Last-slot terminal counts at eighth and sixteenth rates; see pp26-terminal.md.

Exact arithmetic only. Imports prior interpolation certificates read-only.
This verifies a written population bound, not an end-to-end Lean theorem.
"""

import argparse
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import ceil, factorial
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent / "fourth_order_lists"))
import hermite_eighth as prior
import retained_sixteenth as retained

N, K, D, A = prior.N, prior.K, prior.D, prior.A
OLD_CAP = 151619384321865149402462770534465543340
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = BLS // 2**128
ORIGINAL = prior.graph.terminal


@cache
def graph_data(d, w, q):
    assert 2 <= q <= 4 and w >= 4 * q + 4 and d >= w + 3
    E = d - 1, w - 3, q
    P = [(d - i, w - 4 * i, q - i) for i in range(q + 1)]
    R = d, w + 1, q + 1
    Z = d, w + 2, q + 2
    rows = [P[: j + 1] + [E] * (4 - j) for j in range(q)]
    base = [P[0], P[1], R, E, tuple(2 * x for x in E)]
    assert tuple(a + b for a, b in zip(P[2], Z)) == base[-1]
    T = sum(retained.mixed(row) / factorial(j) for j, row in enumerate(rows))
    J = retained.mixed(base)
    charge = T * (K + 1000) ** 4 - J * (K + 396) ** 4 / 6
    assert T > 0 and J > 0 and 0 < charge < 10**44
    assert 604 * (d - 1) >= 2401
    return charge, T, J


@cache
def terminal(d, w, q):
    old = ORIGINAL(d, w, q)
    if 2 <= q <= 4 and w >= 4 * q + 4:
        return min(old, graph_data(max(d, w + 3), w, q)[0])
    return old


# The accounting is the Hermite certificate's conditioned population argument.
# Only the terminal irreducible prices and their partition maximum change.
st, dc, pc, graph = prior.st, prior.dc, prior.pc, prior.graph
PRIMARY, ELL = prior.PRIMARY, prior.ELL
EARLY, MIDDLE, PROFILES, V = prior.EARLY, prior.MIDDLE, prior.PROFILES, prior.V


def population(cells):
    _, W, v, _ = PRIMARY
    d0, w0 = v // ELL, W // ELL
    b = F(K * N, A)
    k2 = 1 + 2 * b + 4 * b * b
    factor = 4 * dc.L3**3

    @cache
    def top(d, w):
        assert 24 * d >= 25 * (w + 1)
        phi = F(pc.phi288(d, w + 1, d, w, d, w), 288)
        return (pc.vol(3, d, w + 1) + phi) * (factor + k2) + pc.vol(2, d, w + 1) * k2

    @cache
    def deletion(d, w, board):
        if w < 4:
            return 0
        return factor * pc.ci.second(4, max(d, w + 1), w + 1, max(d, w + 1), w, board[2], board[1])

    fixed = pc.vol(4, v, W) * k2 + top(d0, w0)

    def prior(d, w):
        return (
            fixed
            + top(2 * v // ELL - 2 * d, 2 * W // ELL - 2 * w)
            + deletion(d0 - d, w0 - w, EARLY)
            + deletion(84 - d, 24 - w, MIDDLE)
        )

    def conditioned(d, w):
        # t and u are the actual initial and post-Early weights.
        checks = pc.guards(v, W, ELL, d, range(w, 90))
        prices = []
        for t in range(w, w0 + 1):
            x, y = v - ELL * d, W - ELL * min(t, 89)
            assert x >= y >= 4 * ELL
            outside = pc.vol(4, x, y) * k2 + top(2 * x // ELL, 2 * y // ELL) + top(d0, t)
            for u in range(w, min(t, 24) + 1):
                if 0 < t - u < 4 or 0 < u - w < 4:
                    continue
                prices.append(
                    outside + deletion(d0 - d, t - u, EARLY) + deletion(84 - d, u - w, MIDDLE)
                )
        assert (len(prices), checks) == ((348, 233548) if w == 17 else (207, 221200))
        assert max(prices) == prices[0] < prior(d, w)
        return max(prices)

    totals = []
    conservative = []
    for d, w, q in cells:
        cell = d, w, q
        if cell in PROFILES:
            terminal = st.split(*cell)
            aux = factor * pc.ci.second(4, max(d, w + 1), w + 1, d, w, V, 9900000)
            totals.append((ceil(prior(0, 0) + aux), (0, 0, 0)))
            conservative.append(totals[-1])
            print("split, deleted", cell, ceil(prior(d, w) + terminal), totals[-1][0])
        elif q == 5:
            terminal = 5 * d**5 * dc.old.L4**4
            assert d <= 8 and st.split(*cell) <= terminal
        else:
            terminal = graph.partition(*cell) if q else 0
        conservative.append((ceil(prior(d, w) + terminal), cell))
        cost = conditioned(d, w) if cell in {(33, 17, 3), (23, 19, 3)} else prior(d, w)
        totals.append((ceil(cost + terminal), cell))
    print("conservative maximum", max(conservative), flush=True)
    for q in range(6):
        print("maximum", q, max(pair for pair in totals if pair[1][2] == q))
    price, worst = max(totals)
    assert price < OLD_CAP < dc.budget
    print("maximum, gain", (price, worst), OLD_CAP - price, flush=True)
    return price, worst


def det3(rows):
    return sum(
        rows[0][i]
        * (
            rows[1][(i + 1) % 3] * rows[2][(i + 2) % 3]
            - rows[1][(i + 2) % 3] * rows[2][(i + 1) % 3]
        )
        for i in range(3)
    )


def boundary_checks():
    # Cap homogenization: (total degree, derivative weight, last degree).
    columns = {
        "a": (1, 0, 0),
        "b": (0, 1, 0),
        "c": (0, 0, 1),
        "0": (1, 0, 0),
        "1": (1, 1, 0),
        "2": (1, 2, 0),
        "3": (1, 3, 0),
        "4": (1, 4, 1),
    }
    groups = [set("a0"), set("b123"), set("c4")]
    checked = 0
    for q in (2, 3, 4):
        for offset in (4, 5, 6):
            w = 4 * q + offset
            d = w + 3
            caps = {
                "H": (d, w, q),
                "S": (d - 1, w - 4, q - 1),
                "B": (d - 2, w - 8, q - 2),
                "R": (d, w + 1, q + 1),
                "E": (d - 1, w - 3, q),
                "Z": (d, w + 2, q + 2),
            }
            for bits in product((0, 1), repeat=8):
                labels = [x for x, bit in zip(columns, bits) if bit]
                if not all(set(labels) & group for group in groups):
                    continue
                available = set()
                for basis in combinations(labels, 3):
                    rows = [columns[x] for x in basis]
                    det = det3(rows)
                    if not det:
                        continue
                    for name, degree in caps.items():
                        coords = [
                            F(det3(rows[:i] + [degree] + rows[i + 1 :]), det) for i in range(3)
                        ]
                        if min(coords) >= 0:
                            assert all((12 * x).denominator == 1 for x in coords)
                            available.add(name)
                assert set("HSBRE") <= available
                assert ("Z" in available) == ("c" in labels or offset >= 6)
                # Missing Z forces U=W1=0. H,S,R,U,W1 are independent
                # values; five conditions exclude every proper stratum.
                assert len(labels) == 8 or len(labels) - 5 < 3
                checked += 1
    print("boundary supports", checked, flush=True)
    return checked


def lattice_checks():
    # Independent dynamic-programming count on the twelfth-power cover.
    cases = [
        (15, 12, 2),
        (16, 13, 2),
        (19, 16, 3),
        (20, 17, 3),
        (23, 20, 4),
        (24, 21, 4),
        (33, 17, 3),
        (34, 17, 3),
        (49, 16, 2),
        (23, 19, 3),
        (60, 27, 3),
    ]
    checks = 0
    for d, w, q in cases:
        E = d - 1, w - 3, q
        P = [(d - j, w - 4 * j, q - j) for j in range(q + 1)]
        rows = [P[: j + 1] + [E] * (4 - j) for j in range(q)]
        rows.append([P[0], P[1], (d, w + 1, q + 1), E, tuple(2 * x for x in E)])
        size = 37 * 12 * E[1]
        counts = [1] + [0] * size
        lengths = [0] * (size + 1)
        for step, mark in ((1, 1), (2, 1), (3, 1), (1, 0)):
            for j in range(step, size + 1):
                counts[j] += counts[j - step]
                lengths[j] += lengths[j - step] + mark * counts[j - step]

        def lattice(t, w, c):
            assert t > w > 4 * c > 0
            return sum((t - r + 1) * counts[w - 4 * r] - lengths[w - 4 * r] for r in range(c + 1))

        for row in rows:
            for level in (31, 37):
                got = 0
                for bits in product((0, 1), repeat=5):
                    cap = [
                        12 * (level * v - sum(b * x for b, x in zip(bits, col)))
                        for v, col in zip(E, zip(*row))
                    ]
                    got += (-1) ** sum(bits) * lattice(*cap)
                assert got == 12**5 * retained.mixed(row), (d, w, q, row, level)
                checks += 1
    print("independent covered fifth differences", checks, flush=True)
    return checks


import tilted_sixteenth as six

SIX_ORIGINAL = six.hs.dual.f.graph
SIX_OLD_CAP = 152564672333019070050966642745929552394
EIGHTH_CAP = 151277744013496098972999561352552196899
SIXTEENTH_CAP = 152518472111765061025838665423925648400


@cache
def six_graph(d, w, q):
    value = SIX_ORIGINAL(d, w, q)
    if 2 <= q <= 4 and w >= 4 * q + 4:
        _, T, J = graph_data(max(d, w + 3), w, q)
        value = min(value, T * (six.K + 1300) ** 4 - J * (six.K + 600) ** 4 / 6)
    assert 0 < value < 10**44
    return value


def six_population(cells):
    dual = six.hs.dual
    f = dual.f
    with (
        patch.object(dual.old, "MIDDLE", dual.MIDDLE),
        patch.object(dual.old, "LATE", dual.LATE[:4]),
    ):
        outside = dual.old.costs(six.A)
    extra = {t for t in cells if any(dual.above(t, r) for r in f.CUTS)}
    assert len(extra) == 22 and set(dual.SHIFTS) <= extra
    results = []
    for t in cells:
        d, w, q = t
        if t in extra:
            cost = dual.split(*t)
            if t in dual.SHIFTS:
                assert d >= w >= 4 * q
                level = max(ceil(F(dual.V, d - 1)), ceil(F(29740000, w - 3)))
                assert 2 <= level < six.K - 2600
                charge = level * f.ladder.ladder(d, w, q) * f.L3**3
                results.append((sum(outside(0, 0)) + charge, (0, 0, 0)))
            else:
                cost = max(cost, dual.retained_graph(*t))
        else:
            cost = F(f.partitions(*t), f.SCALE) if q else 0
        parts = (*outside(d, w), cost)
        assert min(parts) >= 0 and max(parts) < 10**44
        results.append((sum(parts), t))
    maxima = []
    for q in range(8):
        charge, cell = max(pair for pair in results if pair[1][2] == q)
        maxima.append((ceil(charge), cell))
        print("sixteenth maximum", q, maxima[-1], flush=True)
    cap, cell = max(maxima)
    assert (cap, cell) == (SIXTEENTH_CAP, (51, 28, 5))
    assert cap < SIX_OLD_CAP < BUDGET
    print("sixteenth gain", SIX_OLD_CAP - cap, "field cutoff", cap * 2**128, flush=True)
    return cap


def sixteenth(full=True):
    hs = six.hs
    dual = hs.dual
    with patch.multiple(hs, A=six.A, GAMMA=six.GAMMA):
        hs.primary()
        cells = hs.deletions()
    assert len(cells) == 9516
    with (
        patch.object(dual.f, "graph", six_graph),
        patch.multiple(dual, A=six.A, LATE=hs.LATE, V=hs.MAX_V),
        patch.multiple(hs.old, PRIMARY=hs.PRIMARY, ELL=hs.ELL),
    ):
        dual.f.scaled.cache_clear()
        dual.f.partitions.cache_clear()
        cap = six_population(cells)
    if full:
        six.small_tests()
        six.terminal()
    assert 4096 * 10**44 < 2**250 < cap * 2**128
    assert (
        max(
            24500000 * 36 * six.A + 29740000 * 36,
            10 * six.K * hs.MAX_V,
            hs.ELL * (10 * hs.MAX_V + 58 * 29740000 * 36),
        )
        < cap
    )
    print(
        "sixteenth agreements, safe, first failure floor",
        six.A,
        N - six.A,
        N - six.A + 1,
        flush=True,
    )
    return cap


def limiting_cases():
    # These failures limit particular sufficient tests, not the code.
    new, T, J = graph_data(34, 17, 3)
    assert ceil(new) == 156753489294476350126814810463922969363 > BUDGET
    print(
        "uncut critical cubic", T, J, ceil(new), "exceeds budget by", ceil(new) - BUDGET, flush=True
    )
    for d, w, q in [(33, 17, 3), (49, 16, 2), (23, 19, 3)]:
        new, T, J = graph_data(d, w, q)
        print("irreducible comparison", (d, w, q), ceil(ORIGINAL(d, w, q)), ceil(new), flush=True)
    # The old tilted sixteenth corner loses exactly one normalized unit
    # with fixed physical caps when A decreases by one.
    value, g, _ = six.compare(53, 28, 21, *six.TILTS[0], 0)
    assert 0 < value < 1 and g == 18
    print("sixteenth existing limiting margin", value, "contact", g, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--population-only", action="store_true")
    parser.add_argument("--controls-only", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert boundary_checks() == 1215
    assert lattice_checks() == 86
    limiting_cases()
    if args.controls_only:
        return
    with patch.object(graph, "terminal", terminal):
        graph.partition.cache_clear()
        cells = prior.stages()
        cap, cell = population(cells)
        assert len(cells) == 2573 and (cap, cell) == (EIGHTH_CAP, (33, 17, 3))
        assert 7**4 * 10**44 < 2**250 < cap * 2**128
        assert max(2 * prior.M * A + 9900000, 10 * K * V, ELL * (10 * V + 51 * 9900000)) < cap
        print("eighth field cutoff", cap * 2**128, "BLS reserve", BUDGET - cap, flush=True)
    if not args.population_only:
        prior.comparisons()
    print("eighth agreements, safe, first failure floor", A, N - A, N - A + 1, flush=True)
    sixteenth(not args.population_only)


if __name__ == "__main__":
    main()
