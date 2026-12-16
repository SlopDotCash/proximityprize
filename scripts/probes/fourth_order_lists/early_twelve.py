"""Weight twelve at 722200000 agreements. See early-twelve.md."""

import argparse
import json
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import higher_7224 as hi
    from . import primary_7228 as source
    from . import residual_synthesis as census
    from . import triangular_count as tc
else:
    import higher_7224 as hi
    import primary_7228 as source
    import residual_synthesis as census
    import triangular_count as tc

nr, hh, ep, sg = hi.nr, hi.hh, hi.ep, hi.signed
N, D, A = 2**30, 2**29 - 1, 722200000
G = A - D + 4
SPEC = (320000, 236400, 429500, 44300, 1503100)
m, W, v, c, C = SPEC
U, V = 20100000, F(1, 2000)
MASS = {22: 5808313773652082172575191128, 23: 5738200964233969792207104833}
SIGNED = {
    (8, (1,) * 9 + (2,) * 3): (1545262, 1675158),
    (8, (1,) * 6 + (3,) * 3): (82406031, 82535927),
}
TRANSFER = {(1, 1, 4, 4), (2, 2, 3, 3), (5, 5), (1, 1, 1, 4, 4), (1, 1, 1, 1, 1, 3, 3)}


def mass(d):
    """Enlarge every positive shift using last degree one and grade 3d."""
    b, i, j, a, r, l = (tc.LinearForm(e + (0,)) for e in tc.I)
    x = i + j + a + r
    t = x + b
    box = [
        (0, v),
        (0, W),
        (0, W),
        (0, W),
        (0, c),
        (1, min(c, W // 12, v // d, C // (3 * d))),
    ]
    cuts = [
        t + d * l - v,
        i + 2 * j + 3 * a + 4 * r + 12 * l - W,
        r + l - c,
        3 * t + 2 * x + 3 * d * l - C,
    ]
    assert tc.count(box, cuts, k=101) == tc.count(box, cuts, k=100003) == MASS[d]


def interpolation(full):
    Z, P, B, rho = (
        1753989709584946821443396,
        455342317571838922442970832733,
        326377435474268076383709823019,
        148950181260436321295628921598,
    )
    tuples = 5401277193763668762
    bill = D * P - B + N * rho
    if full:
        assert source.source(SPEC) == (Z, P, B, rho, bill)
        box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
        cuts = [nr.weight - W]
        assert tc.count(box, cuts, k=101) == tc.count(box, cuts, k=100003) == tuples
    S = m * A * Z - bill
    ell = round(F(7 * Z, 9 * tuples))
    assert 0 < ell * A < m * N and m + ell < ep.BUDGET and ell == 252573
    assert 0 < U < G and 0 < V < F(1, 1000)
    assert 0 < 4 * c <= W <= v and C >= 3 * v
    T = S + (int(N * ell * V) - A) * Z - N * tuples * (9 * ell**2 * V / 14 + F(ell, 10))
    for d, expected in [(22, (448, 1800)), (23, (21088, 24951))]:
        if full:
            mass(d)
        Y = MASS[d]
        floors = ((S - (G - U) * Y) // (m * Z), (T - G * Y) // (m * Z))
        assert floors == expected and min(floors) > 0
        print("degree, uniform and weighted floors", d, floors, flush=True)


def partitions(n, low=1):
    if not n:
        yield ()
    for j in range(low, n + 1):
        for rest in partitions(n - j, j):
            yield (j,) + rest


def patterns():
    """Remove singleton groups from full partitions and compare with direct generation."""
    cover = set()
    for q in (1, 2):
        lengths = {
            i + j + k + a
            for i in range(13)
            for j in range(7)
            for k in range(5)
            for a in range(q + 1)
            if i + 2 * j + 3 * k + 4 * a == 12
        }
        assert lengths == set(range(4, 13))
        for r in lengths:
            for y in range(24 - r):
                for p in partitions(y):
                    groups = Counter(p)
                    cover.add((r, tuple(j for j in p if groups[j] >= 2)))
    assert len(cover) == 1148
    assert cover == {
        (r, p) for r in range(4, 13) for y in range(24 - r) for p in nr.parts(y)
    }
    return cover


def read(module):
    return json.loads(Path(module.__file__).with_suffix(".json").read_text())


def exceptional():
    rows = {(r, tuple(p)): row for d, r, p, row in read(hi)["signed"] if d == 23}
    # Isolate memoized functions whose keys omit the hit count or the loss bands.
    with (
        patch.multiple(
            sg,
            A=A,
            G=G,
            profile=cache(sg.profile.__wrapped__),
            states=cache(sg.states.__wrapped__),
            local_prices=cache(sg.local_prices.__wrapped__),
        ),
        patch.object(sg.tr, "BANDS", hh.BANDS),
    ):
        for (r, p), expected in SIGNED.items():
            assert r + sum(p) == 23 and min(Counter(p).values()) >= 2
            sp, j, co = rows[r, p]
            sp = [2 * t for t in sp]
            assert sp == [100000, 84026, 135988, 16964] and j == -1
            assert sp[1] <= W and sp[2] <= v and co[0][-1] == nr.M
            for q in (1, 2):
                # No grade cap, so the last numerical argument before the row is unused.
                floors = list(sg.signed(23, 12, q, r, p, 0, [sp, j, co]))
                assert floors == [expected[q - 1]] and min(floors) > 0
                print(
                    "signed partition, last degree, floor", p, q, floors[0], flush=True
                )


def moments():
    hh.bands(12)
    cover = patterns()
    assert SIGNED.keys() <= cover and {(12, p) for p in TRANSFER} <= cover
    exceptional()
    bank = {}
    for mod in (nr, sg, hi, hh):
        data = read(mod)
        for r, p, co in data if mod is hh else data["moment"]:
            bank[r, tuple(p)] = co
    summary = {}
    with patch.multiple(nr, A=A, G=G, alpha=F(A, N), BANDS=hh.BANDS):
        for r, p in sorted(cover - SIGNED.keys()):
            states = nr.data(r, p)
            if r == 12 and p in TRANSFER:
                co = bank[10, p].copy()
                co[1] += 2 * nr.M
            else:
                co = bank.get((r, p)) or nr.default(p, states)
            B, Q, n = nr.row(r, p, co, states)
            gap = (B - 3 - Q * N * V - U) // 1
            assert gap > 0 and n > 0, (r, p, gap)
            group = max(21, r + sum(p))
            rows, checks, least = summary.get(group, (0, 0, 10**12))
            summary[group] = rows + 1, checks + n, min(least, gap)
    assert summary == {
        21: (721, 145615, 22524911),
        22: (197, 70401, 1280802),
        23: (228, 98164, 42690),
    }
    print(
        "retained degrees through 21, 22 and 23 with patterns, checks and minimum",
        summary,
    )


def verify(full=False):
    """Check the recorded margins and charges. Full mode also rebuilds counts and prices."""
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert census.ap.A == 722000000 <= A <= 722350000
    assert census.REMAINING == 146759943553630590310599705471681762236 < ep.BUDGET
    assert (ep.N, ep.D, nr.M, G) == (N, D, 10**9, 185329093)
    assert 6 * A >= N and 10 * (A - D - 1) >= N and 2 * max(v, W) < D + 1 - 2600
    assert ep.GRAPH == F(8, 3) * (D + 81) ** 3
    interpolation(full)
    if full:
        moments()
    costs = {}
    for d, expected in [
        (22, 1423868705949765979887805798844552578),
        (23, 1491186140998611539619884933396343513),
    ]:
        price = ceil(ep.GRAPH * ep.phi(d, 12, 2 * v, 2 * W)) + 2 * d
        assert price == expected < census.REMAINING
        for q in (1, 2):
            assert (q, 12, d) in census.TERMINAL
            costs[q, 12, d] = price
    return costs


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--full",
        action="count",
        help="rebuild lattice counts, bands and local prices",
    )
    full = parser.parse_args().full
    if full and full > 1:
        parser.error("--full may be given at most once")
    print(verify(full=bool(full)))
