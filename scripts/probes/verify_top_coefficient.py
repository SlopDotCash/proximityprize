"""Check coverage, changed costs and the full-degree Lean transcript.

Uses the supplied rank tables apart from two independent low-weight checks.
"""

import argparse
import json
import re
from fractions import Fraction as F
from math import ceil, lcm
from pathlib import Path

from scripts.probes import probe_retained_boundary as b
from scripts.probes import probe_top_coefficient as full
from scripts.probes.fourth_order_lists import fibre_low_weight as low

N, D, M, A = 2**30, 2**29 - 1, 10**9, 722236260
G = A - D + 4


def rat(v):
    return F(v["numerator"], v["denominator"]) if isinstance(v, dict) else F(v)


def check_low(rec):
    if not __debug__:
        raise ValueError("Assertions must be enabled")
    assert rec["agreements"] == A and rec["remaining_population"] == b.REGULAR
    scope = {
        (q, w, d)
        for w, lo, hi in [(8, 21, 38), (9, 24, 36), (10, 22, 33)]
        for q in range(1, 2 + (w == 10))
        for d in range(lo, hi + 1)
    }
    actual = {(q, w, d): v for q, w, d, v in rec["charges"]}
    assert actual.keys() == scope and len(scope) == 55
    tail = [(k, v) for k, v in actual.items() if k[2] < {8: 38, 9: 35, 10: 32}[k[1]]]
    assert (
        len(tail) == 48
        and min(actual.values()) > 0
        and max(actual.values()) < b.REGULAR
    )
    print("tail", max(tail, key=lambda row: row[1]))
    # A single missing degree can only be a linear group of multiplicity one.
    # It would have been retained with the other thirteen simple roots.
    assert all(8 + 13 + j > 22 for j in range(2, 23))
    possible = []
    for y in range(23):
        for a in range(9):
            for i in range(5):
                for j in range(3):
                    for k in range(2):
                        x = a + i + j + k
                        if a + 2 * i + 3 * j + 4 * k > 8 or y + x > 22:
                            continue
                        if x == 8:
                            assert (a, i, j, k) == (8, 0, 0, 0)
                            if y > 13:
                                continue
                        possible.append(2 * (x + y) + x)
    assert max(possible) == 51 and 2 * (8 + 13) + 8 == 50
    assert [r["grade"] for r in rec["joint_reserved"]] == [50, 51]
    for row in rec["joint_reserved"]:
        Y = row["Y"]
        z = row["Z"] - Y
        s = row["slope"]
        o = row["offset"]
        left = (
            row["support"][0] * A * z
            - D * (row["T"] - row["Tprime"])
            + row["U"]
            - row["Uprime"]
            + (21 * D - 8) * Y
        )
        assert 0 < s <= Y and 38 * s >= 16 * Y
        F0 = (
            16 * left
            - s * 156 * D
            - N * (16 * o + 162 * s)
            - (38 * s - 16 * Y) * (row["cutoff"] + D)
        )
        assert F0 == row["surplus"] > 0
        print("reserved", row["grade"], row["cutoff"], F0 // (16 * Y))
    masses = rec["fifteen_root_mass"]
    assert set(masses) == {"9", "10"}
    for (q, w, d), _ in tail:
        if w in (9, 10) and d >= 23:
            assert (w == 9 and d >= 24) or (w == 10 and d >= 23)
    (entry,) = [
        x for x in rec["curvature_schedules"] if x["mass"] == max(masses.values())
    ]
    Z, S, J, K, ell = map(rat, entry["source"])
    assert entry["hits"] == A and entry["order"] == 384000
    curves = []
    for c, s, Q, z, f in b.NEW_MOMENT_PRICES[8, (1,) * 15]:
        assert 28 * z + f <= M
        B = (
            22 * D
            + A
            - 6
            - (N * c + A * s + F(Q * A * A, N) + D * f + D * 15 * 14 * z) / M
        )
        curves.append((B, F(Q, M)))
    assert curves == [tuple(map(rat, row)) for row in entry["curves"]]
    prev = entry["rows"][0][1]
    L = entry["mass"]
    assert S > (G - prev) * L
    for which, (price, end, gap, floor) in zip(
        entry["selected"], entry["rows"][1:], strict=True
    ):
        B, Q = curves[which]
        v = F(price, 10**7)
        assert (
            0 < v <= F(1, 144)
            and 0 <= end < prev
            and (B - N * Q * v - prev) // 1 == gap > 0
        )
        T = S + (int(N * ell * v) - A) * Z - N * (J * ell**2 * v / 2 + K * ell / 12)
        assert (T - (G - end) * L) // (entry["order"] * Z) == floor > 0
        prev = end
    assert prev == 0
    print("fifteen roots", len(entry["rows"]), min(x[2] for x in entry["rows"][1:]))
    # Cross-check the inherited signed engine with both flag-count specializations.
    signed = {(q, g): v for q, g, v in rec["larger_signed_margins"]}
    assert signed.keys() == {(q, g) for q in (1, 2) for g in range(87, 96)}
    for q in (1, 2):
        a, t = (36286259, 317859427) if q == 1 else (36286245, 317859368)
        assert 20 * a <= M and 6 * t <= 2 * M
        m, W, V, c = 200000, 168052, 271976, 33928
        sp = (W, V, c, ())
        mp = (W - 10, V - 25, c - q, ())

        def data(k, mp=mp, sp=sp, m=m):
            Z, T, U = b.moments(*sp, k)
            Y, tt, uu = b.moments(*mp, k)
            R = b.rank(m, *sp, k)
            r = b.rank(m, *mp, k)
            z = r - b.rank(m - 1, *mp, k)
            return Z, T, U, Y, tt, uu, R, r, z

        Z, T, U, Y, tt, uu, R, r, z = data(101)
        assert data(101) == data(100003) and 0 < z < Y
        f = m * A * (Z - Y) - D * (T - tt) + U - uu + (25 * D - 10) * Y - N * (R - r)
        states = low.af.s.old.states(6, (1,) * 11 + (2,) * 4, -1, 0)
        b0 = max(
            [0]
            + [
                ceil(F(M * z * g, Y)) - M * h - a * cc[0] - t * cc[2]
                for g, h, cc in states
            ]
        )
        bill = D * (110 * a + 12 * t) + N * b0
        score = (M * f - Y * bill) // (M * Y)
        assert score > 0 and all(signed[q, g] == score for g in range(87, 96))
        print("signed", q, len(states), b0, score)
    print("PASS changed low-weight arithmetic and coverage")


def verify(r):
    z = r["raw"]
    w = r["w"]
    q = r["q"]
    d = r["d"]
    grade = r["grade"]
    assert (q, w, d, z["grades"]) == (z["q"], z["w"], 25, [grade])
    assert z["source"] == [577460, 980545, 118635, [[3, 2, 3420000]]]
    assert len(z["costs"]) == d + w + 1
    assert z["z"] == z["Z"] - z["Y"] > 0
    assert z["rho"] == 99 * z["Y"] // (100 * z["z"])
    assert z["excess_coefficient"] == z["Y"] - z["rho"] * z["z"] > 0
    if r.get("maximal", False):
        pairs = [
            (t, x)
            for t in range(26)
            for x in range(min(w, t) + 1)
            if 3 * t + 2 * x == grade
        ]
        assert len(pairs) == 1 and pairs[0][1] == r["r"]
        t = pairs[0][0]
    else:
        t = 25
        assert t - r["r"] == sum(r.get("part", [1] * 16))
    exc = (d - t) * D
    assert r.get("exceptional", 0) == exc
    assert r["top_degree"] == t - r["r"]
    R = 907750
    rho = z["rho"]
    delta = d * D - w
    L = (
        R * A * z["z"]
        - D * (z["T"] - z["Tprime"])
        + z["U"]
        - z["Uprime"]
        + delta * z["Y"]
        - rho * z["z"] * (delta + A - D + 4)
    )
    assert L == z["left"]
    assert z["order"] == R and R > (rho + 1) * (d + w)
    assert r["maximum"] == max(z["costs"])
    assert r["reduced"] == max(z["costs"][: r["top_degree"] + 1])
    assert all(
        v + r["price"] * (g <= r["top_degree"]) <= r["maximum"]
        for g, v in enumerate(z["costs"])
    )
    assert 0 < r["price"] <= z["excess_coefficient"]
    assert L - N * r["maximum"] == r["plain"]
    assert r["plain"] + (N - exc) * r["price"] == r["surplus"] > 0
    h = (R - rho) * z["z"]
    assert h == r["denominator"] > 0
    assert 0 < r["surplus"] - h * (A - r["least_integer_marking"]) <= h


def check_affine(r):
    z = r["raw"]
    w, d, Y = z["w"], z["d"], z["Y"]
    assert (z["q"], d) == (r["q"], r.get("degree", r.get("d")))
    assert z["grades"] == ([r["grade"]] if "grade" in r else [])
    assert 0 < z["z"] == z["Z"] - Y
    scale, tilt = r["price_den"], r["price_num"]
    assert scale > 0 and 0 <= scale * z["rho"] * z["z"] + tilt <= scale * Y
    C = z["costs"]
    assert len(C) == d + w + 1
    maximum = max(C)
    marked = max(scale * v - tilt * g for g, v in enumerate(C))
    B = (d - 1) * D + A - w + 4
    L = (
        (A * z["order"] - z["rho"] * B) * z["z"]
        - D * (z["T"] - z["Tprime"])
        + z["U"]
        - z["Uprime"]
        + (d * D - w) * Y
    )
    price = scale * ((N - A) * maximum) + A * marked + tilt * B
    slope = scale * ((z["order"] - z["rho"]) * z["z"] + maximum) - marked - tilt
    assert L == z["left"] and scale * L - price == r["surplus"] > 0
    assert 0 < r["surplus"] - (A - r["least_integer_marking"]) * slope <= slope
    assert 0 < r["charge"] < b.REGULAR


def charge(w, d, V, W):
    G = w + 1
    p = G * G * (12 * G * (d * W + V * w) + (36 * d - 25 * G) * w * W)
    return ceil(F(p * (D + 81) ** 3, 108))


def slopes():
    cand = sorted({F(j, t) for t in range(1, 16) for j in range(t + 1)})
    u = lcm(*range(1, 16))

    def walk(m, i, roots):
        if not m:
            yield roots
            return
        for j in range(i, len(cand)):
            d = cand[j].denominator
            if d <= m:
                yield from walk(m - d, j, roots + (int(u * cand[j]),) * d)

    loss = (9, 5, 3, 2, 2, 1, 1, 1, 1) + (0,) * 40
    envelope = {}
    n = 0
    for roots in walk(15, 0, ()):
        n += 1
        pair, rem = divmod(sum(2 * (14 - i) * v for i, v in enumerate(roots)), u)
        assert not rem
        faces = []
        for i in range(16):
            if i and roots[i - 1] == u:
                break
            if i < 15 and (not roots[i] or i and roots[i - 1] == roots[i]):
                continue
            a, rem = divmod(sum(roots[:i]), u)
            assert not rem
            faces.append((a, 15 - i))
        for h in range(10):
            g = min(9 + h + a + b - loss[h + a] for a, b in faces)
            envelope[g] = min(envelope.get(g, 10**15), M * h + 35714285 * pair)
    assert n == 4038
    return envelope


def extend(b):
    return [
        min(cost + (g - i) * M for i, cost in b.items() if i <= g) for g in range(34)
    ]


def check_primary(c):
    keys = {
        (q, w, d)
        for q, start in [(1, 8), (2, 10), (3, 14)]
        for w in range(start, 16)
        for d in range(
            {8: 21, 9: 24}.get(w, 22),
            1
            + {(1, 15): 28, (2, 13): 36, (2, 15): 28, (3, 14): 32, (3, 15): 28}.get(
                (q, w), [49, 47, 45, 42, 40, 37, 33, 29][w - 8]
            ),
        )
    }
    assert len(keys) == 268
    prim = c["primary"]["primary"]
    covered = set()
    assert [(r["w"], r["d"]) for r in prim] == [
        (8, 41),
        (9, 39),
        (10, 36),
        (11, 33),
        (12, 30),
        (13, 25),
    ]
    for x in prim:
        m, W, V, cap, grade = x["support"]
        assert 4 * cap <= W <= V and 3 * V <= grade
        S = m * A * x["Z"] - D * x["P"] + x["U"] - N * x["rank"]
        assert S == x["surplus"] and 0 < x["margin"] == ceil(F(S, x["mass"])) - (
            A - D + 4
        )
        group = {(q, w, d) for q, w, d in keys if w >= x["w"] and d >= x["d"]}
        assert max(charge(w, d, V, W) for _, w, d in group) == x["charge"] < b.REGULAR
        covered |= group
    assert len(covered) == 143

    affine = {(x["q"], x["w"], x["d"]) for x in c["affine"]["rows"]}
    assert len(affine) == 25 and affine <= keys - covered
    for r in c["upper"]["rows"]:
        assert (
            r["charge"]
            == charge(r["w"], r["d"], r["sections"] * 429120, r["sections"] * 235968)
            + 2 * r["d"]
            < b.REGULAR
        )
    print("primary and affine split", len(covered), len(affine))


def check_coefficients(moments):
    env = slopes()
    for x in moments:
        d = x["d"]
        bound = charge(12, d, x["sections"] * 429120, x["sections"] * 235968) + 2 * d
        if d == 25:
            assert len(x["signed"]) == 4 and all(
                t["charge"] == charge(12, d, 980545, 577460) for t in x["signed"]
            )
            bound = max(bound, charge(12, d, 980545, 577460))
        assert bound == x["charge"] < b.REGULAR
        for record in x["new_signed"]:
            assert extend(dict(record["local"])) == extend(env)
    rows = [r for d in moments for r in d["new_signed"]]
    assert len(rows) == 14
    assert {(r["d"], r["grade"], r["q"]) for r in rows} == {
        (d, g, q)
        for d, end in ((25, 95), (26, 92))
        for g in range(90, end)
        for q in (1, 2)
    }
    for r in rows:
        d = r["d"]
        assert r["part"] == [1] * 15 and (r["w"], r["r"]) == (12, 9)
        assert r["prices"] == [35714285, 0, M]
        assert 28 * 35714285 <= M
        cost = r["costs"]
        Y = r["Y"]
        F0 = (
            100000 * A * (r["Z"] - Y)
            - D * (r["T"] - r["Tprime"])
            + r["U"]
            - r["Uprime"]
            + (d * D - 12) * Y
            - N * (r["R"] - r["Rprime"])
        )
        assert F0 == r["f"] and cost == [r["z"] * i for i in range(d + 13)]
        offset = max([0] + [ceil(F(M * cost[i], Y)) - v for i, v in r["local"]])
        bill = D * (210 * 35714285 + (d - 24) * M) + N * offset
        assert bill == r["bill"]
        assert (M * F0 - Y * bill) // (M * Y) == r["margin"] > 0


def check_tables(rows):
    path = (
        Path(__file__).resolve().parents[2]
        / "ArkLib/Research/ProximityGap/Frontier/ListTopPrices.lean"
    )
    data = (
        path.read_text()
        .split("def records : List Row := [", 1)[1]
        .split("def row (", 1)[0]
    )
    entries = re.findall(r"⟨([^⟩]*)⟩", data)
    assert len(rows) == len(entries) == 14
    for entry, r in zip(
        entries,
        sorted(rows, key=lambda x: (x["w"], x["r"], x["grade"], x["q"])),
        strict=True,
    ):
        verify(r)
        z = r["raw"]
        target = [
            r["w"],
            r["q"],
            r["grade"],
            r["r"],
            z["rho"],
            z["Z"],
            z["Y"],
            z["T"] - z["Tprime"],
            z["U"] - z["Uprime"],
            r["maximum"],
            r["price"],
            *z["costs"],
        ]
        assert [int(x) for x in re.findall(r"-?[0-9]+", entry)] == target


def main():
    if not __debug__:
        raise ValueError("Assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("report", type=Path)
    record = json.loads(parser.parse_args().report.read_text())
    c = record["checks"]
    replay = full.assemble(c)
    assert (
        replay["summary"] == record["summary"] and replay["bounds"] == record["bounds"]
    )
    assert len({tuple(r[:3]) for r in record["bounds"]}) == 268
    assert all(0 < r[3] < b.REGULAR for r in record["bounds"])
    top = (
        c["degree25"]["top"]
        + c["boundary_moments"]["rows"][0]["signed"]
        + c["hard"]["rows"]
    )
    check_tables(top)
    print("14 coefficient rows and all Lean inputs agree")
    direct = [
        r
        for name in ("affine", "boundary", "boundary26edge", "boundary28", "degree26")
        for r in c[name]["rows"]
    ]
    assert len(direct) == 179
    for r in direct:
        check_affine(r)
    check_primary(c)
    check_coefficients(c["boundary_moments"]["rows"])
    print("179 marked comparisons and 14 fifteen-root prices passed")
    check_low(c["low"])
    print("PASS exact coverage and changed arithmetic at", A)


if __name__ == "__main__":
    main()
