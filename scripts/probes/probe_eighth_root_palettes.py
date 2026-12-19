#!/usr/bin/env python3
"""Eight reserved fibres on the named eighth-rate grids. See eighth-root-palettes.md."""
# SPDX-License-Identifier: MIT OR Apache-2.0
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile

import fourth_root_palettes as fourth
import pole_overlap_refinement as overlap
import quarter_fibre_reserve as reserve

N, H = 2**30, 2**22
RESERVED = set(range(0, 256, 32))
P1, P2 = 45, 14
EXPECTED = {
    13: 2270246009, 14: 2170772363, 15: 2082045015, 42: 1123305774,
    43: 1107850947, 44: 1092949411, 45: 1078591570, 46: 1064663303,
}
GAINS = tuple(EXPECTED)


def eighth_examples():
    """Four distinct supports in one symbolic eighth-root class."""
    level = set(range(8, 256, 16))
    a = {232, 104, 24, 56, 88, 120, 152, 184}
    b = {12, 36, 52, 68, 76, 180, 228, 244}
    assert a <= level and b <= fourth.descend(a)
    upper = (level - a) | (fourth.descend(a) - b)
    for last in ({90, 102, 134, 122}, {90, 250, 134, 230}, {218, 122, 102, 6}, {218, 250, 230, 6}):
        assert last <= fourth.descend(b)
        assert {(224 - x) % 256 for x in last} == last
        assert {(x ^ 128) for x in last} != last
        T = upper | (fourth.descend(b) - last) | fourth.descend(last)
        C, c = fourth.costs(range(1, 64), T)
        assert C >= 7 and c >= 17
        yield T


def examples():
    by = {}
    for r, batch, units in [(192, list(fourth.layer_examples()), (1, 3)),
                            (32, list(eighth_examples()), (1, 3, 5, 7))]:
        for u in units:
            by[r*u % 256] = [{j*u % 256 for j in T} for T in batch]
    # Two disjoint controls for each of the old anchors. These need not
    # be the classes selected in the production allocation.
    level = set(range(4, 256, 8))
    by[0], by[128] = [], []
    for a in combinations(sorted(level), 4):
        if sum(a) % 256:
            continue
        T = level.difference(a) | fourth.descend(a)
        key = 0 if all((-j) % 256 in a for j in a) else 128
        if len(by[key]) < 2:
            by[key].append(T)
        if min(len(by[0]), len(by[128])) == 2:
            break
    all_sets = [frozenset(T) for batch in by.values() for T in batch]
    assert set(by) == RESERVED and len(all_sets) == len(set(all_sets)) == 28
    for T in all_sets:
        assert len(T) == 36 and not T & RESERVED
        assert sum(reserve.expansion(j) for j in T) % 256 == 0
    return by


def binomial(j, y, p):
    """Check the exact canonical product used by the class counter."""
    j %= 256
    assert j % 32
    if j % 8 == 0:
        return binomial(j//2, y, p) * binomial(j//2+128, y, p) % p
    assert j % 8 == 4
    if j > 128:
        return y[(128+j) % 256] * (1-y[256-j]) % p
    return (1-y[j]) % p


def normalization(y, p):
    """The same integer labels must work in every odd orientation."""
    for t, units in [(64, (1, 3)), (224, (1, 3, 5, 7))]:
        for u in units:
            z = [y[(u*j) % 256] for j in range(256)]
            a = z[-t]

            def normalized(j):
                x = z[j]
                return (a*a - pow(x, -1, p)) * pow(a*(a-x), -1, p) % p

            for j in range(2, 256, 2):
                if j in RESERVED:
                    continue
                if j % 4:
                    lhs = normalized(j) * normalized(j ^ 128) % p
                    num, den = 4*t-2*j, 2*t+2*j
                else:
                    lhs = normalized(j)
                    num, den = 2*t-j, t+j
                assert lhs * binomial(den, z, p) % p == binomial(num, z, p)


def physical():
    by = examples()
    n, h, gain = 8192, 32, 3
    for p, gen in zip(reserve.PRIMES, (3, 37), strict=True):
        assert reserve.certify(p) == gen and (p-1) % N == 0
        root = pow(gen, (p-1)//n, p)
        assert pow(root, n//2, p) == p-1
        grid = [pow(root, j, p) for j in range(n)]
        y = [pow(x, h, p) for x in grid[:256]]
        normalization(y, p)
        for r in RESERVED - {0, 128}:
            alpha = y[r]

            def ratio(x):
                return (alpha*alpha - pow(x, -1, p)) * pow(alpha-x, -1, p) % p

            for j in range(2, 256, 2):
                if j not in RESERVED:
                    t = (-r-j) % 256
                    assert ratio(y[j]) * ratio(y[t]) % p == alpha*alpha % p
                    if t == j:
                        assert ratio(y[j]) == alpha
        zeros = {64 + 256*j for j in range(16, 32)} | {192 + 256*j for j in range(17, 32)}
        H0 = reserve.locator((grid[j] for j in sorted(zeros)), p)
        hv = [reserve.evaluate(H0, x, p) for x in grid]
        assert {j for j, x in enumerate(hv) if not x} == zeros
        R = [1, 1, 1, p-2] + [0]*32 + [1]
        received = []
        for j in range(n):
            v = y[j % 256]
            if j % 256 in RESERVED:
                received.append(0)
            else:
                received.append(hv[j] * reserve.evaluate(R, v, p) * pow(v*(v**3-1), -1, p) % p)
        messages = []
        for r, batch in by.items():
            values = set()
            for T in batch:
                L = reserve.locator((y[j] for j in T), p)
                Q = reserve.quotient(R, L, p)
                value = reserve.evaluate(Q, y[r], p)
                if value not in values:
                    for t in range(gain*len(values), gain*(len(values)+1)):
                        site = r + 256*t
                        assert site < n and site not in zeros
                        received[site] = hv[site] * value % p
                    values.add(value)
                messages.append((T, Q))
            if r != 128:
                assert len(values) == 1
        assert len(set(tuple(Q) for _, Q in messages)) == 28
        for T, Q in messages:
            values = [reserve.evaluate(Q, x, p) for x in y]
            hits = {j for j, u in enumerate(received) if hv[j]*values[j % 256] % p == u}
            assert zeros <= hits and len(hits) >= 37*h - 1 + gain
            assert {j % 256 for j in hits if j % 256 not in RESERVED} == T
    print("two fields, 56 words, 8192 sites, eight simultaneous fibres", flush=True)


def roots():
    """Build the direct tree counter in a temporary directory."""
    source = Path(__file__).with_name("probe_eighth_root_classes.cpp")
    with tempfile.TemporaryDirectory() as name:
        cmd = str(Path(name) / "roots")
        subprocess.run(["c++", "-std=c++17", "-O3", str(source), "-o", cmd], check=True)
        text = subprocess.run([cmd], capture_output=True, text=True, check=True).stdout
    print(text, end="", flush=True)
    totals = {}
    for line in text.splitlines():
        if not line.startswith("gain "):
            continue
        g, raw, exclusive, symmetric, common, total = map(int, line.split()[1::2])
        assert g not in totals and raw - common == total == exclusive + symmetric
        totals[g] = total
    assert tuple(totals) == GAINS
    return totals


def opposite(rows, k):
    """Rank by the retained mean and use a partial tie only at the boundary."""
    mass = 0
    for w, n, a, b in sorted(rows, key=lambda r: (Fraction(r[2]-r[3], r[1]), r[0]), reverse=True):
        assert 0 <= b <= a <= w*n and n > 0
        take = min(n, k)
        mass -= (b-a)*take // n
        k -= take
        if not k:
            return mass, w, take, n
    raise ArithmeticError("not enough opposite labels")


def poles():
    result = Counter()
    for (c, phase), group in reserve.pole_census(cutoff=0, avoid_eighth=True).items():
        assert c <= 16
        if not phase:
            result.update(group)
    return result


def controls():
    physical()
    overlap.direct_controls(avoid_eighth=True)
    reserve.direct_controls(avoid_eighth=True)


def check_rows(rows):
    assert rows == sorted(rows) and len(rows) == 7090
    assert sum(n for _, n, _, _ in rows) == 44_935_386
    assert sum(a for _, _, a, _ in rows) == 11_056_944_934
    assert sum(b for _, _, _, b in rows) == 32_840_202
    assert sha256(repr(rows).encode()).hexdigest() == (
        "cf03f4860d5e75bc13f9823a44a889341d3c1c5a4968c4fb36d483f43753cabc"
    )


def confirm(rows, pole, extra):
    """Exact integer bill, including the first misses of this allocation."""
    check_rows(rows)
    print("gain | slots | opposite | pole | new union | total | budget excess | errors")
    for g in GAINS:
        k = H // g
        assert g*k <= H < (k+1)*g
        assert H-1 + 7*g*k <= 8*H
        opp = opposite(rows, k)
        root = fourth.top(pole, k)
        total = opp[0] + root[0] + extra[g]
        budget = N*(2 if g < 30 else 1)
        errors = N - 37*H + 1 - g
        print(g, k, opp[0], root[0], extra[g], total, total-budget, errors, sep=" | ")
        print("  cutoff bin, taken, available", *opp[1:], "pole cutoff", root[1])
        assert total == EXPECTED[g]
        assert (total > budget) == (g <= (P2 if g < 30 else P1))
    print("finite census only, no optimality assertion", flush=True)


def verify():
    extra = roots()
    pole = poles()
    e, h, marks, low = next(overlap.overlap_census(avoid_eighth=True))
    assert e == 0
    confirm(sorted((w, h[w], marks[0][w], low[w]) for w in h), pole, extra)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--controls", action="store_true", help="physical and small-instance checks")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    controls()
    if not args.controls:
        verify()
