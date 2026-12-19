#!/usr/bin/env python3
"""Remove a certified overlap from the named eighth-rate pole palettes.

The production count is exact executable evidence, external to Lean.
See docs/research/proximity-gap/pole-overlap-refinement.md.
"""

# SPDX-License-Identifier: MIT OR Apache-2.0
import argparse
import contextlib
import io
import resource
import time
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import product
from hashlib import sha256
from quarter_fibre_reserve import pack, pole_census, physical_controls, children

LIMIT_COST = 16
BITS = 64
DIG = (1 << BITS) - 1
MASKS = [sum(DIG << ((8 * c + r) * BITS) for c in range(LIMIT_COST + 1)) for r in range(8)]
LOW = sum(MASKS[:4])
HIGH = sum(MASKS[4:])
LIMIT = (1 << (8 * (LIMIT_COST + 1) * BITS)) - 1
PHASE_MASK = (1 << (4 * BITS)) - 1


@lru_cache(maxsize=50000)
def cost_product(x, y, turn, cost):
    """Truncated cost convolution and phase q -> turn-q modulo four."""
    if not x or not y:
        return 0
    z = x * y
    z = (z & LOW) + ((z & HIGH) >> (4 * BITS))
    z = sum(
        ((z & MASKS[r]) << (((turn - r) % 4 - r) * BITS))
        if (turn - r) % 4 >= r
        else ((z & MASKS[r]) >> ((r - (turn - r) % 4) * BITS))
        for r in range(4)
    )
    return (z << (8 * cost * BITS)) & LIMIT


def mark_product(x, y, turn, cost):
    z = x[1] * y[1]
    z = (z & PHASE_MASK) + (z >> (4 * BITS))
    total = sum(((z >> (r * BITS)) & DIG) << (((turn - r) % 4) * BITS) for r in range(4))
    return cost_product(x[0], y[0], turn, cost), total


def add(out, key, val):
    old = out.get(key, (0, 0))
    out[key] = old[0] + val[0], old[1] + val[1]


def overlap_census(depth=7, target=1, size=36, radius=6, m=32, *,
                   avoid_both=False, avoid_eighth=False):
    """Avoid one fourth root, both, or all fourth and eighth roots."""
    start = time.time()
    M = 4 * m
    leaf = tuple((a, b, a + b, a + b, 0, b, 1) for a, b in product(range(2), repeat=2))
    groups = {
        (0, leaf): (1, {row[:-1]: (1 << (8 * abs(row[0] - row[1]) * BITS), 1) for row in leaf})
    }
    for level in range(2, depth):
        by = defaultdict(list)
        for (cost, tab), (mult, marks) in groups.items():
            ix = defaultdict(list)
            for u, v, t, r, e, bit, n in tab:
                ix[u, v].append((t, r, e, bit, n, marks[u, v, t, r, e, bit]))
            by[cost].append((mult, ix))
        nxt = {}
        weight = 1 << (level - 2) if level % 2 == 0 else M // 2
        scale = (1 << (depth + 2 - level)) - 1
        for i, left in by.items():
            for j, right in by.items():
                if i + j > radius:
                    continue
                for (mx, x), (my, y) in product(left, right):
                    out = defaultdict(Counter)
                    outmark = defaultdict(dict)
                    for u, v in x.keys() & y.keys():
                        opts = [
                            (a, b)
                            for a, b in product(range(2), repeat=2)
                            if max(u + a, v + b) <= target <= min(u + a, v + b) + depth - level
                            # Both upper levels are reserved. Every path must
                            # already attain the target below those levels.
                            and (not avoid_eighth or (
                                (level < depth - 1 or a == b == 0)
                                and min(u + a, v + b) + max(0, depth - level - 2) >= target
                            ))
                        ]
                        for (t, r, e, bit, n, mark), (k, s, f, flag, nn, mark2) in product(
                            x[u, v], y[u, v]
                        ):
                            diff = r - s
                            if i + j + abs(diff) > radius or t + k > size:
                                continue
                            for a, b in opts:
                                if t + k + a + b > size:
                                    continue
                                phase = (a - b) * weight - e + scale * f
                                key = (
                                    u + a,
                                    v + b,
                                    t + k + a + b,
                                    a + b,
                                    phase % m,
                                    (bit + flag + b + r) % 2,
                                )
                                out[diff][key] += n * nn
                                add(
                                    outmark[diff],
                                    key,
                                    mark_product(mark, mark2, phase // m, abs(a - b)),
                                )
                    for diff, counts in out.items():
                        key = i + j + abs(diff), pack(counts)
                        if key not in nxt:
                            nxt[key] = (mx * my, outmark[diff])
                        else:
                            mm, zz = nxt[key]
                            for state, val in outmark[diff].items():
                                add(zz, state, val)
                            nxt[key] = (mm + mx * my, zz)
        groups = nxt
        assert max(
            (mult * row[-1] for (cost, tab), (mult, marks) in groups.items() for row in tab),
            default=0,
        ) < (1 << BITS)
        print("level", level, "groups", len(groups), "time", time.time() - start, flush=True)
    for residue in (0, 1):
        lhs, rhs = defaultdict(list), defaultdict(list)
        weight = 1 << (depth - 2) if depth % 2 == 0 else M // 2
        for (cost, tab), (mult, marks) in groups.items():
            x, y = defaultdict(list), defaultdict(list)
            for u, v, t, r, e, bit, n in tab:
                a, b = target - u, target - v
                if a != 0 or b not in (0, 1) or (avoid_both and b) or (avoid_eighth and (b or r)):
                    continue
                mark = marks[u, v, t, r, e, bit]
                x[u, v, t, e].append((r, (bit + b + r) % 2, n, mark, e))
                phase = ((a - b) * weight + 3 * e - residue) % m
                y[u, v, size - t - a - b, phase].append((r, bit, n, mark, e))
            lhs[cost].append((mult, x))
            rhs[cost].append((mult, y))
        hist = Counter()
        marksout = [Counter() for _ in range(4)]
        low = Counter()
        for i, ls in lhs.items():
            for j, rs in rhs.items():
                if i + j > radius:
                    continue
                for (mx, x), (my, y) in product(ls, rs):
                    counts = Counter()
                    mm = {}
                    for key in x.keys() & y.keys():
                        u, v, t, ee = key
                        a, b = target - u, target - v
                        for (r, bit, n, z, e), (s, flag, nn, zz, f) in product(x[key], y[key]):
                            if i + j + abs(r - s) > radius:
                                continue
                            label = r - s, bit ^ flag
                            counts[label] += n * nn
                            phase = (a - b) * weight - e + 3 * f - residue
                            assert phase % m == 0
                            add(mm, label, mark_product(z, zz, phase // m, abs(a - b)))
                    for label, w in counts.items():
                        mult = mx * my
                        hist[w] += mult
                        low_poly, total_poly = mm[label]
                        assert w * mult < (1 << BITS)
                        low[w] += sum(
                            (low_poly >> (8 * c * BITS)) & DIG for c in range(LIMIT_COST + 1)
                        )
                        for q in range(4):
                            marksout[q][w] += (total_poly >> (q * BITS)) & DIG
        assert all(sum(a[w] for a in marksout) == w * c for w, c in hist.items())
        print(
            "RESULT",
            residue,
            "hist",
            len(hist),
            sum(hist.values()),
            sum(w * c for w, c in hist.items()),
            "masses",
            [sum(a.values()) for a in marksout],
            "low",
            sum(low.values()),
            "time",
            time.time() - start,
            flush=True,
        )
        yield residue, hist, marksout, +low


def packed_controls():
    """Compare packed multiplication with explicit bivariate convolution."""
    tests = 0
    for turn, cost, seed in product(range(4), range(3), range(7)):
        a = {(c, r): (c + 2 * r + seed) % 5 for c in range(10) for r in range(4)}
        b = {(c, r): (2 * c + r + seed) % 7 for c in range(10) for r in range(4)}
        encode = lambda row: sum(v << ((8 * c + r) * BITS) for (c, r), v in row.items())
        expected = Counter()
        for (c, r), v in a.items():
            for (d, s), w in b.items():
                if c + d + cost <= LIMIT_COST:
                    expected[c + d + cost, (turn - r - s) % 4] += v * w
        assert cost_product(encode(a), encode(b), turn, cost) == encode(expected)
        tests += 1
    print("packed convolution controls", tests, flush=True)


def direct_controls(*, avoid_both=False, avoid_eighth=False):
    """Enumerate physical exponent supports independently of the recurrence."""
    cases = 0
    for depth in (3, 4):
        N = 1 << (depth + 1)
        m = N // 8

        @cache
        def supports(j, u):
            if u < 0:
                return ()
            if j % 2:
                return ((j,),) if u == 1 else ((),) if u == 0 else ()
            l, r = children(j, N)
            return tuple(
                ((j,) if a else ()) + x + y
                for a in (0, 1)
                for x in supports(l, u - a)
                for y in supports(r, u - a)
            )

        @cache
        def weight(j):
            return 0 if j % 2 else (j + sum(weight(x) for x in children(j, N))) % N

        def labels(T, j):
            a, b = int(j in T), int(-j % N in T)
            if j % 2:
                return a + b, b, (), abs(a - b)
            l, r = children(j, N)
            x, s, ds, c = labels(T, l)
            y, t, es, d = labels(T, r)
            return a + b, (s + t + b + x) % 2, (x - y,) + ds + es, c + d + abs(a - b)

        for target in range(1, depth + 1):
            data = defaultdict(lambda: defaultdict(Counter))
            for x, y in product(supports(N // 4, target), supports(3 * N // 4, target)):
                T = frozenset(x + y)
                if N // 4 in T or (avoid_both and 3 * N // 4 in T):
                    continue
                if avoid_eighth and any(j % (N // 8) == 0 for j in T):
                    continue
                _, sign, ds, cost = labels(T, N // 4)
                if sum(map(abs, ds)) > 4:
                    continue
                phase = sum(weight(j) for j in T) % N // 2
                data[len(T), phase % m][ds, sign][phase // m, cost] += 1
            for size in range(1, N - 1):
                with contextlib.redirect_stdout(io.StringIO()):
                    rows = list(overlap_census(
                        depth, target, size, 4, m, avoid_both=avoid_both, avoid_eighth=avoid_eighth
                    ))
                for e, h, marks, low in rows:
                    expected = Counter()
                    lm = Counter()
                    mm = [Counter() for _ in range(4)]
                    for bins in data[size, e].values():
                        pop = sum(bins.values())
                        expected[pop] += 1
                        for (phase, cost), v in bins.items():
                            mm[phase][pop] += v
                            if phase == 0 and cost <= LIMIT_COST:
                                lm[pop] += v
                    assert h == expected and low == +lm
                    assert all(+a == +b for a, b in zip(marks, mm, strict=True))
                    cases += 1
    print("direct joint census comparisons", cases, flush=True)


def verify(controls_only=False):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    resource.setrlimit(resource.RLIMIT_AS, (12 * 1024**3, 12 * 1024**3))
    packed_controls()
    direct_controls()
    physical_controls()
    if controls_only:
        return
    complete = pole_census(cutoff=0)
    complementary = pole_census(cutoff=7)
    expected_hashes = (
        "42fb58834ec42c493ec32bf3a063ecf7955ed1451c306d8b557f01f95532f54e",
        "7759ce18f4f7c564e41a14df4d7640803ce6736bf7eed1f6715096ddc3d24da0",
    )
    for phase, hist, marks, low in overlap_census():
        # An independent recurrence, grouped by pole patterns rather than
        # opposite labels, checks the ENTIRE marked low-cost population.
        def mass(rows):
            return sum(
                w * c
                for (cost, e), row in rows.items()
                if cost <= LIMIT_COST and e == phase
                for w, c in row.items()
            )

        assert sum(low.values()) == mass(complete) - mass(complementary)
        assert sum(low.values()) == (35098438, 37011288)[phase]
        digest = sha256(repr(sorted(hist.items())).encode()).hexdigest()
        assert digest == expected_hashes[phase]
        gain, ocut, pcut = (37, 17952, 1070) if phase == 0 else (12, 12646, 632)
        K = sum(c for w, c in hist.items() if w > ocut)
        O = sum(marks[0][w] for w in hist if w > ocut)
        overlap = sum(low[w] for w in hist if w > ocut)
        pole = Counter()
        for (cost, e), row in complete.items():
            if cost <= LIMIT_COST and e == phase:
                pole.update(row)
        J = sum(c for w, c in pole.items() if w > pcut)
        P = sum(w * c for w, c in pole.items() if w > pcut)
        union = O - overlap + P
        errors = 2**30 - (37 * 2**22 - 1 + gain)
        assert K * gain <= 2**22 and J * gain <= 2**22
        assert (K, O, J, P, errors) == (
            (113316, 848495110, 111137, 229798790, 918552540)
            if phase == 0
            else (349504, 1735237635, 347852, 422820304, 918552565)
        )
        assert union > 2 ** (30 + phase)
        print(
            "CERTIFIED",
            phase + 1,
            "opposite",
            K,
            O,
            "pole",
            J,
            P,
            "overlap bound",
            overlap,
            "distinct messages at least",
            union,
            "errors",
            errors,
            "excess",
            union - 2 ** (30 + phase),
            flush=True,
        )
        print("opposite histogram SHA256", digest, flush=True)
        print(
            "low-cost histogram SHA256",
            sha256(repr(sorted(low.items())).encode()).hexdigest(),
            flush=True,
        )


if __name__ == "__main__":
    # allow_abbrev=False: --con/--c must not be silently accepted as
    # --controls and run the control census under a mistyped flag.
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--controls", action="store_true")
    verify(parser.parse_args().controls)
