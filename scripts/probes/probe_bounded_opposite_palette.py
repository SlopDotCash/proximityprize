#!/usr/bin/env python3
"""Exact quarter-rate MCA certificate from bounded opposite signatures.

Standalone standard-library verifier; no imported project code or saved tables.
The search recurrence is adapted from probe_quarter_paired_targets.py.
The new coupled-prefix recurrence checks every opposite leaf against [2,5].
See docs/research/proximity-gap/bounded-opposite-palette.md.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0

import argparse
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product


def need(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


WIDTH, SIZE, FIBER = (128, 66, 2**22)
SLOTS = 3 * FIBER // 8
MASK = (1 << WIDTH * (SIZE + 1)) - 1
DIGIT = (1 << WIDTH) - 1
CHOICES = (1, 2, 1)


def unpack(poly):
    return tuple((poly >> WIDTH * i & DIGIT for i in range(SIZE + 1)))


def convolution_at_size(a, b):
    return sum((a[i] * b[SIZE - i] for i in range(SIZE + 1)))


MAX_TARGET = 7
RAW, OPPOSITE, QUARTER = range(3)
MODES = (RAW, OPPOSITE, QUARTER)
BOUND = 68770345248463737470024803523479887446975366909187226323555075791077513363456


def marks(shape):
    """A string ltrv encodes four leaf targets (l, l+t, r, r+v)."""
    return sum(map(int, shape[1::2]))


def blocks():
    pairs = [
        (left_min, t)
        for left_min in range(1, MAX_TARGET + 1)
        for t in (0, 1)
        if left_min + t <= MAX_TARGET
    ]
    return {
        f"{left_min}{t}{r}{v}": 2 ** (t + v) * (1 + ((left_min, t) != (r, v)))
        for (left_min, t), (r, v) in combinations_with_replacement(pairs, 2)
        if r - left_min <= 1
    }


def combine(states):
    for a, b in combinations_with_replacement(sorted(states), 2):
        if marks(a) + marks(b) <= 2:
            yield (a, b, states[a] * states[b] * (1 + (a != b)))


def four_leaves(shape, mode, inherited):
    left_min, t, r, v = map(int, shape)
    polynomial = 0
    for z, x, y in product(range(3), repeat=3):
        a, b = (left_min - x - z - inherited, r - y - z - inherited)
        if not (0 <= a <= 2 - t and 0 <= b <= 2 - v):
            continue
        if mode == OPPOSITE and abs(left_min - r - 2 * (x - y)) > 1:
            continue
        weight = CHOICES[z] * CHOICES[x] * CHOICES[y] * CHOICES[a] * CHOICES[b]
        if mode != QUARTER or t:
            weight *= CHOICES[a + t]
        if mode != QUARTER or v:
            weight *= CHOICES[b + v]
        degree = z + x + y + 2 * (a + b) + t + v
        polynomial += weight << WIDTH * degree
    return polynomial


def join(left, right, length=MAX_TARGET + 1):
    return tuple(
        (
            sum(
                (
                    left[h + x] * right[h + x] * CHOICES[x] << WIDTH * x
                    for x in range(3)
                    if h + x < len(left)
                )
            )
            & MASK
            for h in range(length)
        )
    )


@cache
def tree(shape, mode=RAW):
    if len(shape) == 4:
        return tuple((four_leaves(shape, mode, h) for h in range(MAX_TARGET + 1)))
    mid = len(shape) // 2
    return join(tree(shape[:mid], mode), tree(shape[mid:], mode))


def context(quarter, half):
    """Linear score for a 16-leaf subtree against a fixed reference partner."""
    rows = []
    for x in range(3):
        a, b = (unpack(tree(quarter)[x]), unpack(tree(half)[0]))
        rows.append(
            [
                CHOICES[x] * sum((a[i] * b[j - i] for i in range(j + 1)))
                for j in range(SIZE - x, -1, -1)
            ]
        )
    return rows


def candidates():
    eight = {a + b: w for a, b, w in combine(blocks())}
    c, d = ("3030" * 4, "4040" * 4)
    refs = [
        context(a, b)
        for a in (c, d, "2020" * 4, "5050" * 4)
        for b in (c + c, c + d, d + d)
    ]
    buckets = [[], [], []]
    for a, b, weight in combine(eight):
        polys = [unpack(u) for u in join(tree(a), tree(b), 3)]
        score = max(
            (
                sum((x * y for p, r in zip(polys, ref) for x, y in zip(p, r)))
                for ref in refs
            )
        )
        buckets[marks(a + b)].append((score, a + b, weight))
    keep = (350, 250, 250)
    quarters = {
        a: w
        for group, k in zip(buckets, keep)
        for _, a, w in sorted(group, reverse=True)[:k]
    }
    halves = [[], [], []]
    for a, b, w in combine(quarters):
        raw = unpack(join(tree(a), tree(b), 1)[0])
        halves[marks(a + b)].append((raw, a + b, w))
    threshold = 3660 * 10**30
    envelope = [
        tuple((max((p[i] for p, _, _ in group)) for i in range(SIZE + 1)))
        for group in halves
    ]
    pools = []
    for i, group in enumerate(halves):
        partners = (0, 2) if i == 0 else (2 - i,)
        pools.append(
            [
                (p, a, w)
                for p, a, w in group
                if any(
                    (convolution_at_size(p, envelope[j]) >= threshold for j in partners)
                )
            ]
        )
    for i, j in ((0, 0), (1, 1), (0, 2)):
        for k, (p, a, w) in enumerate(pools[i]):
            for q, b, v in pools[j][k:] if i == j else pools[j]:
                raw = convolution_at_size(p, q)
                if raw < threshold:
                    continue
                opp, turn = (
                    convolution_at_size(unpack(tree(a, m)[0]), unpack(tree(b, m)[0]))
                    for m in (OPPOSITE, QUARTER)
                )
                score = 4 * raw - 2 * opp - 4 * turn
                name = min(a, b) + max(a, b)
                yield (score, w * v * (1 + (a != b)), raw, opp, turn, name)


def orbit(shape):
    """Independently canonicalize an ordered tuple of targets and count its orbit."""
    if len(shape) == 1:
        return (shape, 1)
    k = len(shape) // 2
    a, n = orbit(shape[:k])
    b, m = orbit(shape[k:])
    return (min(a, b) + max(a, b), n * m * (1 + (a != b)))


def targets(shape):
    result = []
    for i in range(0, len(shape), 4):
        left_min, t, r, v = map(int, shape[i : i + 4])
        need(
            t in (0, 1) and v in (0, 1) and (abs(left_min - r) <= 1),
            "certificate condition: t in (0, 1) and v in (0, 1) and (abs(left_min - r) <= 1)",
        )
        result.extend((left_min, left_min + t, r, r + v))
    need(
        sum(result) % 2 == 0 and min(result) >= 1 and (max(result) <= MAX_TARGET),
        "certificate condition: sum(result) % 2 == 0 and min(result) >= 1 and (max(result) <= MAX_TARGET)",
    )
    return tuple(result)


@cache
def direct(shape, mode, h=0):
    if h > MAX_TARGET:
        return ()
    if len(shape) == 4:
        return unpack(four_leaves(shape, mode, h))[:15]
    mid = len(shape) // 2
    coeffs = [0] * (SIZE + 1)
    for x in range(3):
        left = direct(shape[:mid], mode, h + x)
        right = direct(shape[mid:], mode, h + x)
        for i, u in enumerate(left):
            if u:
                for j, v in enumerate(right[: max(0, SIZE + 1 - i - x)]):
                    coeffs[i + j + x] += u * v * CHOICES[x]
    return tuple(coeffs)


@cache
def admitted(shape, A, B, bounded=True):
    if A > MAX_TARGET or B > 2 * MAX_TARGET or (bounded and B > 5):
        return 0
    if len(shape) == 4:
        left_min, t, r, v = map(int, shape)
        out = 0
        for x, y in product(range(3), repeat=2):
            a, b = (left_min - A - x, r - A - y)
            if not (0 <= a <= 2 - t and 0 <= b <= 2 - v):
                continue
            if abs(left_min - r - 2 * (x - y)) > 1:
                continue
            left = B + y + a
            right = B + x + b
            if bounded and (min(left, right) < 2 or max(left + t, right + v) > 5):
                continue
            w = (
                CHOICES[x]
                * CHOICES[y]
                * CHOICES[a]
                * CHOICES[a + t]
                * CHOICES[b]
                * CHOICES[b + v]
            )
            out += w << WIDTH * (x + y + 2 * (a + b) + t + v)
        return out
    mid = len(shape) // 2
    return (
        sum(
            (
                admitted(shape[:mid], A + x, B + y, bounded)
                * admitted(shape[mid:], A + y, B + x, bounded)
                * CHOICES[x]
                * CHOICES[y]
                << WIDTH * (x + y)
                for x, y in product(range(3), repeat=2)
            )
        )
        & MASK
    )


def full(shape, bounded=True):
    mid = len(shape) // 2
    total = 0
    for x, y in product(range(3), repeat=2):
        a = unpack(admitted(shape[:mid], x, y, bounded))
        b = unpack(admitted(shape[mid:], y, x, bounded))
        total += (
            CHOICES[x]
            * CHOICES[y]
            * sum((a[i] * b[SIZE - x - y - i] for i in range(SIZE - x - y + 1)))
        )
    return total


# The selected union is a written/executable certificate, not an imported Lean axiom.
EXPECTED = (
    6468781595387238970285576619931410834204,
    131137984913629198582763202927759962,
    607800253048587564272050349013062236,
)
COVERED = 25872432904566934272488052751923735567948
POPULATION = 202128382066929174003812912124404184125
CUTOFF = 68780724271634431287498827087055125251718281701899335370446535927681171587072
P = 68770345248463817565500601983747279229724825202192197455637953623951404957697
ROOT = 32494020437481500026347507220901662743653608395321430528203793778904914120209
CERT = {
    P: (3, ((2, 200), (59, 1), (107, 1), (1571, 1), (4315092377, 1))),
    4315092377: (3, ((2, 3), (7, 1), (23, 1), (89, 1), (37643, 1))),
    37643: (2, ((2, 1), (11, 1), (29, 1), (59, 1))),
    1571: (2, ((2, 1), (5, 1), (157, 1))),
    157: (5, ((2, 2), (3, 1), (13, 1))),
    107: (2, ((2, 1), (53, 1))),
    53: (2, ((2, 2), (13, 1))),
    59: (2, ((2, 1), (29, 1))),
    89: (3, ((2, 3), (11, 1))),
}


def certify_prime(p):
    """Lucas full-factor criterion, with exact trial division at small leaves."""
    from math import gcd, isqrt, prod

    if p not in CERT:
        need(2 <= p < 50 and all(p % d for d in range(2, isqrt(p) + 1)), "prime leaf")
        return
    a, factors = CERT[p]
    need(prod(q**e for q, e in factors) == p - 1, "complete factorization")
    for q, e in factors:
        need(e > 0 and q < p, "certificate descent")
        certify_prime(q)
        need(gcd(pow(a, (p - 1) // q, p) - 1, p) == 1, "Lucas order divisor")
    need(pow(a, p - 1, p) == 1, "Lucas Fermat condition")


def block_controls():
    """All 4096 assignments to the twelve sites below a four-leaf root.

    Compute opposite targets directly by swapping sibling occupancies,
    independently of the packed-polynomial recurrence.
    """
    direct_counts = Counter()
    shapes = blocks()
    for bits in product((0, 1), repeat=12):
        x, y, a, b, c, d = (sum(bits[i : i + 2]) for i in range(0, 12, 2))
        if b - a not in (0, 1) or d - c not in (0, 1):
            continue
        for A in range(8):
            left_min, r = A + x + a, A + y + c
            shape = f"{left_min}{b - a}{r}{d - c}"
            if shape not in shapes:
                continue
            for B in range(8):
                opposite = (B + y + b, B + y + a, B + x + d, B + x + c)
                if min(opposite) < 2 or max(opposite) > 5:
                    continue
                if abs(min(opposite[:2]) - min(opposite[2:])) > 1:
                    continue
                direct_counts[shape, A, B, sum(bits)] += 1
    checks = 0
    for shape, A, B in product(shapes, range(8), range(8)):
        expected = tuple(direct_counts[shape, A, B, i] for i in range(SIZE + 1))
        need(unpack(admitted(shape, A, B)) == expected, "direct four-leaf count")
        checks += 1
    print(
        "PASS four-leaf coupled prefixes:",
        checks,
        "tables from all 4096 site assignments",
        flush=True,
    )


def tree_controls():
    """Independent occupation enumeration on the actual order-32 pair tree."""
    order = 32

    def children(j):
        return j // 2, (order - j) // 2

    def nodes(j):
        return (j,) if j % 2 else (j,) + nodes(children(j)[0]) + nodes(children(j)[1])

    def paths(j):
        return (
            ((j,),) if j % 2 else tuple((j,) + p for c in children(j) for p in paths(c))
        )

    all_nodes, all_paths = nodes(8), paths(8)
    need(len(all_nodes) == 15 and len(all_paths) == 8, "control tree dimensions")
    tested = 0
    # Each root is excluded. The remaining fourteen inverse pairs are ordinary.
    for ts in (
        (2, 2, 2, 2, 2, 2, 2, 2),
        (2, 2, 3, 3, 3, 3, 3, 3),
        (2, 3, 2, 2, 3, 3, 3, 4),
        (4, 4, 4, 4, 4, 4, 4, 4),
    ):

        def enumerate_node(j, targets_here, prefix):
            result = []
            for e in (0,) if j == 8 else range(3):
                if prefix + e > min(targets_here):
                    continue
                if j % 2:
                    if prefix + e == targets_here[0]:
                        result.append(({j: e}, CHOICES[e]))
                    continue
                mid = len(targets_here) // 2
                left_min, r = children(j)
                for (a, w), (b, v) in product(
                    enumerate_node(left_min, targets_here[:mid], prefix + e),
                    enumerate_node(r, targets_here[mid:], prefix + e),
                ):
                    result.append(({j: e, **a, **b}, CHOICES[e] * w * v))
            return result

        direct_counts = Counter()
        configurations = enumerate_node(8, ts, 0)
        for occ, weight in configurations:
            need(
                tuple(sum(occ[j] for j in path) for path in all_paths) == ts,
                "source paths",
            )
            transformed = tuple(sum(occ[16 - j] for j in path) for path in all_paths)
            if not (min(transformed) >= 2 and max(transformed) <= 5):
                continue
            if any(
                abs(min(transformed[i : i + 2]) - min(transformed[i + 2 : i + 4])) > 1
                for i in (0, 4)
            ):
                continue
            direct_counts[sum(occ.values())] += weight
        shape = "".join(
            f"{ts[i]}{ts[i + 1] - ts[i]}{ts[i + 2]}{ts[i + 3] - ts[i + 2]}"
            for i in (0, 4)
        )
        need(
            unpack(admitted(shape, 0, 0))
            == tuple(direct_counts[i] for i in range(SIZE + 1)),
            "direct eight-leaf reciprocal-tree count",
        )
        tested += len(configurations)
    print(
        "PASS order-32 independent occupation trees:",
        tested,
        "configurations",
        flush=True,
    )


def array_admitted(shape, A, B):
    """Independent ordinary coefficient arrays, with no digit packing."""
    if A > MAX_TARGET or B > 5:
        return (0,) * (SIZE + 1)
    if len(shape) == 4:
        left_min, t, r, v = map(int, shape)
        out = [0] * (SIZE + 1)
        for x, y in product(range(3), repeat=2):
            a, b = left_min - A - x, r - A - y
            if not (0 <= a <= 2 - t and 0 <= b <= 2 - v):
                continue
            opposite = (B + y + a + t, B + y + a, B + x + b + v, B + x + b)
            if min(opposite) < 2 or max(opposite) > 5:
                continue
            if abs(min(opposite[:2]) - min(opposite[2:])) > 1:
                continue
            out[x + y + 2 * (a + b) + t + v] += (
                CHOICES[x]
                * CHOICES[y]
                * CHOICES[a]
                * CHOICES[a + t]
                * CHOICES[b]
                * CHOICES[b + v]
            )
        return tuple(out)
    mid = len(shape) // 2
    out = [0] * (SIZE + 1)
    for x, y in product(range(3), repeat=2):
        left = array_admitted(shape[:mid], A + x, B + y)
        right = array_admitted(shape[mid:], A + y, B + x)
        for i, u in enumerate(left):
            if u:
                for j, v in enumerate(right[: max(0, SIZE + 1 - i - x - y)]):
                    out[i + j + x + y] += CHOICES[x] * CHOICES[y] * u * v
    return tuple(out)


array_admitted = cache(array_admitted)


def field_controls(shape):
    """Check locator phases and actual folded words in the new production field.

    The lift has length 1024 to keep this structural control small. It does
    not replace the production census or certify an over-budget small lift.
    """
    from random import Random

    p = P
    ts = targets(shape)

    @cache
    def possible(targets_here, prefix, root=False):
        out = set()
        for e in (0,) if root else range(3):
            if prefix + e > min(targets_here):
                continue
            if len(targets_here) == 1:
                if prefix + e == targets_here[0]:
                    out.add(e)
                continue
            mid = len(targets_here) // 2
            left = possible(targets_here[:mid], prefix + e)
            right = possible(targets_here[mid:], prefix + e)
            out.update(e + a + b for a in left for b in right if e + a + b <= SIZE)
        return frozenset(out)

    def witness(j, targets_here, prefix, size, root=False):
        for e in (0,) if root else range(3):
            if prefix + e > min(targets_here):
                continue
            if len(targets_here) == 1:
                if prefix + e == targets_here[0] and e == size:
                    return {j: e}
                continue
            mid = len(targets_here) // 2
            left = possible(targets_here[:mid], prefix + e)
            right = possible(targets_here[mid:], prefix + e)
            for a in sorted(left):
                b = size - e - a
                if b in right:
                    return {
                        j: e,
                        **witness(j // 2, targets_here[:mid], prefix + e, a),
                        **witness(128 - j // 2, targets_here[mid:], prefix + e, b),
                    }
        raise ArithmeticError("source support reconstruction")

    occ = witness(64, ts, 0, SIZE, True)
    need(len(occ) == 127 and sum(occ.values()) == SIZE, "field control occupancy")
    singles = sorted(j for j, e in occ.items() if e == 1)
    doubles = [u for j, e in occ.items() if e == 2 for u in (j, 256 - j)]
    rng = Random(20261217)
    groups = {}
    for _ in range(2048):
        bits = rng.getrandbits(len(singles))
        support = tuple(
            sorted(
                doubles
                + [j if (bits >> i) & 1 else 256 - j for i, j in enumerate(singles)]
            )
        )
        groups.setdefault(sum(support) % 256, set()).add(support)
    phase, supports = max(groups.items(), key=lambda item: (len(item[1]), item[0]))
    need(phase % 2 == 0 and len(supports) >= 6, "common-product witness control")
    supports = sorted(supports)[:6]
    zeta = pow(3, (p - 1) // 256, p)
    roots = [pow(zeta, j, p) for j in range(256)]

    def mul(a, b):
        c = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] = (c[i + j] + x * y) % p
        return c

    def ev(poly, x):
        out = 0
        for a in reversed(poly):
            out = (out * x + a) % p
        return out

    def paths(j):
        return (
            ((j,),)
            if j % 2
            else tuple((j,) + v for c in (j // 2, 128 - j // 2) for v in paths(c))
        )

    ps = paths(64)
    polynomials, values = [], []
    c = roots[phase]
    for support in supports:
        L = [1]
        for j in support:
            L = mul(L, [-roots[j] % p, 1])
        need(len(L) == 67 and L[-1] == 1 and L[0] == c, "locator degrees and constant")
        need(tuple(sum(occ[j] for j in path) for path in ps) == ts, "control signature")
        for shift in (0, 64, 128, 192):
            relative = {(j - shift) % 256 for j in support}
            occupancy = {
                j: int(j in relative) + int(256 - j in relative) for j in range(1, 128)
            }
            sig = tuple(sum(occupancy[j] for j in path) for path in ps)
            rhs = pow(roots[shift], 66, p) * c % p
            for path, e in zip(ps, sig):
                j = path[-1]
                U = (1 - roots[j]) * (1 - roots[-j]) % p
                rhs = rhs * pow(U, e, p) % p
            need(
                ev(L, roots[shift]) ** 2 % p == rhs,
                "actual four-anchor locator identity",
            )
        f = [(-a) % p for a in L[1:-1]]
        need(
            len(f) == 65
            and all(
                (roots[j] * ev(f, roots[j]) - pow(roots[j], 66, p) - c) % p == 0
                for j in support
            ),
            "actual high-term cancellation",
        )
        polynomials.append(f)
        values.append(ev(f, 1))
    need(len(set(values)) <= 2, "actual two-value anchor palette")
    trial = next(
        (
            z
            for z in range(2, 300)
            if pow(z, 256, p) != 1
            and len({ev(f, z) for f in polynomials}) == len(polynomials)
        ),
        None,
    )
    need(trial is not None, "control distinct fold labels")
    h = 4
    root = pow(3, (p - 1) // 1024, p)
    grid = [pow(root, j, p) for j in range(1024)]
    fibre = {a: [x for x in grid if pow(x, h, p) == a] for a in (1, p - 1)}
    H = [1]
    for x in fibre[p - 1][: h - 1]:
        H = mul(H, [-x % p, 1])
    assigned = dict(zip(fibre[1], sorted(set(values))))
    received = []
    for x in grid:
        y = pow(x, h, p)
        u = (
            (pow(y, 66, p) + c) * pow(y, -1, p) % p
            if pow(y, 4, p) != 1
            else assigned.get(x, 0)
        )
        W = ev(H, x) * pow((y - trial) % p, -1, p) % p
        received.append((W * u % p, W))
    minimum = len(grid)
    for f, support in zip(polynomials, supports):
        value = ev(f, trial)
        quotient = [0] * (len(f) - 1)
        quotient[-1] = f[-1]
        for i in range(len(quotient) - 2, -1, -1):
            quotient[i] = (f[i + 1] + trial * quotient[i + 1]) % p
        need((f[0] + trial * quotient[0]) % p == value, "synthetic division remainder")
        sparse = [0] * (h * (len(quotient) - 1) + 1)
        for i, a in enumerate(quotient):
            sparse[h * i] = a
        message = mul(H, sparse)
        need(len(message) <= 256, "actual lifted message degree")
        hits = [
            x
            for x, (R, W) in zip(grid, received)
            if ev(message, x) == (R - value * W) % p
        ]
        intended = [
            x
            for x in grid
            if pow(x, h, p) in {roots[j] for j in support}
            or ev(H, x) == 0
            or assigned.get(x) == ev(f, 1)
        ]
        need(
            set(intended) <= set(hits) and len(set(intended)) == 67 * h,
            "ordinary, common-zero, and assigned hits",
        )
        need(
            len(hits) >= 67 * h > 65 * h - 1 and len(H) - 1 < h,
            "nonjoint root-count degrees",
        )
        minimum = min(minimum, len(hits))
    print(
        "PASS actual production-field identities: 24 locators; 6 lifted words, minimum hits",
        minimum,
        "(length-1024 structural control only)",
        flush=True,
    )


def verify(use_direct=False):
    import time

    start = time.monotonic()
    certify_prime(P)
    need(P == 42795890914497571 * 2**200 + 1, "production prime form")
    need(BOUND < P < CUTOFF < 2**256 and P > 2**254, "strict new field interval")
    need(ROOT == pow(3, (P - 1) // 2**30, P), "root value")
    need(
        pow(ROOT, 2**30, P) == 1 and pow(ROOT, 2**29, P) == P - 1,
        "exact production root order",
    )
    print("PASS complete Lucas certificate and order-2^30 root", flush=True)
    block_controls()
    tree_controls()
    choices = []
    for oldscore, w, U, opposite, Q, shape in candidates():
        ts = targets(shape)
        if min(ts) < 2 or max(ts) > 5:
            continue
        newO = full(shape)
        need(0 <= newO <= opposite, "restricted overlap contained in old overlap")
        # Reconstruct the old bound via the new two-prefix recursion with bounds off.
        need(full(shape, False) == opposite, "independent old opposite recurrence")
        choices.append((4 * U - 2 * newO - 4 * Q, w, U, newO, Q, shape))
    remaining = SLOTS
    totals, selected, seen, used = [0, 0, 0], [], set(), Counter()
    for score, w, U, opposite, Q, shape in sorted(choices, reverse=True):
        canonical, mult = orbit(targets(shape))
        need(canonical not in seen and mult == w, "distinct canonical signature orbits")
        seen.add(canonical)
        take = min(w, remaining)
        remaining -= take
        used[marks(shape)] += take
        need(score > 0 and 0 <= max(opposite, Q) <= U, "positive orbit score")
        if use_direct:
            # Ordinary arrays also recompute U and Q without the packed tree recurrence.
            for mode, want in ((RAW, U), (QUARTER, Q)):
                a, b = direct(shape[:32], mode), direct(shape[32:], mode)
                need(
                    sum(a[i] * b[SIZE - i] for i in range(SIZE + 1)) == want,
                    "direct U/Q census",
                )
            need(
                array_admitted(shape, 0, 0)[SIZE] == opposite,
                "direct bounded opposite census",
            )
        for i, v in enumerate((U, opposite, Q)):
            totals[i] += take * v
        selected.append((take, shape))
        if not remaining:
            break
    field_controls(selected[0][1])
    need(
        remaining == 0 and len(selected) == 3288 and len(choices) == 3444,
        "selected orbit counts",
    )
    need(used == {0: 1421632, 2: 151232}, "even unequal-pair counts")
    need(tuple(totals) == EXPECTED, "production incidence totals")
    covered = 4 * totals[0] - 2 * totals[1] - 4 * totals[2]
    need(
        covered == COVERED and (covered + 127) // 128 == POPULATION,
        "union and product pigeonhole",
    )
    need((POPULATION - 13) * 2**128 == CUTOFF, "strict field cutoff")
    need(4 * (FIBER - 2 * SLOTS) >= FIBER - 1, "physical site allocation")
    need(2**30 - 67 * FIBER == 792723456, "production error count")
    slope = 11772 * POPULATION + 504
    need(slope < 7056 * 2**128, "collision slope")
    need(slope * (2**126 + 14) < 7056 * (2**254 - 256), "collision lower endpoint")
    B = P // 2**128
    K = B + 14
    need(
        K <= POPULATION and 11772 * K * K + 504 * K < 7056 * (P - 256),
        "explicit-prime bad-label surplus",
    )
    print(
        "PASS selected orbits:",
        len(selected),
        "signatures:",
        SLOTS,
        "marks:",
        dict(used),
        flush=True,
    )
    print("PASS incidence totals:", *totals, flush=True)
    print("PASS covered:", covered, "product-class population:", POPULATION, flush=True)
    print("PASS strict field cutoff:", CUTOFF, "extension:", CUTOFF - BOUND, flush=True)
    print(
        "PASS explicit prime:",
        P,
        "budget:",
        B,
        "first failure <= 792723456",
        flush=True,
    )
    print(
        "PASS seconds:",
        round(time.monotonic() - start, 2),
        "ordinary arrays:",
        use_direct,
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--direct",
        action="store_true",
        help="recompute the entire selected census with ordinary arrays",
    )
    verify(parser.parse_args().direct)
