#!/usr/bin/env python3
"""Third reserved fibre for the named eighth-rate reciprocal-pole lists.

Exact grouped census, direct small-support controls, and named-field word tests.
See docs/research/proximity-gap/quarter-fibre-reserve.md for proof and scope.
No input tables, stored certificates, floating point, or random choices are used.
"""

import argparse
import contextlib
import io
import resource
import time
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from hashlib import sha256
from reciprocal_pole_eighth import (
    pack,
    cmulconj,
    add,
    patterns,
    branch,
    witness,
    children,
    expansion,
    dot,
    WEIGHTS,
    NODES,
    PRIMES,
    certify,
    locator,
    evaluate,
    quotient,
)


def reserved_marked(depth=7, target=1, size=36, radius=6, m=32):
    start = time.time()
    M = 4 * m
    leaf = tuple((a, b, a + b, a + b, 0, b, 1) for a, b in product(range(2), repeat=2))
    groups = {(0, leaf): (1, {row[:-1]: (1, 0, 1) for row in leaf})}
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
                                add(outmark[diff], key, cmulconj(mark, mark2, phase // m))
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
        print("level", level, "groups", len(groups), "time", time.time() - start, flush=True)
    for residue in (0, 1):
        lhs, rhs = defaultdict(list), defaultdict(list)
        weight = 1 << (depth - 2) if depth % 2 == 0 else M // 2
        for (cost, tab), (mult, marks) in groups.items():
            x, y = defaultdict(list), defaultdict(list)
            for u, v, t, r, e, bit, n in tab:
                a, b = target - u, target - v
                if a != 0 or b not in (0, 1):
                    continue
                mark = marks[u, v, t, r, e, bit]
                x[u, v, t, e].append((r, (bit + b + r) % 2, n, mark, e))
                phase = ((a - b) * weight + 3 * e - residue) % m
                y[u, v, size - t - a - b, phase].append((r, bit, n, mark, e))
            lhs[cost].append((mult, x))
            rhs[cost].append((mult, y))
        hist = Counter()
        marksout = [Counter() for _ in range(4)]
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
                            add(mm, label, cmulconj(z, zz, phase // m))
                    for label, w in counts.items():
                        mult = mx * my
                        hist[w] += mult
                        a, b, c = mm[label]
                        total = w * mult
                        vals = (
                            total + c + 2 * a,
                            total - c + 2 * b,
                            total + c - 2 * a,
                            total - c - 2 * b,
                        )
                        assert all(v >= 0 and v % 4 == 0 for v in vals)
                        for q, val in enumerate(vals):
                            marksout[q][w] += val // 4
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
            "time",
            time.time() - start,
            flush=True,
        )
        yield residue, hist, marksout


def pole_census(depth=7, size=36, cutoff=7, *, avoid_eighth=False):
    # The eight-fibre construction only uses pole patterns of cost at most 16.
    DEPTH, SIZE, LIMIT = depth, size, min(size, 16) if avoid_eighth else size
    BITS, MOD = 1 << (depth + 1), 1 << depth
    MASK, DIGIT = (1 << (BITS * MOD)) - 1, (1 << BITS) - 1

    def unpack(v):
        out = {}
        while v:
            bit = v & -v
            i = (bit.bit_length() - 1) // BITS
            x = (v >> (i * BITS)) & DIGIT
            out[i] = x
            v -= x << (i * BITS)
        return out

    def perm(v, a):
        return sum(x << (BITS * (i * a % MOD)) for i, x in unpack(v).items())

    def shift(v, a):
        a %= MOD
        if not a:
            return v
        return ((v << (a * BITS)) & MASK) + (v >> ((MOD - a) * BITS))

    def conv(x, y):
        p = x * y
        return (p & MASK) + (p >> (BITS * MOD))

    # At most 3^(2^depth-1) difference patterns can contribute to any digit.
    # Child products and subsequent sums stay below this global bound.
    assert 3 ** ((1 << depth) - 1) < (1 << BITS)
    test_x = 2 + (3 << (BITS * (MOD - 1)))
    test_y = 5 + (7 << BITS)
    assert unpack(conv(test_x, test_y)) == {0: 31, 1: 14, MOD - 1: 15}
    assert unpack(perm(test_x, -1)) == {0: 2, 1: 3}
    assert unpack(shift(test_x, 1)) == {1: 2, 0: 3}

    def pack(c):
        return tuple(sorted((*s, n) for s, n in c.items()))

    def tablejoin(x, y, opts, level):
        out = Counter()
        for u, v in x.keys() & y.keys():
            for t, r, c, n in x[u, v]:
                for tt, rr, cc, nn in y[u, v]:
                    for a, b in opts:
                        if (
                            max(u + a, v + b) > 1
                            or min(u + a, v + b) + DEPTH - level < 1
                            or t + tt + a + b > SIZE
                        ):
                            continue
                        out[
                            u + a, v + b, t + tt + a + b, a + b, min(cutoff, c + cc + abs(r - rr))
                        ] += n * nn
        return pack(out)

    G = {}
    for d in (-1, 0, 1):
        opts = [(a, b) for a, b in product(range(2), repeat=2) if a - b == d]
        G[abs(d), pack(Counter({(a, b, a + b, a + b, 0): 1 for a, b in opts}))] = 1
    st = time.time()
    for level in range(2, DEPTH + 1):
        by = defaultdict(list)
        scale = (1 << (DEPTH + 2 - level)) - 1
        for (cost, tab), ph in G.items():
            ix = defaultdict(list)
            for u, v, t, r, c, n in tab:
                ix[u, v].append((t, r, c, n))
            by[cost].append((ix, perm(ph, -1), perm(ph, scale)))
        new = defaultdict(int)
        weight = 1 << (level - 2) if level % 2 == 0 else MOD // 2
        final = defaultdict(Counter)
        for i, left in by.items():
            for j, right in by.items():
                if i + j > LIMIT:
                    continue
                for x, px, _ in left:
                    for y, _, py in right:
                        if level == DEPTH:
                            masses = Counter()
                            for u, v in x.keys() & y.keys():
                                a, b = 1 - u, 1 - v
                                d = a - b
                                cost = i + j + abs(d)
                                if a not in (0, 1) or b not in (0, 1) or cost > LIMIT:
                                    continue
                                for t, r, c, n in x[u, v]:
                                    for tt, rr, cc, nn in y[u, v]:
                                        if (
                                            t + tt + a + b == SIZE
                                            and (not avoid_eighth or a == b == r == rr == 0)
                                            and c + cc + abs(r - rr) >= cutoff
                                        ):
                                            masses[d] += n * nn
                            if masses:
                                z = conv(px, py)
                                for d, mass in masses.items():
                                    for phase, m in unpack(shift(z, d * weight)).items():
                                        final[i + j + abs(d), phase][mass] += m
                            continue
                        z = None
                        for d in (-1, 0, 1):
                            cost = i + j + abs(d)
                            if cost > LIMIT:
                                continue
                            opts = [(a, b) for a, b in product(range(2), repeat=2) if a - b == d]
                            tab = tablejoin(x, y, opts, level)
                            if not tab:
                                continue
                            if z is None:
                                z = conv(px, py)
                            new[cost, tab] += shift(z, d * weight)
        G = new
        print("level", level, "groups", len(G), "time", time.time() - st, flush=True)
        if level == DEPTH:
            return dict(final)


def direct_controls(*, avoid_eighth=False):
    """All small supports, independently of either grouped recurrence."""
    cases = 0
    for depth in (3, 4):
        N, m = 1 << (depth + 1), 1 << (depth - 2)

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
                return a + b, b, (), (a - b,)
            l, r = children(j, N)
            x, s, ds, d = labels(T, l)
            y, t, es, e = labels(T, r)
            return a + b, (s + t + b + x) % 2, (x - y,) + ds + es, (a - b,) + d + e

        direct = defaultdict(lambda: defaultdict(Counter))
        poles = defaultdict(lambda: defaultdict(Counter))
        for u in range(1, depth + 1):
            for x, y in product(supports(N // 4, u), supports(3 * N // 4, u)):
                T = frozenset(x + y)
                _, sign, ds, d = labels(T, N // 4)
                e = sum(weight(j) for j in T) % N // 2
                if N // 4 not in T and sum(map(abs, ds)) <= 4:
                    direct[u, len(T), e % m][ds, sign][e // m] += 1
                eligible = not avoid_eighth or (
                    all(j % (N // 8) for j in T) and sum(map(abs, d)) <= 16
                )
                if u == 1 and eligible and sum(map(abs, ds)) >= 3:
                    poles[len(T), sum(map(abs, d)), e][d][0] += 1
            for size in sorted({s for v, s, e in direct if v == u}):
                with contextlib.redirect_stdout(io.StringIO()):
                    actual = list(reserved_marked(depth, u, size, 4, m))
                for residue, hist, marks in actual:
                    hh, mm = Counter(), [Counter() for _ in range(4)]
                    for counts in direct[u, size, residue].values():
                        w = sum(counts.values())
                        hh[w] += 1
                        for q, n in counts.items():
                            mm[q][w] += n
                    assert hist == hh and marks == mm, (depth, u, size, residue)
                    cases += 1
        for size in range(2, N - 1):
            with contextlib.redirect_stdout(io.StringIO()):
                actual = pole_census(depth, size, 3, avoid_eighth=avoid_eighth)
            expected = {}
            for (s, cost, e), classes in poles.items():
                if s == size:
                    expected[cost, e] = Counter(sum(row.values()) for row in classes.values())
            assert actual == expected, (depth, size, actual, expected)
            cases += 1
        print("direct controls", N, "complete", flush=True)
    print("small census comparisons", cases, flush=True)


def samples(phase):
    """Explicit supports in each disjoint part, without stored pattern masks."""
    out = [[], []]
    for cost in range(0, 9, 2):
        for pos, neg in patterns(7, 0, cost):
            if (dot(pos, WEIGHTS) - dot(neg, WEIGHTS)) % 256 != 2 * phase:
                continue
            counts = branch.__wrapped__(7, pos, neg)
            for group in (0, 1):
                if len(out[group]) >= 2:
                    continue
                states = [
                    s
                    for s, n in counts.items()
                    if n and s[:3] == (1, 1, 36) and s[3] == 0 and (s[4] == 7) == bool(group)
                ]
                for s in states:
                    T = witness(7, pos, neg, s, 64)
                    if all(T != row[0] for row in out[group]):
                        out[group].append((T, pos, neg))
                    if len(out[group]) == 2:
                        break
            if all(len(row) == 2 for row in out):
                return out
    raise AssertionError("missing physical witnesses")


def physical_controls():
    """One actual received word and four messages per named-field phase."""
    for phase, p, gen in zip((0, 1), PRIMES, (3, 37), strict=True):
        assert certify(p) == gen and (p - 1) % 2**30 == 0
        root = pow(gen, (p - 1) // 2**30, p)
        assert pow(root, 2**29, p) == p - 1
        n, h, gain = 8192, 32, 3
        gamma = pow(root, 2**30 // n, p)
        zeta = pow(gamma, h, p)
        zz = [pow(zeta, j, p) for j in range(256)]
        grid = [pow(gamma, j, p) for j in range(n)]
        ordinary, poles = samples(phase)
        assert len({frozenset(T) for T, _, _ in ordinary + poles}) == 4
        H = locator((grid[64 + 256 * j] for j in range(h - 1)), p)
        hv = [evaluate(H, x, p) for x in grid]
        assert sum(v == 0 for v in hv) == h - 1
        first = locator((zz[j] for j in ordinary[0][0]), p)
        rem = [first[0]] + [
            sum(first[j] for j in range(1, 37) if 1 + (j - 1) % 3 == r) % p for r in (1, 2, 3)
        ]
        R = rem + [0] * 33
        R[3] = (R[3] - 1) % p
        R[36] = 1
        word = []
        for e in range(n):
            y = zz[e % 256]
            D = y * (pow(y, 3, p) - 1) % p
            word.append(hv[e] * evaluate(R, y, p) * pow(D, -1, p) % p if D else 0)
        polynomials = []
        for anchor, rows in ((128, ordinary), (0, poles)):
            for index, (T, pos, neg) in enumerate(rows):
                assert len(T) == 36 and not {0, 64, 128} & T
                assert sum(expansion(j) for j in T) % 256 == 2 * phase
                L = locator((zz[j] for j in T), p)
                Q = quotient(R, L, p)
                assert evaluate(L, 1, p) == 2 * zz[2 * phase] % p
                cayley = [(1 + zz[j]) * pow(1 - zz[j], -1, p) % p for j in NODES]
                label = (dot(pos, cayley) - dot(neg, cayley)) % p
                assert sum(i * c for i, c in enumerate(L)) % p == zz[2 * phase] * (36 + label) % p
                for y in zz:
                    assert (
                        evaluate(R, y, p)
                        - evaluate(L, y, p)
                        - y * (pow(y, 3, p) - 1) * evaluate(Q, y, p)
                    ) % p == 0
                for j in range(gain * index, gain * (index + 1)):
                    e = anchor + 256 * j
                    assert hv[e] != 0
                    word[e] = hv[e] * evaluate(Q, zz[anchor], p) % p
                polynomials.append(Q)
        assert len({tuple(Q) for Q in polynomials}) == 4
        for Q in polynomials:
            qv = [evaluate(Q, y, p) for y in zz]
            hits = sum(hv[e] * qv[e % 256] % p == word[e] for e in range(n))
            assert hits >= 37 * h - 1 + gain
            expanded = [0] * (32 * h)
            for j, q in enumerate(Q):
                for i, a in enumerate(H):
                    expanded[j * h + i] = q * a % p
            for e in range(0, n, 1024):
                assert evaluate(expanded, grid[e], p) == hv[e] * qv[e % 256] % p
        print(
            "physical controls",
            gen,
            "phase",
            phase,
            "messages",
            len(polynomials),
            "sites",
            n,
            flush=True,
        )


def verify(controls_only=False):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    resource.setrlimit(resource.RLIMIT_AS, (12 * 1024**3, 12 * 1024**3))
    direct_controls()
    physical_controls()
    if controls_only:
        return
    poles = pole_census()
    shell = {
        c: max(w for (d, _), row in poles.items() if d == c for w in row)
        for c in sorted({d for d, _ in poles})
    }
    assert shell == {
        0: 1709248,
        4: 228912,
        6: 106588,
        8: 46792,
        10: 21744,
        12: 8700,
        14: 3684,
        16: 1664,
        18: 640,
        20: 288,
        22: 100,
        24: 42,
        26: 14,
        28: 5,
        30: 2,
        32: 1,
        34: 1,
        36: 1,
    }
    print("complete pole marginal maxima", shell, flush=True)
    # Independent ungrouped antichain count and the earlier opposite census.
    from sponsor_ceilings.new_quotient import count
    from probe_list_quotients_transfer import histogram

    total = sum(count(7, 1, t) * count(7, 1, 36 - t) for t in range(37))
    coarse = histogram(7, 36, 1, 6)
    low = sum(w * c for row in coarse for w, c in row.items())
    high = sum(w * c for row in poles.values() for w, c in row.items())
    assert total == low + high == 35031835376454
    print("independent support partition", low, high, total, flush=True)

    for phase, hist, marks in reserved_marked():
        gain, ocut, pcut, expected = (
            (36, 17784, 1046, (116468, 862588390, 116257, 225481056, 1088069446, 918552541))
            if phase == 0
            else (11, 12315, 597, (381152, 1833953895, 380756, 425852460, 2259806355, 918552566))
        )
        K = sum(c for w, c in hist.items() if w > ocut)
        O = sum(marks[0][w] for w in hist if w > ocut)
        ph = Counter()
        for (cost, e), row in poles.items():
            if e == phase and cost < 36:
                ph.update(row)
        J = sum(c for w, c in ph.items() if w > pcut)
        P = sum(w * c for w, c in ph.items() if w > pcut)
        errors = 2**30 - (37 * 2**22 - 1 + gain)
        assert (K, O, J, P, O + P, errors) == expected
        assert K * gain <= 2**22 and J * gain <= 2**22
        assert 31 * 2**22 + 2**22 - 1 < 2**27
        assert O + P > PRIMES[phase] // 2**128 == 2 ** (30 + phase)
        print(
            "CERTIFIED",
            phase + 1,
            expected,
            "gain",
            gain,
            "excess",
            O + P - 2 ** (30 + phase),
            flush=True,
        )
        print(
            "opposite histogram SHA256",
            sha256(repr(sorted(hist.items())).encode()).hexdigest(),
            flush=True,
        )
    print(
        "pole histogram SHA256",
        sha256(
            repr(sorted((key, sorted(row.items())) for key, row in poles.items())).encode()
        ).hexdigest(),
        flush=True,
    )


if __name__ == "__main__":
    # allow_abbrev=False: --con/--c must not be silently accepted as
    # --controls and run the control census under a mistyped flag.
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--controls", action="store_true")
    verify(parser.parse_args().controls)
