#!/usr/bin/env python3
"""Exact certificate for a reciprocal-pole eighth-rate list on the first named prime.

See docs/research/proximity-gap/reciprocal-pole-eighth.md. The integer census
is external to Lean. No floating point, random field sampling or stored tables
are used. --controls skips the production opposite census; it still builds the pole palette.
The marked recurrence extends the coarse census in probe_named_cubic_opposite.py;
its four phase components are computed by integer Fourier characters.
"""

# SPDX-License-Identifier: MIT OR Apache-2.0
import time, argparse, resource
from functools import cache
from hashlib import sha256
from collections import Counter, defaultdict
from itertools import product
from probe_named_cubic_opposite import pack, children, PRIMES
from probe_list_quotients_transfer import certify


def cmulconj(x, y, turn):
    a, b, c = x
    d, e, f = y
    re = a * d - b * e
    im = -(a * e + b * d)
    if turn % 4 == 1:
        re, im = -im, re
    elif turn % 4 == 2:
        re, im = -re, -im
    elif turn % 4 == 3:
        re, im = im, -re
    return re, im, c * f * (-1 if turn % 2 else 1)


def add(out, key, val):
    a, b, c = out.get(key, (0, 0, 0))
    x, y, z = val
    out[key] = (a + x, b + y, c + z)


def marked(depth=7, target=1, size=36, radius=6, m=32):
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
    for residue in (0, 1) if depth < 7 else (0,):
        lhs, rhs = defaultdict(list), defaultdict(list)
        weight = 1 << (depth - 2) if depth % 2 == 0 else M // 2
        for (cost, tab), (mult, marks) in groups.items():
            x, y = defaultdict(list), defaultdict(list)
            for u, v, t, r, e, bit, n in tab:
                a, b = target - u, target - v
                if a not in (0, 1) or b not in (0, 1):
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


@cache
def patterns(depth, target, cost):
    """Differences in {-1,0,1}, prescribed path sum, and exact support size."""
    if depth == 0:
        return ((0, 0),) if target == cost == 0 else ()
    if abs(target) > depth or cost < abs(target):
        return ()
    shift = 1 << (depth - 1)
    out = []
    for d in (-1, 0, 1):
        rem = cost - abs(d)
        for cl in range(rem + 1):
            for (p, q), (r, s) in product(
                patterns(depth - 1, target - d, cl), patterns(depth - 1, target - d, rem - cl)
            ):
                out.append(
                    ((d == 1) | (p << 1) | (r << shift), (d == -1) | (q << 1) | (s << shift))
                )
    return tuple(out)


def choices(pos, neg):
    d = (pos & 1) - (neg & 1)
    return ((1, 0),) if d == 1 else ((0, 1),) if d == -1 else ((0, 0), (1, 1))


@cache
def branch(depth, pos, neg, size=36):
    """Count paths, size, root occupancy, and opposite cost capped at seven."""
    opts = choices(pos, neg)
    if depth == 1:
        return Counter({(a, b, a + b, a + b, 0): 1 for a, b in opts})
    shift = 1 << (depth - 1)
    mask = (1 << (shift - 1)) - 1
    left = branch(depth - 1, (pos >> 1) & mask, (neg >> 1) & mask, size)
    right = branch(depth - 1, pos >> shift, neg >> shift, size)
    ix, out = defaultdict(list), Counter()
    for (u, v, t, r, c), n in right.items():
        ix[u, v].append((t, r, c, n))
    for (u, v, t, r, c), n in left.items():
        for k, s, cc, nn in ix[u, v]:
            cost = min(7, c + cc + abs(r - s))
            for a, b in opts:
                if max(u + a, v + b) <= 1 and t + k + a + b <= size:
                    out[u + a, v + b, t + k + a + b, a + b, cost] += n * nn
    return out


def nodes(j):
    return [j] if j % 2 else [j] + sum((nodes(x) for x in children(j, 256)), [])


@cache
def expansion(j):
    return 0 if j % 2 else (j + sum(expansion(x) for x in children(j, 256))) % 256


NODES = nodes(64)
WEIGHTS = [expansion(j) for j in NODES]


def dot(mask, weights):
    result = 0
    while mask:
        bit = mask & -mask
        result += weights[bit.bit_length() - 1]
        mask -= bit
    return result


def pole_palette():
    """Generate all relevant patterns through twelve nonzero differences.

    Group by phase before joining the two halves. Only populations at least
    4029 can enter the advertised prefix; omitting smaller ones is harmless.
    """

    @cache
    def grouped(target, cost, side):
        out = defaultdict(list)
        weights = WEIGHTS[1:64] if side == 0 else WEIGHTS[64:]
        for p, q in patterns(6, target, cost):
            out[(dot(p, weights) - dot(q, weights)) % 256].append((p, q))
        return out

    rows = []
    for cost in range(0, 13, 2):
        for d in (-1, 0, 1):
            rem = cost - abs(d)
            for cl in range(rem + 1):
                left, right = grouped(-d, cl, 0), grouped(-d, rem - cl, 1)
                for e, ls in left.items():
                    rs = right.get((-d * WEIGHTS[0] - e) % 256, ())
                    for (p, q), (r, s) in product(ls, rs):
                        pos = (d == 1) | (p << 1) | (r << 64)
                        neg = (d == -1) | (q << 1) | (s << 64)
                        # Do not retain the root table; only its subtrees are reused.
                        counts = branch.__wrapped__(7, pos, neg)
                        mass = sum(counts[1, 1, 36, root, 7] for root in range(3))
                        if mass >= 4029:
                            assert (dot(pos, WEIGHTS) - dot(neg, WEIGHTS)) % 256 == 0
                            assert (pos & neg) == 0 and (pos | neg).bit_count() == cost
                            rows.append((mass, pos, neg))
        print("pole differences", cost, "retained", len(rows), flush=True)
    rows.sort(reverse=True)
    assert len({(p, q) for _, p, q in rows}) == len(rows)
    assert len(rows) >= 6273 and rows[6272][0] == 4029
    selected = rows[:6273]
    assert sum(m for m, _, _ in selected) == 47592000
    assert Counter((p | q).bit_count() for _, p, q in selected) == {
        0: 1,
        8: 144,
        10: 3328,
        12: 2800,
    }
    return selected


def witness(depth, pos, neg, state, j, variant=0):
    """Reconstruct one support independently from positive recurrence entries."""
    u, v, t, r, c = state
    if depth == 1:
        assert state in branch(depth, pos, neg)
        return ({j} if u else set()) | ({-j % 256} if v else set())
    shift = 1 << (depth - 1)
    mask = (1 << (shift - 1)) - 1
    lp, lq = (pos >> 1) & mask, (neg >> 1) & mask
    rp, rq = pos >> shift, neg >> shift
    candidates = []
    for a, b in choices(pos, neg):
        if a + b != r:
            continue
        for x, y in product(branch(depth - 1, lp, lq), branch(depth - 1, rp, rq)):
            if x[:2] != (u - a, v - b) or y[:2] != x[:2]:
                continue
            if x[2] + y[2] + r != t or min(7, x[4] + y[4] + abs(x[3] - y[3])) != c:
                continue
            candidates.append((a, b, x, y))
    assert candidates
    a, b, x, y = candidates[variant % len(candidates)]
    l, rr = children(j, 256)
    return (
        ({j} if a else set())
        | ({-j % 256} if b else set())
        | witness(depth - 1, lp, lq, x, l, variant // 2)
        | witness(depth - 1, rp, rq, y, rr, variant // 3)
    )


def locator(roots, p):
    out = [1]
    for z in roots:
        nxt = [0] + out
        for i, a in enumerate(out):
            nxt[i] = (nxt[i] - z * a) % p
        out = nxt
    return out


def evaluate(poly, x, p):
    value = 0
    for a in reversed(poly):
        value = (value * x + a) % p
    return value


def quotient(R, L, p):
    a = [(x - y) % p for x, y in zip(R, L)]
    q = [0] * 33
    for j in range(36, 3, -1):
        q[j - 4] = a[j]
        a[j - 3] = (a[j - 3] + a[j]) % p
        a[j] = 0
    assert a == [0] * 37 and q[32] == 0
    return q[:32]


def field_controls(selected):
    """Exact named-field identities and physical 8192-site scalar words."""
    d0 = branch(7, 0, 0)
    low = [
        (state, 0, 0) for state, n in d0.items() if state[:3] == (1, 1, 36) and state[4] <= 6 and n
    ]
    assert len(low) >= 2
    ordinary = [(witness(7, p, q, s, 64), p, q) for s, p, q in low[:2]]
    pole = []
    for _, pos, neg in selected[:3]:
        counts = branch.__wrapped__(7, pos, neg)
        state = next(s for s, n in counts.items() if s[:3] == (1, 1, 36) and s[4] == 7 and n)
        pole.append((witness(7, pos, neg, state, 64), pos, neg))
    assert len({frozenset(T) for T, _, _ in ordinary + pole}) == 5
    for p, gen in zip(PRIMES, (3, 37), strict=True):
        assert certify(p) == gen and (p - 1) % 2**30 == 0
        root = pow(gen, (p - 1) // 2**30, p)
        assert pow(root, 2**29, p) == p - 1
        n, h, gain = 8192, 32, 2
        gamma = pow(root, 2**30 // n, p)
        zeta = pow(gamma, h, p)
        assert pow(zeta, 128, p) == p - 1
        zz = [pow(zeta, j, p) for j in range(256)]
        cayley = [(1 + zz[j]) * pow(1 - zz[j], -1, p) % p for j in NODES]
        for j in NODES:
            if j % 2 == 0:
                l, r = children(j, 256)
                c = lambda i: (1 + zz[i]) * pow(1 - zz[i], -1, p) % p
                assert (c(l) + c(r) + 2 * c(j)) % p == 0
        assert [j for j in range(256) if zz[j] * (pow(zz[j], 3, p) - 1) % p == 0] == [0]
        # Every selected difference label supplies an explicit field value.
        values = [(dot(a, cayley) - dot(b, cayley)) % p for _, a, b in selected]
        assert len(values) == len(selected)
        grid = [pow(gamma, e, p) for e in range(n)]
        z1, zm = h - len(pole) * gain, len(pole) * gain - 1
        roots = [grid[256 * i] for i in range(z1)] + [grid[128 + 256 * i] for i in range(zm)]
        H = locator(roots, p)
        assert len(set(roots)) == h - 1 and len(H) == h
        hv = [evaluate(H, x, p) for x in grid]
        R = [0] * 37
        for i, a in ((0, 1), (1, 1), (2, 1), (3, -2), (36, 1)):
            R[i] = a % p
        assert evaluate(R, 1, p) == 2
        assert sum(i * a for i, a in enumerate(R)) % p == 33
        word = []
        for e in range(n):
            y = zz[e % 256]
            D = y * (pow(y, 3, p) - 1) % p
            word.append(hv[e] * evaluate(R, y, p) * pow(D, -1, p) % p if D else 0)
        polynomials = []
        for anchor, samples, start in ((128, ordinary, zm), (0, pole, z1)):
            for index, (T, pos, neg) in enumerate(samples):
                assert len(T) == 36 and not {0, 128} & T
                assert sum(expansion(j) for j in T) % 256 == 0
                L = locator((zz[j] for j in sorted(T)), p)
                Q = quotient(R, L, p)
                stat = (dot(pos, cayley) - dot(neg, cayley)) % p
                assert evaluate(L, 1, p) == 2
                assert sum(i * a for i, a in enumerate(L)) % p == (36 + stat) % p
                assert evaluate(Q, 1, p) == (-1 - stat * pow(3, -1, p)) % p
                for j in range(256):
                    y = zz[j]
                    assert (
                        evaluate(R, y, p)
                        - evaluate(L, y, p)
                        - y * (pow(y, 3, p) - 1) * evaluate(Q, y, p)
                    ) % p == 0
                for i in range(start + gain * index, start + gain * (index + 1)):
                    e = anchor + 256 * i
                    assert hv[e] != 0
                    word[e] = hv[e] * evaluate(Q, zz[anchor], p) % p
                polynomials.append(Q)
        assert len({tuple(Q) for Q in polynomials}) == 5
        for Q in polynomials:
            qv = [evaluate(Q, y, p) for y in zz]
            agreements = sum(hv[e] * qv[e % 256] % p == word[e] for e in range(n))
            assert agreements >= 37 * h - 1 + gain
            expanded = [0] * (32 * h)
            for j, q in enumerate(Q):
                for i, a in enumerate(H):
                    expanded[j * h + i] = q * a % p
            for e in range(0, n, 1024):
                assert evaluate(expanded, grid[e], p) == hv[e] * qv[e % 256] % p
        print("named field controls", gen, "words", len(polynomials), "sites", n, flush=True)


def exhaustive_controls():
    """Compare all marked populations with independent supports at orders 16 and 32."""
    import io, contextlib

    for depth in (3, 4):
        N = 1 << (depth + 1)
        m = 1 << (depth - 2)

        def children(j):
            x = (-j // 2) % N
            return x, (x + N // 2) % N

        @cache
        def supports(j, u):
            if u < 0:
                return ()
            if j % 2:
                return ((j,),) if u == 1 else ((),) if u == 0 else ()
            l, r = children(j)
            return tuple(
                ((j,) if b else ()) + x + y
                for b in (0, 1)
                for x in supports(l, u - b)
                for y in supports(r, u - b)
            )

        @cache
        def weight(j):
            return 0 if j % 2 else (j + sum(weight(x) for x in children(j))) % N

        def label(T, j):
            b = int((-j) % N in T)
            x = b + int(j in T)
            if j % 2:
                return x, b, ()
            l, r = children(j)
            a, sg, dl = label(T, l)
            c, ss, dr = label(T, r)
            return x, (sg + ss + b + a) % 2, (a - c,) + dl + dr

        cases = 0
        for u in range(1, depth + 1):
            census = defaultdict(lambda: defaultdict(Counter))
            for a, b in product(supports(N // 4, u), supports(3 * N // 4, u)):
                T = frozenset(a + b)
                _, sg, ds = label(T, N // 4)
                if sum(map(abs, ds)) > 4:
                    continue
                e = sum(weight(j) for j in T) % N // 2
                r = e % m
                census[len(T), r][ds, sg][e // m] += 1
            for size in sorted({k[0] for k in census}):
                with contextlib.redirect_stdout(io.StringIO()):
                    actual = list(marked(depth, u, size, 4, m))
                for r, h, marks in actual:
                    hh = Counter()
                    mm = [Counter() for _ in range(4)]
                    for dd in census[size, r].values():
                        w = sum(dd.values())
                        hh[w] += 1
                        for q, num in dd.items():
                            mm[q][w] += num
                    assert h == hh, (depth, u, size, r, h, hh)
                    assert marks == mm, (depth, u, size, r, marks, mm)
                    cases += 1
        print("depth", depth, "exact marked controls", cases, flush=True)


def pole_controls():
    """Directly enumerate the supports, independently of fixed-difference DP."""
    for depth in (3, 4):
        order = 1 << (depth + 1)

        @cache
        def supports(j, target):
            if target < 0:
                return ()
            if j % 2:
                return ((j,),) if target == 1 else ((),) if target == 0 else ()
            l, r = children(j, order)
            return tuple(
                ((j,) if a else ()) + x + y
                for a in (0, 1)
                for x in supports(l, target - a)
                for y in supports(r, target - a)
            )

        direct = defaultdict(Counter)
        for x, y in product(supports(order // 4, 1), supports(3 * order // 4, 1)):
            T = frozenset(x + y)

            # Leaf masks are indicators of the signed difference, not selections.
            def label(j, level):
                a, b = int(j in T), int(-j % order in T)
                if level == 1:
                    return int(a > b), int(b > a), a + b, 0
                l, r = children(j, order)
                p, q, occ, cost = label(l, level - 1)
                pp, qq, occ2, cost2 = label(r, level - 1)
                shift = 1 << (level - 1)
                return (
                    int(a > b) | (p << 1) | (pp << shift),
                    int(b > a) | (q << 1) | (qq << shift),
                    a + b,
                    min(7, cost + cost2 + abs(occ - occ2)),
                )

            pos, neg, root, cost = label(order // 4, depth)
            direct[pos, neg][1, 1, len(T), root, cost] += 1
        count = 0
        # Enumerating all path-zero differences also tests patterns with no support.
        for cost in range((1 << depth)):
            for pos, neg in patterns(depth, 0, cost):
                expected = direct[pos, neg]
                actual = Counter(
                    {s: n for s, n in branch(depth, pos, neg, order).items() if s[:2] == (1, 1)}
                )
                assert actual == expected, (depth, pos, neg, actual, expected)
                count += sum(expected.values())
        assert count == sum(sum(c.values()) for c in direct.values())
        print("order", order, "direct pole supports", count, flush=True)


def verify(controls_only=False):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    resource.setrlimit(resource.RLIMIT_AS, (12 * 1024**3, 12 * 1024**3))
    exhaustive_controls()
    pole_controls()
    selected = pole_palette()
    field_controls(selected)
    if controls_only:
        return
    ((residue, hist, marks),) = marked()
    assert residue == 0
    from probe_named_cubic_opposite import populations

    assert hist == populations(7, 1, 36, 6, 32, 0)
    print(
        "independent coarse histogram matched",
        sha256(repr(sorted(hist.items())).encode()).hexdigest(),
        flush=True,
    )
    assert (len(hist), sum(hist.values()), sum(w * c for w, c in hist.items())) == (
        7308,
        53241886,
        50019434710,
    )
    assert [sum(a.values()) for a in marks] == [12504151162, 12504776753, 12505730042, 12504776753]
    opposite = sum(marks[0][w] for w in hist if w > 16360)
    labels = sum(c for w, c in hist.items() if w > 16360)
    assert (labels, opposite) == (155046, 1027213354)
    pole = sum(m for m, _, _ in selected)
    h, gain = 2**22, 26
    assert (labels + len(selected)) * gain == 4194294 <= h + 1
    assert len(selected) * gain == 163098 <= h
    assert labels * gain == 4031196 <= h - len(selected) * gain + 1
    assert 31 * h + h - 1 == 2**27 - 1
    assert opposite + pole == 1074805354 > PRIMES[0] // 2**128 == 2**30
    assert 2**30 - (37 * h - 1 + gain) == 918552551
    print(
        "CERTIFIED",
        opposite + pole,
        "messages;",
        918552551,
        "errors; excess",
        opposite + pole - 2**30,
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true", help="skip the large marked census")
    verify(parser.parse_args().controls)
