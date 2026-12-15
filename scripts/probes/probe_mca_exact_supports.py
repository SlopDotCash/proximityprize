"""Exact BLS hit sets and a three-colour incidence matrix of determinant p."""

import argparse
from collections import Counter, defaultdict
from math import gcd

p = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
M = 90140802657788561460829600967711568
B = p >> 128


def addition_table():
    edges = [(0, 0, 0)]
    for i in range(3):
        for j in range(3):
            if i != j:
                edges.append(tuple(int(a == i) - int(a == j) for a in range(3)))
    for i in range(254):
        u = (-2) ** i
        edges.extend(
            tuple((-2 if a == j else 1) * u for a in range(3)) for j in range(3)
        )
    pos = [-1] + [(-2) ** i for i in range(1, 254, 2) if p >> i & 1] + [(-2) ** 253] * 2
    neg = [(-2) ** i for i in range(2, 254, 2) if p >> i & 1]
    assert len(pos) == len(neg) + 1 and sum(pos) - sum(neg) == -p
    terms = [pos[0]] + [x for ab in zip(pos[1:], neg, strict=True) for x in ab]
    r = terms[0]
    names = set([0, -1] + [(-2) ** i for i in range(255)])
    a = 0
    used = set()
    for i, x in enumerate(terms[1:], 1):
        if x == (-2) ** 253:
            c = max(set(range(3)) - {a} - used)
            used.add(c)
        else:
            c = 0 if i == 132 else max(set(range(3)) - {a})
        b = 3 - a - c
        s = -r - x
        if i < len(terms) - 1:
            assert s % p not in {n % p for n in names}, (
                i,
                s,
                [n for n in names if n % p == s % p],
            )
            names.add(s)
        else:
            assert s == -p
        edges.append(tuple([r, s, x][[a, b, c].index(j)] for j in range(3)))
        r = s
        a = b
    edges = [tuple(t % p for t in e) for e in edges]
    assert all(sum(e) % p == 0 for e in edges)
    degrees = Counter((j, t) for e in edges for j, t in enumerate(e))
    assert max(degrees.values()) == 4 and len(edges) == 903 and len(degrees) == 904
    assert len(set(edges)) == 903
    assert all((j, (-2) ** i % p) in degrees for i in range(255) for j in range(3))

    assert Counter(degrees.values()) == Counter({1: 3, 2: 135, 3: 628, 4: 138})
    print("triple and label counts", len(edges), len(degrees))

    return edges, degrees


def complete_pairs(edges, degrees):
    d = degrees.copy()
    d.update(enumerate(edges[10]))
    remaining = [
        [t for (j, t), n in d.items() if j == i for _ in range(4 - n)] for i in range(3)
    ]
    assert list(map(len, remaining)) == [384, 388, 132]
    pairs = []
    for i in range(452):
        a, b, c = sorted(range(3), key=lambda j: -len(remaining[j]))
        u = remaining[a].pop()
        k = next(
            k for k, v in enumerate(remaining[b]) if (c, (-u - v) % p) not in degrees
        )
        v = remaining[b].pop(k)
        pairs.append(((a, u), (b, v)))
        d.update(pairs[-1])
    assert set(d.values()) == {4} and len(pairs) + len(edges) + 1 <= 1384

    return pairs


z = pow(7, (p - 1) // 256, p)
assert pow(z, 128, p) == p - 1


def kids(j):
    return j // 2, 128 - j // 2


def block(j):
    a, b = kids(j)
    return [j, a, b, *kids(a), *kids(b)]


def phase(T):
    return sum(T) % 512, sum(1 if j > 0 else -1 for j in T) % 4


def fill(indices):
    states = {(0, 0): set()}
    for j in sorted(indices):
        states = {
            ((a + s * j) % 512, (b + s) % 4): T | {s * j}
            for (a, b), T in states.items()
            for s in (-1, 1)
        }
    assert len(states) == 512
    return states


def complete(T, ph, states):
    a, b = phase(T)
    return T | states[(ph[0] - a) % 512, (ph[1] - b) % 4]


def modified(j, swap):
    i, *rest = block(j)
    return {128 - i if swap else i} | {s * t for s in [-1, 1] for t in rest[2:]}


def normal(j, swap):
    return {
        s * (128 - t if swap else t)
        for t, s in zip(block(j), [-1, -1, 1, 1, -1, -1, 1])
    }


def family(swap):
    L = [36, 44, 52, 100, 108, 116]
    occupied = [(128 - j if swap else j) for i in L for j in block(i)]
    assert len(set(occupied)) == 42 and 32 not in occupied
    free = fill(set(range(1, 128)) - set(occupied) - {32})
    base = []
    for pair in [(36, 116), (44, 108), (52, 100)]:
        T = {-32}
        for j in L:
            T |= (modified if j in pair else normal)(j, swap)
        base.append(T)
    assert len(set(map(phase, base))) == 1
    return base, free


def coverage():
    seed = {1, -2} | {i if i % 2 == 0 else -i for i in range(3, 25)}
    correction = fill(range(1, 25))

    def backbone(u, v):
        skip = {t for i in [u, v] for t in block(i)[1:]}
        assert min(skip) > 24 and 32 not in skip and len(skip) == 12
        return set(range(25, 128)) - skip - {32}, {-32} | {
            s * t for i in [u, v] for t in block(i)[3:] for s in [1, -1]
        }

    free, fix = backbone(100, 108)
    states = fill(free)
    for a, b in states:
        A = seed | fix | states[a, b]
        ph = phase(A)
        masks = [A]
        for i in range(3, 24, 2):
            f = {1, -2, -i, i + 1}
            masks.append((A - f) | {-j for j in f})
        for j in sorted(states[a, b]):
            masks.append(complete((A - seed - {j}) | {-j}, ph, correction))
        for u in (108, 100):
            sing, forced = backbone(u, 116)
            for s in (1, -1):
                masks.append(complete(forced | {s * t for t in sing}, ph, correction))
        assert len(masks) == 106
        covered = set()
        for i, T in enumerate(masks):
            if i >= 3:
                assert len(covered & T) >= 128
            covered |= T
        assert len(covered) == 253
        assert all(
            len(T & U) == 127 for i, T in enumerate(masks[:3]) for U in masks[:i]
        )
        yield ph, masks


powers = {j: pow(z, j, p) for i in range(1, 128) for j in (i, -i)}
D = {e: {j: pow(e - v, -1, p) for j, v in powers.items()} for e in (1, -1)}


def ev(T, e):
    return sum(D[e][j] for j in T) % p


def test_masks():
    for swap in (False, True):
        e = -1 if swap else 1
        base, free = family(swap)
        count = 0
        phases = set()
        print("base", e, phase(base[0]), [ev(T, e) for T in base])
        for ph, cover in coverage():
            phases.add(ph)
            tables = [complete(T, ph, free) for T in base]
            assert len({ev(T, e) for T in tables}) == 1
            assert len({ev(T, -e) for T in tables}) == 3
            for T in cover + tables:
                assert len(T) == 131 and 32 not in T and phase(T) == ph
            count += sum(ev(T, e) == ev(tables[0], e) for T in cover)
            assert len({ev(T, -e) for T in tables + cover[:3]}) == 6
        print(e, len(phases), count)
        assert (
            phases == {(a, b) for a in range(0, 512, 2) for b in (1, 3)} and count == 0
        )


def prod(x, y):
    n = len(x)
    z = [0] * (2 * n)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[i + j] += a * b
    return [z[i] - z[i + n] for i in range(n)]


def norm(x):
    if len(x) == 1:
        return x[0]
    a, b = x[::2], x[1::2]
    bb = prod(b, b)
    return norm([r - s for r, s in zip(prod(a, a), [-bb[-1]] + bb[:-1])])


def vec(T, e):
    # 2/(e-z^j) = e * sum_{h=0}^{ord(j)/2-1} (e z^j)^h
    v = [0] * 128
    for j in T:
        for h in range(128 // gcd(j, 256)):
            v[j * h % 128] += e ** (h + 1) * (-1 if (j * h // 128) % 2 else 1)
    return v


def sub(x, y):
    return [a - b for a, b in zip(x, y)]


def test_norms():
    for swap in (False, True):
        e = -1 if swap else 1
        T = family(swap)[0]
        assert len({actual(t, pow(z, 32, p))[0] for t in T}) == 3
        assert len({tuple(vec(t, e)) for t in T}) == 1
        a, b, c = [vec(t, -e) for t in T]
        N = [norm(sub(r, s)) for r, s in [(a, b), (b, c), (c, a)]]
        print([n // (n & -n) for n in N])
        g = gcd(gcd(*N[:2]), N[2])
        print("gcd odd", g // (g & -g))
        assert all(0 < t // (t & -t) < p for t in N)
        assert g > 0 and g // (g & -g) == 1


def count(d):
    # singleton signs recorded on internal nodes only
    if d == 0:
        return {(0, 0, 0): 1}
    vals = count(d - 1)
    out = defaultdict(int)
    for (a, b, c), x in vals.items():
        for (i, j, k), y in vals.items():
            if a != i:
                continue
            for t in (0, 1, 2):
                E = b + j + (t == 0)
                F = c + k + (t == 2)
                if E <= 7 and F <= 9:
                    out[a + t, E, F] += x * y * (4 if t == 1 and d > 1 else 1)
    return out


def budget():
    loss = sum(2 * x for (a, b, c), x in count(6).items() if a == 6 and c == b + 2)
    margin = 1710 * M - M // 2 - 3419 * loss - (p >> 128)
    assert loss == 2000708054028772179968
    assert margin == 514521524048967629323955318090419
    assert (M + 109) * (3419 * (M + 109) + 1613 + 2773 * (M + 109)) < p
    m, r, g = 2**22, 1710, 2452
    assert m - (r - 1) * g - 2448 == 1388 and m - r * g - 1356 == 28
    assert 1388 + 28 + 1 == 1417 and (256 * m - (132 * m - 1 + g)) == 520091245
    assert 5 * (1613 + 3 * 2773) + 7 * 1613 < p
    assert 253 * m + (m - 1389) + 1388 + 3419 * g + 2448 + 2773 == 256 * m
    print("loss bound, remaining margin:", loss, margin)


def minor(edges):
    # remove first two additive origins. Only unit row operations until last pivot.
    rows = []
    for e in edges:
        rows.append({(j, x): 1 for j, x in enumerate(e) if j == 2 or x})
    seen = set()
    for step in range(len(rows) - 2):
        _, i, key = min(
            (len(row), i, k)
            for i, row in enumerate(rows)
            for k, t in row.items()
            if abs(t) == 1
        )
        assert key not in seen
        seen.add(key)
        pivot = rows.pop(i)
        for row in rows:
            if key not in row:
                continue
            a = row[key] * pivot[key]
            for k, t in pivot.items():
                row[k] = row.get(k, 0) - a * t
                if not row[k]:
                    del row[k]
    assert rows.count({}) == 1
    rows.remove({})
    assert len(rows[0]) == 1 and abs(next(iter(rows[0].values()))) == p
    print(len(seen), "unit pivots, last absolute pivot = p")


def actual(T, e):
    a, b = 1, 0
    for j in T:
        f = e - pow(z, j, p)
        a, b = a * f % p, (b * f + a) % p
    return a, b


def tree(T):
    def E(j):
        return int(j in T) + int(-j in T)

    assert E(64) == 1 and 32 not in T and len(T) == 131
    for j in range(2, 128, 2):
        assert E(j // 2) == E(128 - j // 2)
    for j in range(1, 128, 2):
        h = E(j)
        while j != 64:
            j = min(2 * j, 256 - 2 * j)
            h += E(j)
        assert h == 7


def direct(edges, degrees, pairs):
    for swap in (False, True):
        e = -1 if swap else 1
        bases, free = family(swap)
        ph, cover = next(coverage())
        ts = [complete(t, ph, free) for t in bases]
        for T in ts + cover:
            tree(T)
        for u in [0, -1, 1]:
            assert len({actual(T, u)[0] for T in ts + cover}) == 1
        assert len({actual(t, e)[1] for t in ts}) == 1
        x, y, w = [
            (actual(cover[0], -e)[1] - actual(T, -e)[1]) * pow(2, -1, p) % p for T in ts
        ]
        c = [(y - w) % p, (w - x) % p, (x - y) % p]
        assert 0 not in c and (sum(c) % p) == 0
        for s in range(1, 100):
            vals = {
                (j, i): (s * [x, y, w][j] + i * pow(c[j], -1, p)) % p
                for j, i in degrees
            }
            if len(set(vals.values())) == len(vals):
                break
        assert len(set(vals.values())) == 904
        hits = Counter()
        for row in edges:
            a, b, d = [vals[j, i] for j, i in enumerate(row)]
            W = (x - y) * pow(a - b, -1, p) % p
            U = (x - W * a) % p
            assert W and (U + W * d) % p == w
            for j, l in enumerate([a, b, d]):
                hits[l] += 1
        assert (
            sum(4 - hits[l] for l in vals.values()) == 907 and max(hits.values()) == 4
        )
        print("direct locator and fold checks", e, "passed")
        hits.update(vals[j, i] for j, i in enumerate(edges[10]))
        inverse = [{v for (k, i), v in vals.items() if k == j} for j in range(3)]
        X = [x, y, w]
        for (a, i), (b, j) in pairs:
            l, r = vals[a, i], vals[b, j]
            W = (X[a] - X[b]) * pow(l - r, -1, p) % p
            U = (X[a] - l * W) % p
            assert (
                W and (X[3 - a - b] - U) * pow(W, -1, p) % p not in inverse[3 - a - b]
            )
            hits.update([l, r])
        assert set(hits.values()) == {4}
        print("all 1356 sites tested, degree four, no unintended third hit")

        extend(ts, e, vals, edges, pairs, X)


def extend(tables, e, labels, edges, pairs, pole):
    """Move 1388 common zeros to e. Cover the resulting holes in fibre 32."""
    y = pow(z, 32, p)
    raw = [actual(t, y)[0] for t in tables]
    g = pow(y * (y * y - 1), -1, p)
    fibre = [(raw[0] - v) * g % p for v in raw]
    assert len(set(fibre)) == len(set(pole)) == 3
    values = {-e: pole, y: fibre}
    nodes = list(labels)
    indices = {n: i for i, n in enumerate(nodes)}
    colours = [j for j, _ in nodes]
    scalars = list(labels.values())
    tests = [
        (-e, tuple(indices[n] for n in enumerate(row))) for row in edges + [edges[10]]
    ]
    tests += [(-e, tuple(indices[n] for n in row)) for row in pairs]

    def predict(u, row):
        i, j = row[:2]
        x, v = values[u][colours[i]], values[u][colours[j]]
        a = (scalars[i] - scalars[j]) * pow(x - v, -1, p) % p
        assert a
        return [(scalars[i] + a * (w - x)) % p for w in values[u]]

    used = set(scalars)
    avoid = used | {v for u, row in tests for v in predict(u, row)}

    def append_block(u, pattern, local, rows):
        assert len(set(local)) == len(pattern)
        start = len(scalars)
        colours.extend(pattern)
        scalars.extend(local)
        new = [tuple(start + i for i in r) for r in rows]
        predicted = {v for row in new for v in predict(u, row)}
        shift = 0
        while any((v + shift) % p in avoid for v in local) or any(
            (v + shift) % p in used for v in predicted
        ):
            shift += 1
        scalars[start:] = [(v + shift) % p for v in local]
        used.update(scalars[start:])
        avoid.update((v + shift) % p for v in predicted)
        tests.extend((u, r) for r in new)

    a, b, c = fibre
    delta = next(
        i for i in range(1, 10) if len({a, b, c, (a + i) % p, (b + i) % p}) == 5
    )
    append_block(
        y,
        [0, 1, 2, 0, 1],
        [a, b, c, (a + delta) % p, (b + delta) % p],
        [(0, 1, 2)] * 2 + [(0, 4)] * 2 + [(1, 3)] * 2 + [(2, 3), (2, 4), (3, 4)],
    )
    for u, count in ((y, 345), (-e, 7)):
        for _ in range(count):
            append_block(u, [0, 1], values[u][:2], [(0, 1)] * 4)
    assert len(set(scalars)) == len(scalars) == 1613
    assert Counter(u for u, _ in tests) == {-e: 1384, y: 1389}
    # Check the entire final label list against every test, in row coordinates.
    hits = Counter()
    for u, row in tests:
        i, j = row[:2]
        xs = values[u]
        W = (xs[colours[i]] - xs[colours[j]]) * pow(scalars[i] - scalars[j], -1, p) % p
        U = (xs[colours[i]] - W * scalars[i]) % p
        assert W
        good = {
            r for r, l in enumerate(scalars) if (U + W * l - xs[colours[r]]) % p == 0
        }
        assert good == set(row) and len(good) >= 2
        hits.update(good)
    assert len(hits) == 1613 and set(hits.values()) == {4}
    print(
        "full cover",
        e,
        len(scalars),
        "names on",
        len(tests),
        "tests, exactly four each",
    )


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    budget()
    edges, degrees = addition_table()
    pairs = complete_pairs(edges, degrees)
    minor(edges)
    test_norms()
    direct(edges, degrees, pairs)
    test_masks()


if __name__ == "__main__":
    main()
