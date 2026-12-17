#!/usr/bin/env python3
"""Exclude 20 triple lines on twelve planar sites over any field.

Standard library only. All checks remain enabled under python -O.
"""

from itertools import combinations, permutations


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def sorted_triples(triples):
    return tuple(sorted(tuple(sorted(t)) for t in triples))


def star_table(system):
    table = {}
    for triple in system:
        for i, j, k in permutations(triple):
            check((i, j) not in table, ("pair reuse", triple))
            table[i, j] = k
    check(len(table) == 13 * 12, "complete system")
    return table


def models():
    first = sorted_triples(
        tuple((i + x) % 13 for x in triple)
        for i in range(13)
        for triple in ((0, 1, 4), (0, 2, 7))
    )
    old = {(0, 1, 4), (0, 2, 7), (1, 7, 9), (2, 4, 9)}
    new = {(0, 1, 7), (0, 2, 4), (1, 4, 9), (2, 7, 9)}
    check(old <= set(first), "trade")
    return first, sorted_triples((set(first) - old) | new)


def seeds(lengths):
    result = [(0, 1, 2)]
    start = 3
    for size in lengths:
        for j in range(size):
            result.append(tuple(sorted((j % 2, start + j, start + (j + 1) % size))))
        start += size
    return tuple(result)


def completions(prefix):
    left = set(combinations(range(13), 2)) - {
        e for t in prefix for e in combinations(t, 2)
    }

    def visit(chosen):
        if not left:
            yield tuple(sorted(chosen))
            return
        choices = []
        for i, j in left:
            options = [
                tuple(sorted((i, j, k)))
                for k in range(13)
                if i != k
                and j != k
                and tuple(sorted((i, k))) in left
                and tuple(sorted((j, k))) in left
            ]
            if not options:
                return
            choices.append((len(options), i, j, options))
        for t in min(choices)[-1]:
            left.difference_update(combinations(t, 2))
            yield from visit(chosen + (t,))
            left.update(combinations(t, 2))

    yield from visit(prefix)


def images(model, lengths):
    table = star_table(model)

    def grow(mapping, todo):
        if not todo:
            inv = {x: i for i, x in enumerate(mapping)}
            yield sorted_triples(tuple(inv[i] for i in t) for t in model)
            return
        size = todo[0]
        for start in set(range(13)) - set(mapping):
            cycle = [start]
            for j in range(size):
                nxt = table[mapping[j % 2], cycle[-1]]
                if nxt in cycle or nxt in mapping:
                    break
                cycle.append(nxt)
            if len(cycle) == size and nxt == start:
                yield from grow(mapping + tuple(cycle), todo[1:])

    for i, j in permutations(range(13), 2):
        yield from grow((i, j, table[i, j]), lengths)


def structure():
    first, second = models()
    for lengths, n in [((10,), 200), ((4, 6), 240)]:
        found = list(completions(seeds(lengths)))
        exact = set(found)
        a, b = (set(images(model, lengths)) for model in (first, second))
        check(len(found) == len(exact) == n, (lengths, len(found)))
        check(exact == a | b and a.isdisjoint(b), "complete model cover")
        print("Root cycles", lengths, "completions", n, "model split", len(a), len(b))
    return first, second


def automorphisms(model):
    table = star_table(model)

    def grow(mapping):
        mapping = dict(mapping)
        while True:
            if len(set(mapping.values())) != len(mapping):
                return
            previous = len(mapping)
            for i, j in combinations(list(mapping), 2):
                k = table[i, j]
                v = table[mapping[i], mapping[j]]
                if k in mapping and mapping[k] != v:
                    return
                mapping[k] = v
            if len(mapping) == previous:
                break
        if len(mapping) == 13:
            check(
                sorted_triples(tuple(mapping[i] for i in t) for t in model) == model,
                "automorphism",
            )
            yield mapping
            return
        i = min(set(range(13)) - mapping.keys())
        for v in set(range(13)) - set(mapping.values()):
            yield from grow({**mapping, i: v})

    yield from grow({})


def det(a, b, c):
    return sum(a[i] * (b[i - 2] * c[i - 1] - b[i - 1] * c[i - 2]) for i in range(3))


def frame(i):
    return {0: (1, 0, 0), 1: (0, 1, 0), 2: (0, 0, 1), i: (1, 1, 1)}


def common(a):
    d = 1 + a - a * a
    pts = {
        **frame(3),
        12: (a, 1, 1),
        6: (a, a, 1),
        8: (1, a, 1),
        11: (a * d, d, a),
        10: (d, a * d, 1),
        9: (1 + a - a * d, a * d, 1),
        5: (0, d, a),
    }
    zero = [
        (0, 3, 12),
        (2, 3, 6),
        (1, 6, 12),
        (1, 3, 8),
        (0, 6, 8),
        (2, 11, 12),
        (2, 8, 10),
        (1, 10, 11),
        (1, 2, 5),
        (0, 5, 11),
        (3, 5, 10),
        (8, 9, 12),
        (0, 9, 10),
    ]
    return pts, zero, (3, 9, 11), -(a**3) * (1 - a) ** 2 * (1 + a)


def omit_six(b):
    d = 1 + b - b * b
    A = b * b
    Q = (b - 1) * d
    pts = {
        **frame(3),
        12: (b, d, d),
        11: (b, d, b * d),
        5: (0, 1, b),
        7: (A, Q, 0),
        10: (b, b - 1 + d, b * d),
        8: (b, b - 1 + d, b),
        4: (A - Q, 0, -Q),
        9: (A * (A - Q), Q * (A - Q), -A * Q),
    }
    zero = [
        (0, 3, 12),
        (2, 11, 12),
        (1, 2, 5),
        (0, 5, 11),
        (0, 1, 7),
        (5, 7, 12),
        (1, 10, 11),
        (3, 5, 10),
        (1, 3, 8),
        (2, 8, 10),
        (7, 8, 11),
        (0, 2, 4),
        (3, 4, 7),
        (1, 4, 9),
        (2, 7, 9),
    ]
    return pts, zero, (8, 9, 12), b * (b - 1) * d


def omit_three(a):
    d = a * a - a + 1
    q = a - 1
    z = a * q
    t = a**3 - q * q
    pts = {
        **frame(6),
        12: (1, a, 1),
        11: (d, a * d, a * a),
        5: (0, d, a),
        7: (a, q, 0),
        9: (a * d, q * d, a * z),
        4: (d, 0, z),
        10: (a * d, t, a**3),
    }
    zero = [
        (1, 6, 12),
        (2, 11, 12),
        (1, 2, 5),
        (0, 5, 11),
        (0, 1, 7),
        (5, 7, 12),
        (2, 7, 9),
        (5, 6, 9),
        (0, 2, 4),
        (1, 4, 9),
        (4, 6, 11),
        (1, 10, 11),
        (6, 7, 10),
    ]
    return pts, zero, (0, 9, 10), -a * a * (a - 1) ** 2


def charts(model, index):
    group = list(automorphisms(model))
    check(len(group) == (39, 6)[index], len(group))
    cover = set()
    for chart in [common] if index == 0 else [common, omit_six, omit_three]:
        pts, zero, last, _ = chart(2)
        check(set(zero + [last]) <= set(model), ("chart lines", index, chart.__name__))
        f = frame(6 if chart == omit_three else 3)
        check(not set(combinations(f, 3)) & set(model), "frame")
        free = set(range(13)) - set(pts)
        for g in group:
            cover.update(g[i] for i in free)
        # Integer polynomial identities. Each entry has degree <=6, hence
        # determinant degree <=18. Nineteen distinct inputs suffice over Z.
        for t in range(-9, 10):
            pts, zero, last, want = chart(t)
            for line in zero + [last]:
                actual = det(*(pts[i] for i in line))
                check(
                    actual == (want if line == last else 0),
                    (chart.__name__, line, t, actual, want),
                )
        print("Model", index + 1, chart.__name__, "omitted", sorted(free))
    check(cover == set(range(13)), ("deletions", cover))
    print("Automorphisms", len(group), "deletion cover", len(cover))


if __name__ == "__main__":
    for index, model in enumerate(structure()):
        charts(model, index)
