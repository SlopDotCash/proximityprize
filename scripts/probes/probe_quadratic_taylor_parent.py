#!/usr/bin/env python3
"""Exact common-parent rank certificates beyond support matching.

Standard library only. Integer polynomial identities and support containments
are replayed directly. Matching/cover witnesses certify the old zero-pattern
bound. This is mathematical evidence for finite blocks, not a Lean proof of
new end-to-end MCA cutoffs. The associated Lean modules prove the generic
parent inequality and normalization; production assembly remains open.
"""

from itertools import product
from probe_positive_jet_covers import PROFILES, evaluate, N, BUDGET
from probe_positive_jet_matching import maximum_matching, verify, coefficient
from probe_sponsor_mca_shortened_jets import prefix

PARENTS = {
    2: [
        (29, 15, 0, 1),
        (30, 14, 0, 2),
        (31, 13, 0, 3),
        (32, 12, 0, 4),
        (32, 13, 0, 1),
        (33, 12, 0, 2),
        (34, 11, 0, 3),
        (35, 10, 0, 4),
        (35, 11, 0, 1),
        (36, 10, 0, 2),
        (37, 9, 0, 3),
        (38, 8, 0, 4),
        (38, 9, 0, 1),
        (39, 8, 0, 2),
        (40, 7, 0, 3),
        (41, 7, 0, 1),
        (42, 6, 0, 2),
        (44, 5, 1, 1),
    ],
    4: [
        (22, 21, 0, 1),
        (23, 20, 0, 2),
        (24, 19, 0, 3),
        (25, 18, 0, 4),
        (25, 19, 0, 1),
        (26, 17, 0, 5),
        (26, 18, 0, 2),
        (27, 17, 0, 3),
        (28, 16, 0, 4),
        (28, 17, 0, 1),
        (29, 15, 0, 5),
        (29, 16, 0, 2),
        (30, 14, 0, 6),
        (30, 15, 0, 3),
        (31, 14, 0, 4),
        (31, 15, 0, 1),
        (32, 13, 0, 5),
        (32, 14, 0, 2),
        (33, 13, 0, 3),
        (34, 12, 0, 4),
        (34, 13, 0, 1),
        (35, 12, 0, 2),
        (36, 11, 0, 3),
        (37, 11, 0, 1),
        (38, 10, 0, 2),
        (40, 9, 0, 1),
    ],
    8: [
        (27, 20, 0, 1),
        (28, 19, 0, 2),
        (29, 18, 0, 3),
        (30, 18, 0, 1),
        (31, 17, 0, 2),
        (32, 16, 0, 3),
        (33, 16, 0, 1),
        (34, 15, 0, 2),
        (36, 14, 0, 1),
    ],
    16: [],
}
EXPECTED = {
    2: (66006, 739152568),
    4: (99940, 497168121),
    8: (111419, 334402511),
    16: (137477, 225774454),
}


def multiply(p, q):
    result = {}
    for a, x in p.items():
        for b, y in q.items():
            key = tuple(u + v for u, v in zip(a, b))
            result[key] = result.get(key, 0) + x * y
    return {e: c for e, c in result.items() if c}


def power(p, n):
    result = {(0, 0, 0): 1}
    for _ in range(n):
        result = multiply(result, p)
    return result


Q = {(1, 1, 0): 1, (1, 0, 1): 1, (0, 2, 0): -1}
IMAGE = {(1, 0, 1): 1, (0, 1, 1): 1, (0, 2, 0): -1}


def substitute(p):
    variables = [{(1, 0, 0): 1, (0, 1, 0): -1, (0, 0, 1): 1}, {(1, 0, 0): 1}, {(0, 1, 0): 1}]
    result = {}
    for e, c in p.items():
        term = {(0, 0, 0): c}
        for v, n in zip(variables, e):
            term = multiply(term, power(v, n))
        for a, d in term.items():
            result[a] = result.get(a, 0) + d
    return {e: c for e, c in result.items() if c}


def residuals(t, lo, w, fs, i, j):
    n = t - i - 2 * j
    if n < 0:
        return set()
    result = set()
    for b in range(max(0, len(fs) - i - j)):
        lower = max(0, lo - 2 * b - 2 * i - j)
        upper = min(
            n - b, w - 2 * b - 2 * i - 2 * j, min(fs[b + i + s] - 2 * (j - s) for s in range(j + 1))
        )
        result.update((n - a - b, a, b) for a in range(lower, upper + 1))
    return result


def source(t, lo, w, fs):
    return {
        (t - a - b, a, b)
        for b, f in enumerate(fs)
        for a in range(max(0, min(f, t - b) + 1))
        if lo <= a + 2 * b <= w
    }


def parent_bound(t, lo, hi, w, fs, i, j):
    s = source(t, lo, w, fs)
    u = residuals(t, lo, w, fs, i, j)
    p = multiply({(0, 0, i): 1}, power(Q, j))
    # Independently expand every parent multiple, rather than trusting the
    # inequality formula used to select U. Characteristic reduction can only
    # remove terms, so containment holds over every field.
    assert all(set(multiply(p, {e: 1})) <= s for e in u)
    transformed = substitute(p)
    assert all(b + 2 * e >= i + 2 * j for _, b, e in transformed)
    n = t - i - 2 * j
    r = 0 if n < 0 else prefix(n, hi - i - 2 * j)
    assert r == sum(
        b + 2 * e < hi - i - 2 * j for e in range(max(0, n + 1)) for b in range(n - e + 1)
    )
    return len(s) - len(u) + r, len(u), r


def support_witness(t, outlo, hi, columns):
    rows = [(b, e) for e in range(t + 1) for b in range(t - e + 1) if outlo <= b + 2 * e < hi]
    edges = [
        [r for r, (v, e) in enumerate(rows) if v >= b and t - v - e >= a] for _, a, b in columns
    ]
    return verify(edges, len(rows), *maximum_matching(edges, len(rows)))


def modular_rank(matrix, p):
    a = [[x % p for x in row] for row in matrix]
    rank = 0
    for c in range(len(a[0]) if a else 0):
        pivot = next((r for r in range(rank, len(a)) if a[r][c]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        inverse = pow(a[rank][c], -1, p)
        a[rank] = [(x * inverse) % p for x in a[rank]]
        for r in range(rank + 1, len(a)):
            q = a[r][c]
            if q:
                a[r] = [(x - q * y) % p for x, y in zip(a[r], a[rank])]
        rank += 1
    return rank


def boundaries():
    assert substitute(Q) == IMAGE
    for i, j in product(range(3), repeat=2):
        assert substitute(multiply({(0, 0, i): 1}, power(Q, j))) == multiply(
            {(0, i, 0): 1}, power(IMAGE, j)
        )
    # Empty shapes, t=0, j=0, i=0, impossible degree and displacements,
    # nonmonotone caps, and small characteristics including 2 and 3.
    for t, fs, lo, hi, i, j in product(
        range(5), [[], [0], [3, 1, 0], [0, 2]], range(4), range(5), range(2), range(2)
    ):
        w = 4
        bound, _, _ = parent_bound(t, lo, hi, w, fs, i, j)
        s = sorted(source(t, lo, w, fs))
        rows = [(b, e) for e in range(t + 1) for b in range(t - e + 1) if b + 2 * e < hi]
        matrix = [[coefficient(t, a, b, v, e) for _, a, b in s] for v, e in rows]
        for p in [2, 3, 101]:
            assert modular_rank(matrix, p) <= bound


def profile(profile):
    rate, agreement, m, w, cut, fs, caps, *old = profile
    picks = {(t, z): (i, j) for t, z, i, j in PARENTS[rate]}
    ranks, old_sum, improvements = [], 0, 0
    for t in range(caps[0] + 1):
        total = 0
        for z in range(w + m):
            lo, outlo, hi = max(w - z, 0), max(w - z - t, 0), max(w + m - z - t, 0)
            s = source(t, lo, w, fs)
            base = min(len(s), prefix(t, hi) - prefix(t, outlo))
            for b in range(min(t, len(fs)) + 1):
                base = min(
                    base,
                    sum(v < b for _, _, v in s) + prefix(t - b, hi - b) - prefix(t - b, outlo - b),
                )
            best = base
            if (t, z) in picks:
                i, j = picks[t, z]
                best, k, r = parent_bound(t, lo, hi, w, fs, i, j)
                assert best < base == support_witness(t, outlo, hi, sorted(s))
                improvements += 1
                if rate == 4 and (t, z) == (28, 16):
                    rows = [
                        (b, e)
                        for e in range(t + 1)
                        for b in range(t - e + 1)
                        if outlo <= b + 2 * e < hi
                    ]
                    mat = [[coefficient(t, a, b, v, e) for _, a, b in sorted(s)] for v, e in rows]
                    rank101 = modular_rank(mat, 101)
                    assert rank101 <= best
                    print(
                        f"strict block: columns={len(s)} matching={base} "
                        f"parent_upper={best} residual={k},{r} rank_F101={rank101}",
                        flush=True,
                    )
            old_sum += base
            total += best
        ranks.append(total)
    assert old_sum == old[2]
    expected_rank, candidate = EXPECTED[rate]
    assert sum(ranks) == expected_rank
    result = evaluate(rate, candidate, m, w, cut, fs, caps, ranks)
    adjacent = evaluate(rate, candidate - 1, m, w, cut, fs, caps, ranks)
    assert result[-1] <= BUDGET < adjacent[-1]
    print(
        f"rate=1/{rate} old_rank={old_sum} parent_rank={sum(ranks)} "
        f"improved_blocks={improvements} candidate_safe={N - candidate} "
        f"candidate_gain={agreement - candidate} H,dim,rank,surplus,charge={result}",
        flush=True,
    )


def main():
    boundaries()
    for p in PROFILES:
        profile(p)
    print(
        "PASS: integer identities, parent containment, matching witnesses, boundaries, four grids"
    )
    print(
        "LIMIT: new MCA cutoffs are arithmetic candidates; Lean production assembly is unfinished"
    )


if __name__ == "__main__":
    main()
