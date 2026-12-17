#!/usr/bin/env python3
"""Exact grouped basis-product checks. Standard library only; no float arithmetic.

Run: python3 -B scripts/probes/probe_pp26_matroidrank.py
The general theorem is a written proof in pp26-matroidrank.md. Finite
matrix checks here are computational evidence, not Lean kernel proofs.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run the verifier without -O or -OO to keep its checks enabled.")

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = 154095187621958656428822154526901524485


def rank(rows, p):
    pivots = {}
    for row in rows:
        v = [x % p for x in row]
        for j, u in sorted(pivots.items()):
            if v[j]:
                c = v[j]
                v = [(x - c * y) % p for x, y in zip(v, u)]
        j = next((j for j, x in enumerate(v) if x), None)
        if j is not None:
            z = pow(v[j], -1, p)
            pivots[j] = [x * z % p for x in v]
    return len(pivots)


def rank_table(groups, p):
    return tuple(
        rank([v for a, g in enumerate(groups) if mask >> a & 1 for v in g], p)
        for mask in range(1 << len(groups))
    )


def contraction(tab, a):
    # A generic nonzero vector in the span of group a, not one chosen column.
    assert tab[1 << a] > 0
    return tuple(min(tab[m], tab[m | 1 << a] - 1) for m in range(len(tab)))


def deletion(tab, a):
    n = (len(tab) - 1).bit_length()
    return tuple(tab[(m & ((1 << a) - 1)) | ((m >> a) << (a + 1))] for m in range(1 << (n - 1)))


@lru_cache(None)
def recurrence(tab, k, reverse=False):
    r = tab[-1]
    if not r or not k:
        return 1
    active = [a for a in range((len(tab) - 1).bit_length()) if tab[1 << a]]
    a = active[-1] if reverse else active[0]
    ans = recurrence(contraction(tab, a), k, reverse)
    if tab[(len(tab) - 1) ^ (1 << a)] == r:
        ans += recurrence(deletion(tab, a), k - 1, reverse)
    return ans


def local_hilbert_dimension(tab, k):
    """Closed finite formula from deletion losses on sets of size at most k.

    polynomials[S] is C_S(z), supported below deletion_loss(S). The
    coefficients may be negative; keeping their signs is essential.
    """
    r, n = tab[-1], (len(tab) - 1).bit_length()
    full = (1 << n) - 1
    polynomials = {}
    cost = 0
    for size in range(1, min(n, k) + 1):
        for ss in combinations(range(n), size):
            mask = sum(1 << a for a in ss)
            d = r - tab[full ^ mask]
            coeffs = [comb(j + size - 1, size - 1) for j in range(d)]
            sub = (mask - 1) & mask
            while sub:
                if sub in polynomials:
                    transverse = size - sub.bit_count()
                    for i, c in enumerate(polynomials[sub]):
                        for j in range(i, d):
                            coeffs[j] -= c * comb(j - i + transverse - 1, transverse - 1)
                sub = (sub - 1) & mask
            if d:
                polynomials[mask] = coeffs
                cost += sum(c * comb(r - j + k - size, k - size) for j, c in enumerate(coeffs))
    return comb(r + k, k) - cost


def cubic_closed_dimension(tab):
    r, n = tab[-1], (len(tab) - 1).bit_length()
    full = (1 << n) - 1
    loss = lambda ss: r - tab[full ^ sum(1 << a for a in ss)]
    assert all(loss((a,)) == 0 for a in range(n))
    answer = comb(r + 3, 3)
    for pair in combinations(range(n), 2):
        m = loss(pair)
        numerator = m * (m + 1) * (3 * r - 2 * m + 5)
        assert numerator % 6 == 0
        answer -= numerator // 6
    for triple in combinations(range(n), 3):
        d = loss(triple)
        answer -= comb(d + 2, 3)
        for pair in combinations(triple, 2):
            m = loss(pair)
            numerator = m * (m + 1) * (3 * d - 2 * m + 2)
            assert numerator % 6 == 0
            answer += numerator // 6
    return answer


def basis_exponents(groups, p):
    cols = [(a, v) for a, g in enumerate(groups) for v in g]
    r = rank([v for _, v in cols], p)
    answer = set()
    for inds in combinations(range(len(cols)), r):
        if rank([cols[j][1] for j in inds], p) != r:
            continue
        e = [0] * len(groups)
        for j in inds:
            e[cols[j][0]] += 1
        answer.add(tuple(e))
    return answer


def multiply(poly, linear, p):
    out = {}
    for exp, c in poly.items():
        for j, b in enumerate(linear):
            if not b:
                continue
            ee = list(exp)
            ee[j] += 1
            ee = tuple(ee)
            out[ee] = (out.get(ee, 0) + c * b) % p
    return {e: c for e, c in out.items() if c}


def product_polynomial(exp, forms, p):
    poly = {(0,) * len(forms[0]): 1}
    for a, n in enumerate(exp):
        for _ in range(n):
            poly = multiply(poly, forms[a], p)
    return poly


def product_rank(bases, forms, p):
    polys = [product_polynomial(b, forms, p) for b in bases]
    keys = sorted(set().union(*(set(poly) for poly in polys)))
    return rank([[poly.get(e, 0) for e in keys] for poly in polys], p)


def quotient_histogram(bases):
    # Independent monomial calculation: lexicographic linear quotient sizes.
    hist = Counter()
    for b in bases:
        q = 0
        for i in range(len(b)):
            for j in range(i + 1, len(b)):
                if b[j]:
                    c = list(b)
                    c[i] += 1
                    c[j] -= 1
                    if tuple(c) in bases:
                        q += 1
                        break
        hist[q] += 1
    return hist


def monomials(total, variables):
    if variables == 1:
        return [(total,)]
    return [(i,) + rest for i in range(total + 1) for rest in monomials(total - i, variables - 1)]


def inverse(matrix, p):
    n = len(matrix)
    a = [[x % p for x in row] + [int(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        t = next(t for t in range(j, n) if a[t][j])
        a[j], a[t] = a[t], a[j]
        z = pow(a[j][j], -1, p)
        a[j] = [x * z % p for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                c = a[i][j]
                a[i] = [(x - c * y) % p for x, y in zip(a[i], a[j])]
    return [row[n:] for row in a]


def ideal_dimension(tab, forms, p):
    """Independent exact equations for intersection (ell_S)^deletion_loss(S)."""
    k = len(forms[0]) - 1
    r, n = tab[-1], len(forms)
    mons = monomials(r, k + 1)
    constraints = []
    full = (1 << n) - 1
    for size in range(1, min(k, n) + 1):
        for ss in combinations(range(n), size):
            mask = sum(1 << a for a in ss)
            d = r - tab[full ^ mask]
            if not d:
                continue
            # A proper-subset constraint of equal order already implies this one.
            if any(r - tab[full ^ (mask ^ (1 << a))] == d for a in ss):
                continue
            coordinates = [forms[a] for a in ss]
            for j in range(k + 1):
                v = [int(i == j) for i in range(k + 1)]
                if rank(coordinates + [v], p) > len(coordinates):
                    coordinates.append(v)
            assert len(coordinates) == k + 1
            inv = inverse(coordinates, p)
            # y=coordinates*x; x=inv*y. Low transverse y-degree must vanish.
            expanded = [product_polynomial(e, inv, p) for e in mons]
            low = [e for e in mons if sum(e[:size]) < d]
            constraints.extend([[poly.get(e, 0) for poly in expanded] for e in low])
    return len(mons) - rank(constraints, p)


def vandermonde_forms(n, k, p):
    assert n <= p + 1
    return [[pow(t, j, p) for j in range(k + 1)] if t < p else [0] * k + [1] for t in range(n)]


def general_position(forms, p):
    size = min(len(forms), len(forms[0]))
    return all(
        rank([forms[i] for i in ss], p) == size for ss in combinations(range(len(forms)), size)
    )


def check_configuration(groups, forms, p, check_ideal=False):
    assert general_position(forms, p)
    k, tab = len(forms[0]) - 1, rank_table(groups, p)
    bases = basis_exponents(groups, p)
    actual = product_rank(bases, forms, p)
    predicted = recurrence(tab, k)
    assert actual == predicted == recurrence(tab, k, True), (groups, forms, p, actual, predicted)
    assert actual == local_hilbert_dimension(tab, k)
    if k == 3 and all(tab[(len(tab) - 1) ^ (1 << a)] == tab[-1] for a in range(len(groups))):
        assert actual == cubic_closed_dimension(tab)
    hist = quotient_histogram(bases)
    assert actual == sum(v for q, v in hist.items() if q <= k)
    if check_ideal:
        assert actual == ideal_dimension(tab, forms, p)
    n, r = len(groups), tab[-1]
    full = (1 << n) - 1
    if all(
        tab[full ^ sum(1 << a for a in ss)] == r
        for size in range(1, min(k, n + 1))
        for ss in combinations(range(n), size)
    ):
        loss = sum(
            comb(r - tab[full ^ sum(1 << a for a in ss)] + k - 1, k)
            for ss in combinations(range(n), k)
        )
        assert actual == comb(r + k, k) - loss
    return actual


def varied_fat_points(k, p):
    # Two disjoint k-group blocks of respective dimensions 1 and 2.
    # Only their complete k-sets have positive top losses: 1 and 2.
    groups = [[[1, 0, 0]] for _ in range(k)]
    groups += [[[0, 1, 0], [0, 0, 1]] for _ in range(k)]
    forms = vandermonde_forms(2 * k, k, p)
    answer = check_configuration(groups, forms, p, True)
    assert answer == comb(3 + k, k) - 1 - comb(k + 1, k)
    return answer


def small_checks():
    rng = Random(20261217)
    cases = ideals = 0
    for it in range(360):
        p = [2, 3, 101, 1009, BLS][it % 5]
        n = rng.randrange(2, min(p + 1, 7) + 1)
        nominal_r, k = rng.randrange(1, 5), rng.randrange(1, 5)
        groups = []
        for _ in range(n):
            g = []
            for _ in range(rng.randrange(1, 3)):
                if it % 3 == 0:
                    j = rng.randrange(nominal_r + 1)
                    g.append([int(i == j) for i in range(nominal_r)])
                else:
                    g.append([rng.randrange(min(p, 5)) for _ in range(nominal_r)])
            groups.append(g)
        forms = vandermonde_forms(n, k, p)
        if it % 6 == 0 and p > 7:
            while True:
                forms = [[rng.randrange(p) for _ in range(k + 1)] for _ in range(n)]
                if general_position(forms, p):
                    break
        do_ideal = it < 60
        check_configuration(groups, forms, p, do_ideal)
        cases += 1
        ideals += do_ideal
    for k in (2, 3, 4):
        for p in (101, 1009, BLS):
            varied_fat_points(k, p)
            cases += 1
            ideals += 1
    # Retain a failure of the points-only formula when smaller flats carry losses.
    # Two groups both span rank three: products use just two independent forms.
    groups = [[[int(i == j) for i in range(3)] for j in range(3)] for _ in range(2)]
    forms = vandermonde_forms(2, 3, 101)
    actual = check_configuration(groups, forms, 101, True)
    assert actual == 4 and comb(6, 3) == 20
    print(f"exact matrix configurations: {cases + 1}; independent ideal checks: {ideals + 1}")
    print("negative control: cubic dimension 4, points-only expression 20")
    print("varying top multiplicities (1,2), orders 2/3/4: 6, 15, 29")


def exhaustive_checks():
    # Every ordered four-group tuple of subspaces of F_2^2, in two
    # general-position multiplier dimensions; and every such tuple over F_3
    # with binary multipliers. A group is represented by a basis of its span.
    f2 = [[], [[1, 0]], [[0, 1]], [[1, 1]], [[1, 0], [0, 1]]]
    f3 = [[], [[1, 0]], [[0, 1]], [[1, 1]], [[1, 2]], [[1, 0], [0, 1]]]
    cases = ideals = 0
    for groups in product(f2, repeat=4):
        for k in (2, 3):
            forms = [[int(i == j) for i in range(k + 1)] for j in range(k + 1)]
            if k == 2:
                forms.append([1, 1, 1])
            check_configuration(groups, forms, 2, k == 2)
            cases += 1
            ideals += k == 2
    for groups in product(f3, repeat=4):
        check_configuration(groups, vandermonde_forms(4, 1, 3), 3)
        cases += 1
    assert (cases, ideals) == (2546, 625)
    # Explicit retained example where generic contraction must NOT reduce
    # a triple loss equal to the contained pair loss.
    groups = [[[1, 0]], [[0, 1]], [[0, 1]], [[1, 0]]]
    tab = rank_table(groups, 101)
    contracted = contraction(tab, 0)
    assert tab[-1] - tab[15 ^ 6] == tab[-1] - tab[15 ^ 7] == 1
    assert contracted[-1] - contracted[15 ^ 7] == 1
    print(f"exhaustive subspace configurations: {cases}; independent ideal checks: {ideals}")


def circuit_matrix_checks():
    cases = 0
    for c in (1, 2, 3):
        for k in (3, 4):
            a, p = 3, 101
            groups = [[[int(i == j) for i in range(a)] + [0] * c] for j in range(a)]
            groups += [[[1] * a + [0] * c]]
            groups += [[[0] * a + [pow(t, j, p) for j in range(c)]] for t in range(c + k)]
            forms = vandermonde_forms(len(groups), k, p)
            answer = check_configuration(groups, forms, p)
            assert answer == circuit_residual_dimension(a + c, c, k)
            cases += 1
    print(f"actual circuit-plus-residual coefficient matrices: {cases}")


def circuit_residual_dimension(r, c, k):
    assert 0 <= c <= r and k >= 1
    return comb(c + k, k) + (r - c) * comb(c + k - 1, k - 1)


def production_checks():
    n, degree, agreements = 2**30, 2**29 - 1, 549453955
    e, gap = n - agreements, agreements - degree
    assert BLS // 2**128 == BUDGET
    assert (e, gap) == (524287869, 12583044)
    checked = 0
    table = []
    for extra in (4, 5, 6):
        row = []
        for k in (2, 3, 4):
            minima = []
            for r in range(61, 73):
                s, d = 133 - r, 133 - r + extra
                assert s <= d and e // d < gap
                top = comb(r + d + k, r)
                c = next(
                    c for c in range(r + 1) if BUDGET * circuit_residual_dimension(r, c, k) >= top
                )
                if c:
                    assert BUDGET * circuit_residual_dimension(r, c - 1, k) < top
                minima.append(c)
                checked += 1
            row.append(max(minima))
        table.append(row)
    assert table == [[4, 3, 3], [9, 5, 5], [19, 7, 6]]
    print("maximum required residual ranks across r=61..72, orders 2/3/4:", table)
    expected = [
        136028746455029057256317577063700100179,
        97574472822589881762810609074256416850,
        130530246776788905643193729760369382264,
    ]
    for (extra, k, c), cap_expected in zip(((4, 3, 3), (5, 4, 5), (6, 4, 6)), expected):
        rows = []
        for r in range(61, 73):
            a = r - c
            dim = circuit_residual_dimension(r, c, k)
            # Independent syzygy count and truncated h-polynomial convolution.
            assert dim == (a + 1) * comb(c + k, k) - a * comb(c + k - 1, k)
            h = [comb(c + j - 1, j) for j in range(k + 1)]
            assert dim == sum(h) + a * sum(h[:-1])
            top = comb(133 + extra + k, r)
            cap = top // dim
            assert cap < BUDGET
            rows.append((cap, r, dim))
        worst = max(rows)
        assert worst[0] == cap_expected
        print(f"d<=s+{extra}, order={k}, residual={c}: maximum (cap,r,local dimension)={worst}")
    # Exact large-rank obstructions: the same realizable model with c=1
    # has only kr+1 dimensions (when its residual survives k deletions).
    for r in range(61, 73):
        for k in (2, 3, 4):
            assert circuit_residual_dimension(r, 1, k) == k * r + 1
    # Robustness beyond one deleted fibre does not follow at the critical degrees.
    assert e // ((gap - 1) // 2) + 1 == 84
    assert e // ((gap - 1) // 3) + 1 == 125
    print(f"production minimal-rank comparisons: {checked}; all exact integers")
    print("PASS (written mathematical theorems plus exact computational evidence; no Lean claim)")


if __name__ == "__main__":
    small_checks()
    exhaustive_checks()
    circuit_matrix_checks()
    production_checks()
