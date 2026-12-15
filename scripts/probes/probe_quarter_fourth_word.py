"""Check the first-prime quarter-rate decision reduction.

Integer profiles are necessary conditions. Small-field checks exercise the
polynomial and allocation arguments and do not imply existence on the large grid.
Run with standard Python 3, with assertions enabled.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from itertools import combinations, product

N = 1 << 30
D = N // 4 - 2
d = D + 1
t_min = 592794966


def local():
    # Test arbitrary fold values, including numerator and denominator both zero.
    # A primary index is in the support precisely when its scalar equals owner.
    count = 0
    for a, b, c, owner, numerator, denominator in product(range(4), repeat=6):
        vals = (a, b, c)
        k = vals.count(owner)
        fold = numerator == denominator * owner
        j = k + fold
        raw = []
        orders = []
        for i, f in enumerate(vals):
            delta = vals[i - 2] - vals[i - 1]
            gap = numerator - denominator * f
            raw.append(delta * gap)
            orders.append(int(delta == 0) + int(gap == 0))
        assert sum(raw) == 0
        assert min(orders) >= max(0, j - 2)
        assert j != 2 or 0 in raw
        assert 2 * (j == 2) + 3 * max(0, j - 2) + j * (j - 1) // 2 + 3 == (
            3 * j + 3 * (j in (0, 4))
        )
        slot = len(set(vals)) if k == 0 else int(k != 3)
        allowance = {1: 6, 2: 5, 3: 3}[len(set(vals))]
        assert 2 * k + slot <= allowance
        count += 1
    print("site configurations", count)


def endpoints():
    T = t_min - 1
    assert N - 2046 - 2 * (N - t_min + 1) > 2048
    for hits, degree in [(4 * T + 1, 2 * d - 1), (4 * T, 2 * D)]:
        score = 3 * hits - 3 * N - 6 * degree
        assert score >= 671088657
        assert score - (6 * T - 2 * N - 3 * D) >= 67108877
        assert degree - hits + 2 * N == 313174696
    assert 5 * T - 2 * N - 3 * D == 11184815
    assert 5 * t_min - 3 - 2 * N - 3 * d + 1 == 11184815
    assert 8 * t_min - 2 * N - 7 * d - 2 == 715827893

    # Find the last agreement count passing the necessary constraints
    # independently of the displayed closed form, with r even.
    def can_pass(t):
        r = 3 * (t - 1) - 2 * (N - t) - 3 * d
        r += r % 2
        h = r // 2
        x = 3 * (t - 1) - N - 3 * h
        z = N - x - r - h
        return r + (t - h - z) < d

    lo, hi = t_min, N - 447392428
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if can_pass(mid):
            lo = mid
        else:
            hi = mid - 1
    assert can_pass(lo) and not can_pass(lo + 1)
    assert lo == (6 * N + 5 * d + 7) // 13 == 598817555
    assert N - lo == 474924269
    print("first surviving count for a single fold", N - lo)

    def split(m):
        return [(m + i) // 3 for i in range(3)]

    # Demonstrate why the scalar inequalities alone cannot decide the next step.
    for t, r in [(lo, 41297760), (t_min, 67108860), (t_min, 11184814)]:
        h = r // 2
        x = 3 * (t - 1) - N - 3 * h
        p = split(x)  # pairs indexed by the omitted head
        singles = [t - 1 - r - x + a for a in p]
        z = sum(singles)
        v = split(t - h - z)
        assert z + x + r + h == N == z + x + 3 * h
        assert all(0 <= v[i] <= p[i] and p[i] + r <= D for i in range(3))
        assert all(singles[i] + sum(v) - v[i] <= d for i in range(3))
        m = 2 * d - 1 - r - sum(v)
        assert d <= m <= 307582289
        assert 2 * (x - sum(v) + z) - 3 * m >= 715827893
        print("counts only", {"t": t, "r": r, "singles": singles, "doubles": v, "degree_cap": m})

    # Tight numerical example in the two-label branch, without field data.
    ell = 5592407
    h = g = 2 * ell
    r = 2 * h + 1
    x = 3 * T - N + h - 2 * r
    z = N - x - r - h
    v = T - ell - z
    assert z + 2 * v == 3 * D and 0 <= v <= x and x + 3 * r <= 3 * D
    assert 2 * h + g - 3 * ell == 16777221


def first_step():
    # Exhaust the four units of slack, then distribute any single
    # deficiency or single ownership among the actual named indices.
    T = N - 469762049 - 1
    assert 6 * D - 8 * T + 3 * N == 4
    edges = list(combinations(range(4), 2))
    seen = 0
    for excess, holes, single, quad, missing in product(range(5), repeat=5):
        if holes == 0 or 2 * excess + 3 * holes + single + quad + missing != 4:
            continue
        assert excess == 0 and holes == 1
        v3 = 4 * T - 2 * N + 2 * holes + single - 2 * quad
        v2 = N - holes - single - v3 - quad
        m = 2 * D - v3 - 2 * quad
        assert m + single == 268435458 and 3 * m - v2 == missing < 2
        for owner in (range(4) if single else [None]):
            for edge in (edges if missing else [()]):
                removed = []
                for i in range(4):
                    incident = sum(D - (e == edge) for e in edges if i in e)
                    omit = T - (owner == i) + v3 + 2 * quad - incident
                    if (not edge or i in edge) and owner != i:
                        assert D - omit - quad == 201326591
                        removed.append(omit + quad)
                assert len(removed) >= 2
                assert D - sum(removed[:2]) + quad == 134217728 + quad
                seen += 1
    assert seen == 11
    print("first four-head profiles", seen)


def promotions():
    count = 0
    for h in range(13):
        for g in range(h + 1):
            capacities = [4] * g + [3] * (h - g)
            for ell in range(h + 1):
                for chosen in combinations(range(h), ell):
                    surplus = sum(q - 1 for i, q in enumerate(capacities) if i not in chosen)
                    assert surplus >= 2 * (h - ell)
                    if all(i < g for i in chosen):
                        assert surplus == 2 * h + g - 3 * ell
                    count += 1
    print("hole promotions", count)


def reconstruction():
    # Exercise the hole construction with the first coordinate prescribed.
    # Every permutation of omitted/owned primary blocks is allowed.
    p = 101
    checked = 0
    for B, Q in [(0, 1), (1, 1), (6, 1), (1, 9)]:
        values = (1, 3, 7)
        for first in range(p):
            if first in {B * f % p for f in values}:
                continue
            for previous in [set(range(1, 25)), set(range(71, 100))]:
                for second in range(p):
                    if (B * second - Q * first) % p == 0:
                        continue
                    if any((second - Q * f) % p == 0 for f in values):
                        continue
                    labels = [(B * f - first) * pow(second - Q * f, -1, p) % p for f in values]
                    if not previous.isdisjoint(labels):
                        continue
                    assert 0 not in labels and len(set(labels)) == 3
                    for f, label in zip(values, labels):
                        assert (first + label * second - (B + label * Q) * f) % p == 0
                    checked += 1
                    break
                else:
                    raise AssertionError("hole assignment failed")
    print("prescribed holes", checked)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    local()
    endpoints()
    first_step()
    promotions()
    reconstruction()
