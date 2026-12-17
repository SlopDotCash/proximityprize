#!/usr/bin/env python3
"""Check the three saturated heads in saturated-cubic-pair.md (#4780 and #4785)."""

from collections import Counter
from itertools import combinations

from probe_cubic_anchor_shortening import control, shortened
from probe_fixed_word import basis
from probe_locator_annihilator import label_ideal
from probe_locator_pencil import analyze, witnesses


def example():
    p = 65537
    xs = [pow(3, 4096*i, p) for i in range(16)]
    h = xs[4]
    assert len(set(xs)) == 16 and h*h % p == p-1
    rows = {}
    for i, x in enumerate(xs):
        w = (x-xs[0]) * (x-xs[1])
        if i < 6:
            u, v = 0, 0
        elif i < 10:
            u, v = x, 1
        elif i < 14:
            u, v = (1-h)*x, 1+h
        else:
            v = (x+3*h) * pow(3*(1+h), -1, p) % p
            u = 3*v
        rows[i] = (u*w % p, v*w % p)
    return p, xs, rows


def rank_checks(xs, rows, p):
    """No seven sites admit a joint cubic. Locate every deficient eight-set."""
    mat = [[1, x, x*x % p, pow(x, 3, p), *rows[i]] for i, x in enumerate(xs)]
    for group in combinations(mat, 7):
        assert len(basis(group, p)) >= 5
    deficient = set()
    for sites in combinations(rows, 8):
        if len(basis([mat[i] for i in sites], p)) < 6:
            deficient.add(frozenset(sites))
    return deficient


def main():
    p, xs, rows = example()
    deficient = rank_checks(xs, rows, p)
    assert len(deficient) == 15 and control(p, xs, rows, 4, 8) == 15
    h = xs[4]
    expected = {}
    for start, a, b, last in [(2, 0, 0, -3), (6, 1, 1, 3*h), (10, 1-h, 1+h, 3)]:
        core = set(range(start, start+4)) | {0, 1}
        outside = set(rows) - core
        labels = {}
        for i, x in enumerate(xs):
            w = (x-xs[0]) * (x-xs[1])
            u, v = rows[i]
            du, dv = (u-a*x*w) % p, (v-b*w) % p
            if i in core:
                assert du == dv == 0
            else:
                assert dv != 0
                labels.setdefault(-du * pow(dv, -1, p) % p, set()).add(i)
        assert labels[last % p] == {14, 15}
        assert len(labels) == 5 and set.union(*labels.values()) == outside
        assert all(len(fresh) == 2 for fresh in labels.values())
        assert not expected.keys() & labels.keys()
        expected.update({z: frozenset(core | fresh) for z, fresh in labels.items()})
    assert set(expected.values()) == deficient
    assert set(expected) == {(-3) % p, 3, 3*h % p} | set(xs[6:] + xs[:2])
    assert 6**3 * 48**2 < 2**19
    print("7-site checks 11440, 8-site checks 12870, deficient 15, sections 5+5+5")

    for anchor in ((), (0, 1), (0, 1, 2)):
        short = shortened(p, xs, rows, anchor)
        x = [xs[i] for i in short]
        u, v = zip(*short.values())
        k, t = 4-len(anchor), 8-len(anchor)
        marks, check, _ = witnesses(x, u, v, k, t, p)
        chosen = {z: sites for z, sites in expected.items() if set(anchor) <= sites}
        assert label_ideal(x, u, v, k, t, p) == Counter(chosen.keys())
        assert marks.keys() == chosen.keys()
        for z, (locator, _) in marks.items():
            assert {i for i, c in zip(short, locator) if c} == chosen[z] - set(anchor)
        result = analyze(marks, check, u, v, p)
        if k == 1:
            assert len(chosen) == 7 and result == ((2, 6, 28), (4, (1, 1, 2), [], 22, 22))
        else:
            assert len(chosen) == 15 and result == ((3, 8, 165), (4, (0, 1, 1, 1, 1), [], 119, 119))


if __name__ == "__main__":
    main()
