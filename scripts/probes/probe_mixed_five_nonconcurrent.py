#!/usr/bin/env python3
"""Check the two-slot savings in mixed-five-nonconcurrent.md for #4783.

The geometric incidence and rank hypotheses are proved in the notes.
Rebuild each rectangle, then compare the graded propagation with a second
calculation that just subtracts the number of charged paths.
"""

import argparse
from math import comb

from probe_mixed_five_cuts import B, closure, price

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

KEYS = ((3, 5), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5))
CASES = {
    "013036": (69, 2100664486901323738074451556936521609),
    "013136": (70, 1487420357960659929861335958459215386),
}


def savings(r, m, ranks):
    """Record the new bounds on the *images* of contractions in degree two."""
    loss = 0
    caps = {}
    assert ranks[3][4] == 12
    for i in range(5, 9):
        # Convexity of the nullity forces equality from the two earlier cells.
        for j in (4, 5):
            step = ranks[5][j] - ranks[4][j]
            assert step == 2
            assert ranks[i][j] == ranks[5][j] + (i - 5) * step
        for j, cap in ((4, 0), (5, i - 3)):
            old = i * (j - 1) - ranks[i][j - 1]
            assert 0 <= cap <= old
            caps[i, j] = cap
            loss += (old - cap) * comb(r + m - i - j, r - i)
    return caps, loss


def propagate(r, m, ranks, width, caps):
    """Keep every positive-degree term through order m-1 without path counting."""
    terms = [[max(0, j - width * a) for a in range(m)] for j in range(m + 1)]
    for j in range(1, m + 1):
        terms[j][1] = 2 * j - ranks[2][j]
    for i in range(3, r + 1):
        for j in range(2, m + 1):
            prev = terms[j]
            child = terms[j - 1]
            term = [j, i * j - ranks[i][j]]
            term.append(prev[2] + caps.get((i, j), child[1]))
            term.extend(prev[a] + child[a - 1] for a in range(3, m))
            assert not any(term[j:])
            terms[j] = term
    return sum(terms[m])


def compressed(r, k, z):
    """Reproduce twoSlotPrice from MixedFiveCuts.lean, including truncated rows."""
    def cell(i, j):
        return comb(135 - i - j, r - i)

    def tail(i, j):
        return comb(136 - i - j, r - i + 1)

    bound = sum(comb(133 - (k + 1) * a, r - 1) for a in range(10))
    bound -= comb(131 - k, r - 2) + tail(3, 2)
    bound -= sum(tail(3, j) - tail(3, k + 5 - j) for j in range(3, 6))
    for i in range(4, 26 - k):
        bound -= tail(i, 2)
        if i >= 26 - 2 * k:
            bound += tail(i, max(3, 25 - k - i))
    bound -= cell(4, 3) + cell(4, 4) + cell((22 - k) if z else 5, 3)
    for i in range(5, 9):
        bound -= (i - 5 + z) * cell(i, 4) + (i - 4) * cell(i, 5)
    return bound


def check(code):
    stop, margin = CASES[code]
    seeds = {(i, j): i * j for i in range(1, 6) for j in range(1, 6)}
    for (i, j), digit in zip(KEYS, code, strict=True):
        seeds[i, j] -= int(digit)
    rows = []
    for r in range(64, stop + 1):
        m, s = 135 - r, 134 - r
        for k in range(7, 12):
            if k < 11 and comb(140 + k, s) <= B * comb(s + 3, 3):
                continue
            ranks = closure(r, m, seeds, k + 2, max(14, 25 - k))
            if any(ranks[i][j] != rank for (i, j), rank in seeds.items()):
                continue
            old = price(r, m, ranks, graded=True, width=k + 1)
            caps, loss = savings(r, m, ranks)
            new = propagate(r, m, ranks, k + 1, caps)
            assert new == old - loss < B
            assert new == compressed(r, k, int(code[3]))
            if old > B:
                rows.append((new, r, k))
    assert {r for _, r, _ in rows} == set(range(64, stop + 1))
    assert max(rows) == (B - margin, 67, 8)
    print(code, "cases", len(rows), "worst (bound, r, k)", max(rows), "margin", margin)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    for pattern in CASES:
        check(pattern)
