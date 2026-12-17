#!/usr/bin/env python3
"""Validate the circle-walk NFA on known characteristic-0 configurations (must all pass)."""
import itertools
from cw_cnf import check_labelling

def lab(n, A, C, B):
    s = ["."] * n
    for a in A: s[a % n] = "A"
    for c in C: s[c % n] = "C"
    for b in B: s[b % n] = "B"
    return "".join(s)

KNOWN = [
    ("mu16 cubic", 16, 3, [0, 1, 8], [2, 9, 10], [3, 5, 7]),
    ("mu32 (5,5,4)", 32, 5, [0, 1, 3, 16, 19], [5, 10, 11, 23, 26], [6, 13, 22, 27]),
    ("mu32 (5,4,4)", 32, 5, [0, 1, 2, 10, 23], [4, 8, 20, 29], [6, 16, 25, 30]),
    ("mu32 (5,4,4)b", 32, 5, [0, 1, 2, 4, 9], [7, 12, 22, 23], [10, 13, 20, 24]),
    ("mu32 (5,4,4)c", 32, 5, [0, 2, 4, 12, 14], [5, 6, 10, 21], [8, 9, 25, 26]),
    ("mu64 cubic pullback", 64, 12, [a + 16 * t for a in (0, 1, 8) for t in range(4)],
     [a + 16 * t for a in (2, 9, 10) for t in range(4)], [a + 16 * t for a in (3, 5, 7) for t in range(4)]),
    ("x^2 on mu8", 8, 2, [0, 4], [2, 6], [1, 5]),
    ("x on mu8 (m=1)", 8, 1, [0], [2], [1]),
    ("mu64 (9,9,5)a", 64, 9, [0, 1, 2, 4, 29, 32, 34, 36, 55], [5, 10, 15, 27, 31, 42, 51, 57, 63], [7, 26, 41, 53, 58]),
    ("mu64 (9,9,5)b", 64, 9, [0, 1, 2, 12, 17, 32, 33, 34, 49], [6, 14, 16, 30, 38, 44, 46, 48, 62], [8, 20, 24, 28, 36]),
]

if __name__ == "__main__":
    for name, n, m, A, B, C in KNOWN:
        res = []
        for P in itertools.permutations([A, B, C]):
            res.append(len(check_labelling(n, m, lab(n, *P))))
        print(f"{name:24s} failing-unit counts over 6 value assignments: {res}")
