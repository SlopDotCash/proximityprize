#!/usr/bin/env python3
"""Exact replay of the operational mixed cubic-parent MCA profiles.

Standard library only. Lean proves the field-uniform support, normalized
matrix transfer, primitive interpolation and operational bounds separately.
This replay checks integer polynomial containment, primal/dual support
witnesses, all scalar budgets, and fixed-profile adjacent failures.
"""

from itertools import product
from functools import lru_cache
from pathlib import Path
import re
import argparse
from probe_positive_jet_covers import evaluate, high_count, N, BUDGET
from probe_positive_jet_matching import maximum_matching, verify, coefficient, small_checks
from probe_quadratic_taylor_parent import source, multiply, power, substitute, Q, modular_rank

PROFILES = [
    {
        "A": 739067953,
        "B": 27159471425839448154911,
        "C2": 68552774904955,
        "C3": 20827,
        "H": 1077,
        "L": 547048257,
        "W": 19,
        "charge": 154010308276443395474314481122130254230,
        "covers": [
            [46, 5, 1],
            [48, 4, 2],
            [49, 4, 1],
            [50, 3, 3],
            [51, 3, 2],
            [52, 2, 4],
            [52, 3, 1],
            [53, 2, 3],
            [54, 1, 5],
            [54, 2, 2],
            [55, 1, 4],
            [55, 2, 1],
            [56, 1, 3],
            [57, 0, 5],
            [57, 1, 2],
            [58, 0, 4],
            [58, 1, 1],
            [59, 0, 3],
            [60, 0, 2],
            [61, 0, 1],
        ],
        "cs": [61, 61, 61, 61, 61, 61, 61, 61, 61],
        "dim": 81098425470576,
        "fs": [19, 17, 15, 13, 11, 9, 7, 5, 2],
        "m": 45,
        "parents": [
            [12, 33, 1, 0, 0, 0],
            [13, 32, 1, 0, 0, 0],
            [14, 31, 1, 0, 0, 0],
            [15, 30, 1, 0, 0, 0],
            [16, 29, 1, 0, 0, 0],
            [17, 28, 1, 0, 0, 0],
            [18, 27, 1, 0, 0, 0],
            [19, 26, 1, 0, 0, 0],
            [20, 25, 1, 0, 0, 0],
            [21, 24, 1, 0, 0, 0],
            [22, 23, 1, 0, 0, 0],
            [23, 22, 1, 0, 0, 0],
            [24, 21, 1, 0, 0, 0],
            [25, 20, 1, 0, 0, 0],
            [26, 19, 1, 0, 0, 0],
            [27, 18, 1, 0, 0, 0],
            [28, 17, 1, 0, 0, 0],
            [29, 16, 1, 0, 1, 0],
            [30, 15, 1, 0, 2, 0],
            [31, 14, 1, 0, 3, 0],
            [32, 13, 1, 0, 4, 0],
            [32, 14, 0, 0, 1, 0],
            [33, 12, 1, 0, 5, 0],
            [33, 13, 0, 0, 2, 0],
            [34, 12, 0, 0, 3, 0],
            [35, 11, 0, 0, 4, 0],
            [35, 12, 0, 0, 1, 0],
            [36, 10, 0, 0, 5, 0],
            [36, 11, 0, 0, 2, 0],
            [37, 10, 0, 0, 3, 0],
            [38, 9, 0, 0, 4, 0],
            [38, 10, 0, 0, 1, 0],
            [39, 9, 0, 0, 2, 0],
            [40, 8, 0, 0, 3, 0],
            [41, 8, 0, 0, 1, 0],
            [42, 7, 0, 0, 2, 0],
            [44, 6, 0, 0, 1, 0],
        ],
        "rank": 75223,
        "rate": 2,
        "surplus": 10637763,
    },
    {
        "A": 497046147,
        "B": 16300468787481939350034,
        "C2": 109825945408836,
        "C3": 66299,
        "H": 1454,
        "L": 281424558,
        "W": 25,
        "charge": 154077690496086277463362686774673921875,
        "covers": [
            [41, 7, 2],
            [42, 7, 1],
            [43, 6, 3],
            [44, 6, 2],
            [45, 5, 4],
            [45, 6, 1],
            [46, 5, 3],
            [47, 4, 5],
            [47, 5, 2],
            [48, 4, 4],
            [48, 5, 1],
            [49, 3, 6],
            [49, 4, 3],
            [50, 3, 5],
            [50, 4, 2],
            [51, 2, 7],
            [51, 3, 4],
            [51, 4, 1],
            [52, 2, 6],
            [52, 3, 3],
            [53, 1, 8],
            [53, 2, 5],
            [53, 3, 2],
            [54, 1, 7],
            [54, 2, 4],
            [54, 3, 1],
            [55, 0, 9],
            [55, 1, 6],
            [55, 2, 3],
            [56, 0, 8],
            [56, 1, 5],
            [56, 2, 2],
            [57, 0, 7],
            [57, 1, 4],
            [57, 2, 1],
            [58, 0, 6],
            [58, 1, 3],
            [59, 0, 5],
            [59, 1, 2],
            [60, 0, 4],
            [60, 1, 1],
            [61, 0, 3],
            [62, 0, 2],
            [63, 0, 1],
        ],
        "cs": [75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75],
        "dim": 99435099924634,
        "fs": [25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3],
        "m": 41,
        "parents": [
            [14, 27, 1, 0, 0, 0],
            [15, 26, 1, 0, 0, 0],
            [16, 25, 1, 0, 0, 0],
            [17, 24, 1, 0, 0, 0],
            [18, 23, 1, 0, 0, 0],
            [19, 22, 1, 0, 1, 0],
            [20, 21, 1, 0, 2, 0],
            [21, 20, 1, 0, 3, 0],
            [22, 19, 1, 0, 4, 0],
            [22, 20, 0, 0, 1, 0],
            [23, 18, 1, 0, 5, 0],
            [23, 19, 0, 0, 2, 0],
            [24, 17, 1, 0, 6, 0],
            [24, 18, 0, 0, 3, 0],
            [25, 16, 1, 0, 7, 0],
            [25, 17, 0, 0, 4, 0],
            [25, 18, 0, 0, 1, 0],
            [26, 15, 1, 0, 8, 0],
            [26, 16, 0, 0, 5, 0],
            [26, 17, 0, 0, 2, 0],
            [27, 14, 1, 0, 9, 0],
            [27, 15, 0, 0, 6, 0],
            [27, 16, 0, 0, 3, 0],
            [28, 14, 0, 0, 7, 0],
            [28, 15, 0, 0, 4, 0],
            [28, 16, 0, 0, 1, 0],
            [29, 13, 0, 0, 8, 0],
            [29, 14, 0, 0, 5, 0],
            [29, 15, 0, 0, 2, 0],
            [30, 13, 0, 0, 6, 0],
            [30, 14, 0, 0, 3, 0],
            [31, 12, 0, 0, 7, 0],
            [31, 13, 0, 0, 4, 0],
            [31, 14, 0, 0, 1, 0],
            [32, 12, 0, 0, 5, 0],
            [32, 13, 0, 0, 2, 0],
            [33, 11, 0, 0, 6, 0],
            [33, 12, 0, 0, 3, 0],
            [34, 11, 0, 0, 4, 0],
            [34, 12, 0, 0, 1, 0],
            [35, 10, 0, 0, 5, 0],
            [35, 11, 0, 0, 2, 0],
            [36, 10, 0, 0, 3, 0],
            [37, 9, 0, 0, 4, 0],
            [37, 10, 0, 0, 1, 0],
            [38, 9, 0, 0, 2, 0],
            [39, 8, 0, 1, 3, 0],
            [40, 8, 0, 0, 1, 0],
            [41, 7, 0, 2, 2, 0],
            [43, 6, 0, 3, 1, 0],
        ],
        "rank": 92004,
        "rate": 4,
        "surplus": 275300535,
    },
    {
        "A": 334320604,
        "B": 9700025759455903549255,
        "C2": 174977924413930,
        "C3": 210260,
        "H": 1934,
        "L": 146250208,
        "W": 33,
        "charge": 154086975000597701124075228442215736559,
        "covers": [
            [44, 10, 1],
            [46, 9, 2],
            [47, 9, 1],
            [48, 8, 3],
            [49, 8, 2],
            [50, 7, 4],
            [50, 8, 1],
            [51, 7, 3],
            [52, 7, 2],
            [53, 6, 4],
            [53, 7, 1],
            [54, 6, 3],
            [55, 5, 5],
            [55, 6, 2],
            [56, 5, 4],
            [56, 6, 1],
            [57, 5, 3],
            [58, 4, 5],
            [58, 5, 2],
            [59, 4, 4],
            [59, 5, 1],
            [60, 3, 6],
            [60, 4, 3],
            [61, 3, 5],
            [61, 4, 2],
            [62, 3, 4],
            [62, 4, 1],
            [63, 2, 6],
            [63, 3, 3],
            [64, 2, 5],
            [64, 3, 2],
            [65, 2, 4],
            [65, 3, 1],
            [66, 2, 3],
            [67, 2, 2],
            [68, 2, 1],
        ],
        "cs": [98, 98, 98, 98, 98, 98, 98, 98, 98, 97, 97, 97, 97],
        "dim": 121360155858186,
        "fs": [31, 29, 27, 25, 23, 21, 19, 17, 15, 12, 9, 6, 3],
        "m": 40,
        "parents": [
            [27, 20, 0, 0, 1, 0],
            [28, 19, 0, 0, 2, 0],
            [29, 18, 0, 0, 3, 1],
            [30, 17, 0, 0, 4, 2],
            [30, 18, 0, 0, 1, 0],
            [31, 16, 0, 0, 5, 3],
            [31, 17, 0, 0, 2, 1],
            [32, 16, 0, 0, 3, 2],
            [33, 15, 0, 0, 4, 3],
            [33, 16, 0, 0, 1, 1],
            [34, 15, 0, 0, 2, 2],
            [35, 14, 0, 0, 3, 3],
            [35, 15, 0, 0, 0, 1],
            [36, 14, 0, 0, 1, 2],
            [37, 13, 0, 0, 2, 3],
            [37, 14, 0, 0, 0, 1],
            [38, 13, 0, 0, 0, 2],
            [39, 12, 0, 0, 1, 3],
            [39, 13, 0, 0, 0, 1],
            [40, 12, 0, 0, 0, 2],
            [41, 11, 0, 1, 0, 3],
            [41, 12, 0, 0, 0, 1],
            [42, 11, 0, 0, 0, 2],
            [43, 10, 0, 2, 0, 3],
            [43, 11, 0, 0, 0, 1],
            [44, 10, 0, 1, 0, 2],
            [45, 9, 0, 3, 0, 3],
            [45, 10, 0, 0, 0, 1],
            [46, 9, 0, 2, 0, 2],
            [47, 8, 0, 4, 0, 3],
            [47, 9, 0, 1, 0, 1],
            [48, 8, 0, 3, 0, 2],
            [49, 7, 0, 5, 0, 3],
            [49, 8, 0, 2, 0, 1],
            [50, 7, 0, 4, 0, 2],
            [51, 6, 0, 6, 0, 3],
            [51, 7, 0, 3, 0, 1],
            [52, 6, 0, 5, 0, 2],
            [53, 6, 0, 4, 0, 1],
            [54, 5, 0, 6, 0, 2],
            [55, 5, 0, 5, 0, 1],
            [57, 4, 0, 6, 0, 1],
        ],
        "rank": 112034,
        "rate": 8,
        "surplus": 649694217,
    },
    {
        "A": 225580319,
        "B": 5287439177033764941557,
        "C2": 259149765684452,
        "C3": 619939,
        "H": 2285,
        "L": 77401883,
        "W": 39,
        "charge": 154085552172790376183639013739748920564,
        "covers": [
            [14, 37, 1],
            [15, 36, 1],
            [16, 35, 1],
            [17, 33, 2],
            [17, 34, 1],
            [18, 32, 2],
            [18, 33, 1],
            [19, 31, 2],
            [19, 32, 1],
            [20, 30, 2],
            [20, 31, 1],
            [21, 29, 2],
            [21, 30, 1],
            [22, 28, 2],
            [22, 29, 1],
            [23, 27, 2],
            [23, 28, 1],
            [24, 26, 2],
            [24, 27, 1],
            [25, 25, 2],
            [25, 26, 1],
            [26, 24, 2],
            [26, 25, 1],
            [27, 23, 2],
            [27, 24, 1],
            [28, 22, 2],
            [28, 23, 1],
            [29, 21, 2],
            [29, 22, 1],
            [30, 20, 2],
            [30, 21, 1],
            [31, 19, 2],
            [31, 20, 1],
            [32, 19, 1],
            [33, 18, 1],
            [34, 17, 1],
            [35, 16, 1],
            [40, 13, 1],
            [43, 12, 1],
            [45, 11, 1],
            [46, 11, 1],
            [47, 10, 1],
            [48, 10, 1],
            [49, 9, 2],
            [49, 10, 1],
            [50, 9, 1],
            [51, 9, 1],
            [52, 8, 2],
            [52, 9, 1],
            [53, 8, 1],
            [54, 7, 2],
            [54, 8, 1],
            [55, 7, 2],
            [55, 8, 1],
            [56, 7, 1],
            [57, 6, 2],
            [57, 7, 1],
            [58, 6, 2],
            [58, 7, 1],
            [59, 5, 2],
            [59, 6, 1],
            [60, 5, 2],
            [60, 6, 1],
            [61, 5, 2],
            [61, 6, 1],
            [62, 4, 2],
            [62, 5, 1],
            [63, 4, 2],
            [63, 5, 1],
            [64, 3, 3],
            [64, 4, 2],
            [64, 5, 1],
            [65, 3, 2],
            [65, 4, 1],
            [66, 3, 2],
            [66, 4, 1],
            [67, 2, 3],
            [67, 3, 2],
            [67, 4, 1],
            [68, 2, 2],
            [68, 3, 1],
            [69, 1, 4],
            [69, 2, 2],
            [69, 3, 1],
            [70, 1, 3],
            [70, 2, 2],
            [70, 3, 1],
            [71, 1, 2],
            [71, 2, 1],
            [72, 0, 4],
            [72, 1, 2],
            [72, 2, 1],
            [73, 0, 3],
            [73, 1, 2],
            [73, 2, 1],
            [74, 0, 2],
            [74, 1, 1],
            [75, 0, 2],
            [75, 1, 1],
            [76, 0, 2],
            [76, 1, 1],
            [77, 0, 1],
        ],
        "cs": [129, 129, 129, 129, 129, 129, 129, 129, 128, 128, 128, 127, 127, 127, 127],
        "dim": 150747554694638,
        "fs": [37, 36, 35, 33, 31, 29, 27, 24, 21, 18, 15, 12, 9, 6, 3],
        "m": 39,
        "parents": [
            [30, 20, 0, 2, 0, 1],
            [31, 19, 0, 2, 0, 2],
            [32, 18, 0, 2, 0, 3],
            [32, 19, 0, 1, 0, 1],
            [33, 17, 0, 2, 0, 4],
            [33, 18, 0, 1, 0, 2],
            [34, 16, 0, 2, 0, 5],
            [34, 17, 0, 1, 0, 3],
            [34, 18, 0, 0, 0, 1],
            [35, 15, 0, 2, 0, 6],
            [35, 16, 0, 1, 0, 4],
            [35, 17, 0, 0, 0, 2],
            [36, 14, 0, 2, 1, 7],
            [36, 15, 0, 1, 0, 5],
            [36, 16, 0, 0, 0, 3],
            [36, 17, 0, 0, 0, 1],
            [37, 14, 0, 1, 0, 6],
            [37, 15, 0, 0, 0, 4],
            [37, 16, 0, 0, 0, 2],
            [38, 13, 0, 1, 0, 7],
            [38, 14, 0, 0, 0, 5],
            [38, 15, 0, 0, 0, 3],
            [38, 16, 0, 0, 0, 1],
            [39, 13, 0, 1, 0, 6],
            [39, 14, 0, 0, 0, 4],
            [39, 15, 0, 0, 0, 2],
            [40, 12, 0, 2, 0, 7],
            [40, 13, 0, 1, 0, 5],
            [40, 14, 0, 0, 0, 3],
            [40, 15, 0, 0, 0, 1],
            [41, 12, 0, 1, 0, 6],
            [41, 13, 0, 0, 0, 4],
            [41, 14, 0, 0, 0, 2],
            [42, 11, 0, 2, 0, 7],
            [42, 12, 0, 1, 0, 5],
            [42, 13, 0, 0, 0, 3],
            [42, 14, 0, 0, 0, 1],
            [43, 11, 0, 2, 0, 6],
            [43, 12, 0, 1, 0, 4],
            [43, 13, 0, 0, 0, 2],
            [44, 10, 0, 2, 0, 7],
            [44, 11, 0, 1, 0, 5],
            [44, 12, 0, 0, 0, 3],
            [44, 13, 0, 0, 0, 1],
            [45, 10, 0, 2, 0, 6],
            [45, 11, 0, 1, 0, 4],
            [45, 12, 0, 0, 0, 2],
            [46, 9, 0, 3, 0, 7],
            [46, 10, 0, 2, 0, 5],
            [46, 11, 0, 1, 0, 3],
            [46, 12, 0, 0, 0, 1],
            [47, 9, 0, 2, 0, 6],
            [47, 10, 0, 1, 0, 4],
            [47, 11, 0, 0, 0, 2],
            [48, 8, 0, 4, 0, 7],
            [48, 9, 0, 2, 0, 5],
            [48, 10, 0, 1, 0, 3],
            [48, 11, 0, 0, 0, 1],
            [49, 8, 0, 3, 0, 6],
            [49, 9, 0, 2, 0, 4],
            [49, 10, 0, 1, 0, 2],
            [50, 8, 0, 2, 0, 5],
            [50, 9, 0, 1, 0, 3],
            [50, 10, 0, 0, 0, 1],
            [51, 7, 0, 4, 0, 6],
            [51, 8, 0, 2, 0, 4],
            [51, 9, 0, 1, 0, 2],
            [52, 7, 0, 3, 0, 5],
            [52, 8, 0, 2, 0, 3],
            [52, 9, 0, 1, 0, 1],
            [53, 7, 0, 2, 0, 4],
            [53, 8, 0, 1, 0, 2],
            [54, 6, 0, 4, 0, 5],
            [54, 7, 0, 2, 0, 3],
            [54, 8, 0, 1, 0, 1],
            [55, 6, 0, 3, 0, 4],
            [55, 7, 0, 2, 0, 2],
            [56, 6, 0, 2, 0, 3],
            [56, 7, 0, 1, 0, 1],
            [57, 5, 0, 4, 0, 4],
            [57, 6, 0, 2, 0, 2],
            [58, 5, 0, 3, 0, 3],
            [58, 6, 0, 2, 0, 1],
            [59, 5, 0, 2, 0, 2],
            [60, 4, 0, 4, 0, 3],
            [60, 5, 0, 2, 0, 1],
            [61, 4, 0, 3, 0, 2],
            [62, 4, 0, 2, 0, 1],
            [63, 3, 0, 4, 0, 2],
            [64, 3, 0, 3, 0, 1],
            [66, 2, 0, 4, 0, 1],
        ],
        "rank": 138743,
        "rate": 16,
        "surplus": 665549091,
    },
]

CUBIC = {(2, 0, 1): 1, (1, 2, 0): 1, (0, 3, 0): -1}
DIFFERENCE = {(1, 0, 0): 1, (0, 1, 0): -1}
CUBIC_IMAGE = {(0, 3, 0): 1, (0, 2, 1): -2, (1, 2, 0): -2, (0, 1, 2): 1, (1, 1, 1): 2, (2, 0, 1): 1}


@lru_cache(None)
def parent_poly(h, i, j, k):
    return multiply(
        multiply(multiply({(0, 0, i): 1}, power(Q, j)), power(CUBIC, k)), power(DIFFERENCE, h)
    )


def literal_residuals(t, lo, w, fs, h, i, j, k):
    return {
        (t - i - 2 * j - 3 * k - h - a - b, a, b)
        for a in range(w + 1)
        for b in range(len(fs))
        if a + b + i + 2 * j + 3 * k + h <= t
        and b + i + j + k < len(fs)
        and lo <= a + 2 * b + 2 * i + j + 2 * k
        and a + 2 * b + 2 * i + 2 * j + 3 * k + h <= w
        and all(
            a + 2 * (j - s) + 3 * (k - r) + h <= fs[b + i + s + r]
            for s in range(j + 1)
            for r in range(k + 1)
        )
    }


def residuals(t, lo, w, fs, h, i, j, k):
    n = t - i - 2 * j - 3 * k - h
    result = set()
    for b in range(max(0, len(fs) - i - j - k)):
        lower = max(0, lo - 2 * b - 2 * i - j - 2 * k)
        upper = min(
            n - b,
            w - 2 * b - 2 * i - 2 * j - 3 * k - h,
            min(
                fs[b + i + s + r] - h - 2 * (j - s) - 3 * (k - r)
                for s in range(j + 1)
                for r in range(k + 1)
            ),
        )
        result.update((n - a - b, a, b) for a in range(lower, upper + 1))
    return result


def check_parent(t, lo, hi, w, fs, h, i, j, k):
    cols = source(t, lo, w, fs)
    u = literal_residuals(t, lo, w, fs, h, i, j, k)
    assert u == residuals(t, lo, w, fs, h, i, j, k)
    parent = parent_poly(h, i, j, k)
    degree, order = i + 2 * j + 3 * k + h, i + 2 * j + 2 * k + h
    assert all(
        a + b + c == degree
        and i <= c <= i + j + k
        and 2 * i + j + 2 * k <= b + 2 * c <= 2 * i + 2 * j + 3 * k + h
        for a, b, c in parent
    )
    assert all(set(multiply(parent, {e: 1})) <= cols for e in u)
    assert all(b + 2 * e >= order for _, b, e in substitute(parent))
    n = max(t - degree, 0)
    residual_outputs = sum(
        b + 2 * e < max(hi - order, 0) for e in range(n + 1) for b in range(n - e + 1)
    )
    return len(cols) - len(u) + residual_outputs, len(u), residual_outputs


def boundaries():
    assert substitute(CUBIC) == CUBIC_IMAGE
    assert substitute(DIFFERENCE) == {(0, 0, 1): 1, (0, 1, 0): -1}
    # Empty and nonmonotone shapes; zero powers; impossible degrees;
    # truncated Nat subtraction; empty row strips; characteristics 2 and 3.
    for t, fs, lo, hi, h, i, j, k in product(
        range(4),
        [[], [0], [3, 1, 0], [0, 2]],
        range(3),
        range(4),
        range(2),
        range(2),
        range(2),
        range(2),
    ):
        bound, _, _ = check_parent(t, lo, hi, 4, fs, h, i, j, k)
        cols = sorted(source(t, lo, 4, fs))
        rows = [(b, e) for e in range(t + 1) for b in range(t - e + 1) if b + 2 * e < hi]
        matrix = [[coefficient(t, a, b, v, e) for _, a, b in cols] for v, e in rows]
        for p in [2, 3, 101]:
            assert modular_rank(matrix, p) <= bound


def check_source_text():
    path = (
        Path(__file__).resolve().parents[2]
        / "ArkLib/Research/ProximityGap/Frontier/CubicParentMca.lean"
    )
    text = path.read_text()
    # Compare all profile fields, allowing the Lean declaration to wrap after any comma.
    rows = re.findall(r"^\s*\|\s*(\d+)\s*=>\s*⟨([\d,\s]+)⟩", text, re.MULTILINE)
    assert len(rows) == len(PROFILES)
    for idx, d in enumerate(PROFILES):
        fields = [
            d["A"],
            N // d["rate"],
            d["m"],
            d["W"],
            d["cs"][0],
            d["H"],
            d["L"],
            d["rank"],
            d["dim"],
            d["C3"],
            d["C2"],
            d["B"],
        ]
        branch, values = rows[idx]
        assert int(branch) == idx and list(map(int, values.split(","))) == fields
        assert str(d["fs"]).replace(" ", "") + ".getD b 0" in text
        for t, z, b in d["covers"]:
            assert f"| {idx}, {t}, {z} => {b}\n" in text
        for t, z, h, i, j, k in d["parents"]:
            assert f"| {idx}, {t}, {z} => some ({h},{i},{j},{k})" in text


def checked_ranks(d, all_ranks=False):
    """Return grade ranks, support covers and a strict block after checking every witness."""
    if all_ranks:
        from flint import nmod_mat

        prime = 2305843009213693951
    rate, A, m, w, L, fs, cs = (d[k] for k in ["rate", "A", "m", "W", "L", "fs", "cs"])
    cuts = {(t, z): b for t, z, b in d["covers"]}
    parents = {(t, z): (h, i, j, k) for t, z, h, i, j, k in d["parents"]}
    ranks, covers = [], []
    strict = None
    for t in range(cs[0] + 1):
        total = previous = 0
        for z in range(w + m):
            lo, outlo, hi = max(w - z, 0), max(w - z - t, 0), max(w + m - z - t, 0)
            cols = sorted(source(t, lo, w, fs))
            rows = [
                (b, e) for e in range(t + 1) for b in range(t - e + 1) if outlo <= b + 2 * e < hi
            ]
            cut = cuts.get((t, z), 0 if len(rows) <= len(cols) else t + 1)
            rcover = {r for r, (b, e) in enumerate(rows) if b >= cut}
            ccover = {c for c, (_, a, b) in enumerate(cols) if b < cut}
            cover = len(rcover) + len(ccover)
            assert len(rcover) == high_count(t, outlo, hi, 0, cut)
            edges = [
                [r for r, (v, e) in enumerate(rows) if v >= b and t - v - e >= a]
                for _, a, b in cols
            ]
            assert all(c in ccover or r in rcover for c, ee in enumerate(edges) for r in ee)
            matching = verify(edges, len(rows), *maximum_matching(edges, len(rows)))
            assert matching == cover
            bound = cover
            if (t, z) in parents:
                h, i, j, k = parents[t, z]
                bound, nu, residual_outputs = check_parent(t, lo, hi, w, fs, h, i, j, k)
                assert bound < cover
                if strict is None or cover - bound > strict[0]:
                    strict = (cover - bound, t, z, cols, rows, bound, cover, nu, residual_outputs)
            if all_ranks and rows and cols:
                matrix = [[coefficient(t, a, b, v, e) % prime for _, a, b in cols] for v, e in rows]
                assert nmod_mat(matrix, prime).rank() == bound, (rate, t, z, bound)
            previous += cover
            total += bound
        ranks.append(total)
        covers.append(previous)
    return ranks, covers, strict


def profile(d, oldsafe, all_ranks=False):
    rate, A, m, w, L, fs, cs = (d[k] for k in ["rate", "A", "m", "W", "L", "fs", "cs"])
    parents = d["parents"]
    ranks, covers, strict = checked_ranks(d, all_ranks)
    expected = (d["H"], d["dim"], d["rank"], d["surplus"], d["charge"])
    result = evaluate(rate, A, m, w, L, fs, cs, ranks)
    assert result == expected and result[-1] <= BUDGET
    adjacent = evaluate(rate, A - 1, m, w, L, fs, cs, ranks)
    assert adjacent[-1] > BUDGET
    ablated = evaluate(rate, A, m, w, L, fs, cs, covers)
    if parents:
        assert ablated[-1] > BUDGET
    if strict:
        gain, t, z, cols, rows, bound, cover, u, r = strict
        matrix = [[coefficient(t, a, b, v, e) for _, a, b in cols] for v, e in rows]
        rk = modular_rank(matrix, 101)
        assert rk <= bound
        print(
            f"  strict block t,z={t, z}: columns={len(cols)} support_matching={cover} "
            f"parent_rank_upper={bound} residual_dimensions={u, r} F101_rank={rk}",
            flush=True,
        )
    print(
        f"rate=1/{rate} safe={N - A} floor={N - A + 1} gain={N - A - oldsafe} "
        f"blocks={(cs[0] + 1) * (w + m)} parent_blocks={len(parents)} "
        f"rank_saving={sum(covers) - sum(ranks)}",
        flush=True,
    )
    print(f"  H,dim,rank,surplus,charge={result}", flush=True)
    print(
        f"  A-1 charge={adjacent[-1]}; without_parent H={ablated[0]} charge={ablated[-1]}",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--all-ranks",
        action="store_true",
        help="also check every block rank over the prime 2^61-1 using python-flint",
    )
    args = parser.parse_args()
    check_source_text()
    boundaries()
    small_checks()
    for d, old in zip(PROFILES, [334623516, 576664415, 739341054, 847967370]):
        profile(d, old, args.all_ranks)
    if args.all_ranks:
        print(
            "All block ranks equal their proved upper bounds over F_(2^61-1); this is an independent exact replay, not a Lean lower-rank theorem."
        )
    print(
        "PASS: all polynomial/support certificates, matching-cover witnesses, budgets and boundaries"
    )
    print(
        "LIMIT: BLS-budget production bounds; no exact thresholds, named-prime transfer, or optimality claim"
    )


if __name__ == "__main__":
    main()
