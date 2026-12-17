#!/usr/bin/env python3
"""Exact retained-cap multisection prices and independent lattice controls.
This verifies degree arithmetic, not existence of transverse auxiliaries.
"""

from fractions import Fraction as F
from itertools import product
from math import ceil, factorial

if __package__:
    from . import probe_sixteenth_separant_sections as c
else:
    import probe_sixteenth_separant_sections as c


E = (1, 1, 3)


def minus(x, y):
    return tuple(a - b for a, b in zip(x, y))


def chamber(v, last):
    H, V, W = v
    return H >= V >= W >= 3 * last >= 0


def degree(body, factor, sections):
    """Normalized degree in dimension 4-len(sections); f has last cap one."""
    r = len(sections)
    c.require(0 <= r <= 4, "at most four proper auxiliary cuts")
    c.require(chamber(body, 1) and chamber(factor, 1), "common retained fan")
    for v, last in sections:
        c.require(chamber(v, last), "section in retained nef cone")
    ds = [factor] + [v for v, last in sections]
    tail = [minus(factor, E)] + [
        minus(v, tuple(last * x for x in E)) for v, last in sections
    ]
    value = c.polynomial_derivative(c.PLAIN_TERMS, body, *ds)
    value -= c.polynomial_derivative(c.PLAIN_TERMS, minus(body, E), *tail)
    result = F(factorial(4 - r), factorial(5)) * value
    c.require(result >= 0, "nef mixed degree")
    return result


def price(k, A, g, u, last):
    body = (g[0] - 1, g[1] - 1, g[2] - 2)
    c.require((k + 2) * body[0] >= c.n - A + 1, "original-support persistence")
    return ceil((k + 2) ** 3 * degree(body, g, [(u, last)]))


def lattice(v, last):
    H, V, W = v
    if min(H, V, W, last) < 0:
        return 0
    # Independent elementary sum, with no imported population call.
    total = 0
    for ell in range(min(last, W // 3, V, H) + 1):
        for j in range(min((W - 3 * ell) // 2, V - ell, H - ell) + 1):
            m = min(W - 3 * ell - 2 * j, V - j - ell, H - j - ell)
            for i in range(m + 1):
                p = i + j + ell
                s = min(V, H) - p
                total += (s + 1) * (H + 1 - p) - s * (s + 1) // 2
    return total


def hilbert(m, body, shifts, clear=1, fast=False):
    result = 0
    for bits in product((0, 1), repeat=len(shifts)):
        v = tuple(
            m * x - clear * sum(b * g[q] for b, (g, last) in zip(bits, shifts))
            for q, x in enumerate(body)
        )
        last = m - clear * sum(b * degree for b, (_, degree) in zip(bits, shifts))
        if fast:
            value = c.count(*v, last, max(0, v[2] + last))
        else:
            value = lattice(v, last)
        result += (-1) ** sum(bits) * value
    return result


def controls():
    populations = 0
    for H, V, W, L in product((8, 12), (6, 8), (4, 7), (1, 2)):
        require = c.require
        require(
            lattice((H, V, W), L) == c.count(H, V, W, L, W + L),
            "raw retained population",
        )
        populations += 1
    body = (20, 12, 6)
    factor = (9, 8, 6)
    aux = [((8, 7, 5), 1), ((10, 8, 7), 2), ((9, 8, 6), 1), ((12, 10, 8), 2)]
    tests = 0
    for r in range(5):
        shifts = [(factor, 1)] + aux[:r]
        dim = 4 - r
        for residue in range(6):
            vals = [
                hilbert(m, body, shifts, 6, True)
                for m in range(80 + residue, 80 + residue + 6 * (dim + 2), 6)
            ]
            for _ in range(dim):
                vals = [b - a for a, b in zip(vals, vals[1:])]
            want = degree(body, factor, aux[:r]) * 6**5
            c.require(
                all(v == want for v in vals),
                ("cleared lattice degree", r, residue, vals, want),
            )
            tests += 1
    g = (1350, 42, 10)
    u = (8000000000, (192000 * 213590000 - 1) // c.D, 221488)
    fee = price(c.k, 213590000, g, u, 55168)
    c.require(
        fee == 27209357571882023862441946293266618256, "Ten retained regular price"
    )
    print(
        "PASS",
        populations,
        "independent populations and",
        tests,
        "denominator-cleared multisection lattice coefficients",
        flush=True,
    )
    print("Ten retained proper-section price", fee, flush=True)


if __name__ == "__main__":
    controls()
