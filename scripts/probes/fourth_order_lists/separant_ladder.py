"""Filtered graph of the successive last-slot derivatives.

See docs/research/proximity-gap/separant-ladder.md. Run with assertions.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: separant_ladder.py")


import json
from fractions import Fraction
from functools import cache
from math import factorial, prod

if __package__:
    from . import primary_cylinder as pc
else:
    import primary_cylinder as pc

low = pc.low
CAPS_19 = (
    (
        112,
        110,
        108,
        106,
        104,
        101,
        99,
        97,
        94,
        92,
        89,
        86,
        84,
        80,
        77,
        74,
        70,
        66,
        61,
        56,
        50,
        44,
        36,
        28,
        20,
        11,
    ),
    (
        102,
        100,
        98,
        96,
        93,
        91,
        88,
        85,
        82,
        79,
        76,
        73,
        69,
        65,
        60,
        55,
        49,
        42,
        35,
        27,
        19,
        9,
    ),
    (92, 89, 86, 84, 81, 78, 74, 71, 67, 63, 58, 53, 47, 41, 33, 25, 17),
    (78, 75, 72, 68, 65, 60, 55, 50, 44, 38, 30, 22, 14),
    (60, 55, 50, 44, 38, 31, 24, 16, 8),
    (28, 21, 14),
)


def mixed(E, G, directions):
    """Normalized mixed derivative of the chamber volume."""
    m = len(directions)
    assert E > G >= 1 and 1 <= m <= 5
    s = prod(b for _, b in directions)
    v = sum(
        a * prod(y for j, (_, y) in enumerate(directions) if j != i)
        for i, (a, _) in enumerate(directions)
    )
    val = (v - Fraction(25, 12) * s) * G ** (5 - m)
    if m < 5:
        val += (5 - m) * E * G ** (4 - m) * s
    assert val >= 0
    return val / 24


@cache
def ladder(d, w, q):
    assert 4 * q <= w <= 4 * d and 2 <= q
    d = max(d, w)
    E, G = d - 1, w - 3
    dirs = []
    terms = []
    for j in range(min(q, 5)):
        dirs.append((d - j, w - 4 * j))
        terms.append(mixed(E, G, dirs) / factorial(j))
    assert sum(terms[:2]) == pc.sc.separant(d, w)
    return sum(terms)


@cache
def graph(d, w, q):
    old = low.graph(d, w, q)
    return min(old, ladder(d, w, q)) if 3 <= q else old


@cache
def partitions(d, w, q):
    value = graph(d, w, q)
    for j in range(1, q // 2 + 1):
        for u in range(4 * j, w - 4 * (q - j) + 1):
            for i in range((u + 3) // 4, d - (w - u + 3) // 4 + 1):
                value = max(value, graph(i, u, j) + partitions(d - i, w - u, q - j))
    return value


def verify():
    data = pc.charge(19, CAPS_19, partitions)
    assert data["cells"] == 5187
    data["cubic"] = [str(low.graph(47, 24, 3)), str(ladder(47, 24, 3))]
    return data


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(verify(), sort_keys=True), flush=True)
