"""Weight eleven at 722500000, see eleven-middle.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: eleven_middle.py")


import json
from fractions import Fraction as F
from math import ceil
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import higher_weights as hh
else:
    import higher_weights as hh

n = hh.nr
A = 722500000
G = A - n.D + 4
V = F(1, 10000)
U = 4000000
EXTRA = [9130034090, -22000000625, 29000000000, 34339079, 107327574, 170258635, 0, 0]


def mass(d, grade):
    last = min(n.v // d, n.W // 11, n.c, n.C // grade)
    hl = n.ep.hl
    b, i, j, a, r, l = (hl.LinearForm(e + (0,)) for e in hl.I)
    x = i + j + a + r
    t = b + x
    box = [(0, n.v), (0, n.W), (0, n.W), (0, n.W), (0, n.c), (1, last)]
    cuts = [
        t + d * l - n.v,
        i + 2 * j + 3 * a + 4 * r + 11 * l - n.W,
        r + l - n.c,
        3 * t + 2 * x + grade * l - n.C,
    ]
    value = hl.count(box, cuts, k=100003)
    assert value == hl.count(box, cuts, k=100019)
    return value


def prices():
    data = json.loads(Path(n.__file__).with_suffix(".json").read_text())
    bank = {(r, tuple(p)): co for r, p, co in data["moment"]}
    bank[6, (1,) * 10 + (2,) * 3] = EXTRA
    count = states = 0
    low = 10**15
    with patch.object(n, "BANDS", hh.BANDS):
        for r in range(3, 8):
            for p in n.parts(22 - r):
                rows = n.data(r, p)
                co = bank.get((r, p)) or n.default(p, rows)
                b, q, num = n.row(r, p, co, rows)
                B = (
                    b
                    - 2
                    + (A - n.A) * (1 - F(co[1], n.M))
                    - q * n.N * (F(A, n.N) ** 2 - n.alpha**2)
                )
                margin = (B - q * n.N * V - U) // 1
                assert q >= 0 and margin > 0, (r, p, margin)
                low = min(low, margin)
                count += 1
                states += num
    print("partitions, states, minimum moment floor", count, states, low, flush=True)


def cost(d):
    assert d in (22, 23)
    return ceil(n.ep.GRAPH * n.ep.phi(d, 11, 4 * n.v, 4 * n.W)) + d - 3


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (n.N, n.D, n.A, G) == (2**30, 2**29 - 1, 722000000, 185629093)
    assert 4 * n.v < n.k - 2600 and 4 * n.W < n.k - 2600
    hh.bands(11)
    Z, S, J, K, ell = n.setup(n.SPEC)
    S += (A - n.A) * n.m * Z
    for d, r in ((22, 8), (23, 3)):
        L = mass(d, 3 * d + 2 * r)
        assert S > G * L
        print(
            "retained degree, length floor, mass, spacing margin",
            d,
            r,
            L,
            S // L - G,
            flush=True,
        )
    L = mass(22, 66)
    assert L == n.ep.mass(n.SPEC, 1, 22, 11, 1)[2]
    assert S > (G - U) * L
    assert 0 < V <= F(1, 144)
    T = S + (int(n.N * ell * V) - A) * Z - n.N * (J * ell**2 * V / 2 + F(K * ell, 12))
    assert T > G * L
    print("two sections", L, S // L - (G - U), T // L - G, flush=True)
    prices()
    largest = max(cost(22), cost(23))
    assert largest < n.ep.BUDGET
    print("max charge", largest)
    return largest


if __name__ == "__main__":
    verify()
