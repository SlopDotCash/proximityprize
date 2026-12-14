"""Verify the exact 13-word lower bound and the small-prime comparison.
See docs/research/proximity-gap/thirteen-septics.md for the proof.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: transfer.py")


from functools import reduce
from itertools import combinations

P = 2013265921
G = 196396260
SITES = [pow(G, j, P) for j in range(16)]
MASKS = (
    63,
    2016,
    3596,
    5418,
    9001,
    9382,
    14896,
    17061,
    33187,
    43176,
    45202,
    49864,
    57442,
)
ZERO = (0,) * 8
ONE = (1,) + (0,) * 7


def add(*values):
    return tuple(map(sum, zip(*values)))


def shift(a, j):
    """Multiply by z^j in Z[z]/(z^8+1)."""
    return tuple(a[(i - j) % 8] * (-1 if (i - j) % 16 >= 8 else 1) for i in range(8))


def neg(a):
    return tuple(-v for v in a)


def mul(a, b):
    c = [0] * 8
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[(i + j) % 8] += x * y * (1 if i + j < 8 else -1)
    return tuple(c)


def locator(s):
    c = [ONE]
    for i in s:
        c = [add(x, neg(shift(y, i))) for x, y in zip([ZERO] + c, c + [ZERO])]
    return c


def conjugate(a, h):
    """Substitute z^h for z, for odd h."""
    out = [0] * 8
    for i, v in enumerate(a):
        out[i * h % 8] += (-1) ** (i * h // 8) * v
    return tuple(out)


def abs_norm(a):
    """Eight embeddings, paired using complex conjugation."""
    squared = mul(a, conjugate(a, 15))
    result = reduce(mul, (conjugate(squared, h) for h in (1, 3, 5, 7)))
    assert result[1:] == ZERO[1:] and result[0] > 0
    return result[0]


def witness():
    z = [shift(ONE, i) for i in range(8)]
    syndrome = (
        neg(z[1]),
        add(z[2], z[4], z[4]),
        add(neg(z[1]), neg(z[1]), z[3]),
        neg(z[4]),
        neg(z[5]),
        add(ONE, ONE, z[6]),
        add(z[5], z[5], z[7]),
        ONE,
    )

    def pair(poly, i):
        return add(*(mul(x, y) for x, y in zip(poly, syndrome[i:])))

    assert len(set(MASKS)) == 13
    norms = set()
    for mask in MASKS:
        errors = {i for i in range(16) if mask & (1 << i)}
        assert 5 <= len(errors) <= 6
        for j in range(8 - len(errors)):
            assert pair(locator(errors), j) == ZERO
        for i in errors:
            numerator = pair(locator(errors - {i}), 0)
            assert numerator != ZERO
            norms.add(abs_norm(numerator))
    print("thirteen exact supports, amplitude numerator norms", sorted(norms))
    assert all(n & (n - 1) == 0 for n in norms)


def ratio_check():
    """Any equality on the right side of the comparison lifts to characteristic zero."""

    def red(a):
        return sum(x * y for x, y in zip(a, SITES)) % P

    def value(s, i):
        c = ONE
        for j in s:
            c = add(shift(c, i), neg(shift(c, j)))
        return c

    counts = []
    for b in range(1, 9):
        seen = {}
        for s in combinations([j for j in range(1, 16) if j != b], 6):
            u, v = value(s, 0), value(s, b)
            key = red(u) * pow(red(v), -1, P) % P
            x, y = seen.setdefault(key, (u, v))
            assert mul(x, v) == mul(u, y)
        counts.append(len(seen))
    print("distinct ratios by gap", counts)
    assert counts == [565, 914, 565, 654, 565, 914, 565, 242]


def height():
    # Rotate one root to 1. Each coefficient only changes by a root of unity.
    caps = []
    for r in (4, 5, 6):
        cap = 0
        for t in combinations(range(1, 16), r - 1):
            row = locator((0,) + t)
            squared = add(*(mul(a, conjugate(a, 15)) for a in row))
            product = reduce(mul, (conjugate(squared, h) for h in (1, 3, 5, 7)))
            assert product[1:] == ZERO[1:] and product[0] > 0
            cap = max(cap, product[0])
        caps.append(cap)
    print("products of row lengths", caps)
    assert caps == [48226, 419968, 2072584]
    assert max(caps) ** 4 < 2**84


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    assert all(P % d for d in range(2, 44870)) and 44870**2 > P
    assert SITES[8] == P - 1
    height()
    witness()
    ratio_check()
