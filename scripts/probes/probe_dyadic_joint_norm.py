"""Joint dyadic resultant certificate and exhaustive eight-site validation."""

import argparse
from itertools import product
from math import prod


def compare(k, h, c, t):
    n = 1 << k
    widths = [1] + [1 << i for i in range(k - 1)]
    assert sum(widths) == n // 2
    loss = sum(max(0, 4 * c * ((t * w + n - 1) // n) - (2 * h + 1) * w) for w in widths)
    return 4 * c * t - 2 * h * n - loss, loss


def production():
    for k, h, t1, t2, t3 in (
        (30, 29, 98539602, 97919857, 61296291),
        (29, 28, 47570846, 47271658, 29591317),
        (30, 28, 95141686, 94543311, 59182627),
    ):
        for c, t in zip((158, 159, 254), (t1, t2, t3)):
            slack, loss = compare(k, h, c, t)
            assert 0 < t < 1 << k and slack > 0
            print("k h c window loss slack", k, h, c, t, loss, slack)


def norm2power(a):
    """Norm at a primitive 2d-th root by successive relative norms."""
    if len(a) == 1:
        return a[0]
    d = len(a) // 2
    # a(x)a(-x), written in y=x^2 with y^d=-1.
    b = [0] * d
    for i, x in enumerate(a):
        for j, y in enumerate(a):
            if (i + j) % 2 == 0:
                z = (i + j) // 2
                b[z % d] += x * y * (-1) ** (j + z // d)
    return norm2power(b)


def small():
    n, p, g = 8, 17, 2
    assert pow(g, n // 2, p) == p - 1
    total = with_loss = both = 0
    for a in product(range(-1, 2), repeat=n):
        if a[:4] == a[4:]:
            continue
        norms = [sum(a)]
        for w in (1, 2, 4):
            folded = [sum(a[j :: 2 * w]) - sum(a[j + w :: 2 * w]) for j in range(w)]
            norms.append(norm2power(folded))
        assert norms[-1]
        m = sum(w for w, r in zip((1, 1, 2, 4), norms) if r)
        u = n - m
        det = abs(prod(r for r in norms if r))
        z = 0
        for j in range(n):
            i = (n // max(1, j & -j)).bit_length() - 1 if j else 0
            y = sum(b * pow(g, j * k, p) for k, b in enumerate(a))
            if not norms[i]:
                assert y % p == 0
            elif y % p == 0:
                z += 1
        assert det % ((1 << u) * p**z) == 0
        energy = sum(x * x for x in a)
        assert det**2 * m**m <= (n * energy) ** m
        h = (energy - 1).bit_length()
        assert 4 * 4 * z + u <= 2 * h * m
        total += 1
        with_loss += int(u > 0)
        both += int(u > 0 and z > 0)
    assert total == 3**8 - 3**4 and both > 0
    print("eight sites", total, "missing frequencies", with_loss, "both primes", both)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    small()
    production()
