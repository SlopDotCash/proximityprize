"""Check the reference prime and all agreement-row heights over Q(zeta_16)."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: heights.py")


import sys
from functools import reduce
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "sixteen_septics"))
from transfer import ONE, ZERO, add, conjugate, mul, shift

P = 2**128 - 159


def prime():
    factors = {
        2: 5,
        3: 1,
        10253: 1,
        29333: 1,
        4454477: 1,
        42113237: 1,
        62826870453001: 1,
    }
    assert prod(r**e for r, e in factors.items()) == P - 1
    for r in factors:
        assert all(r % a for a in range(2, isqrt(r) + 1))
        assert any(
            pow(a, P - 1, P) == 1 and gcd(pow(a, (P - 1) // r, P) - 1, P) == 1
            for a in range(2, 100)
        )
    assert pow(5, (P - 1) // 2, P) == P - 1


def doubled_inverse(i, j):
    """Twice the inverse of z^i-z^j. The last power in the geometric identity is -1."""
    u = j - i
    return add(*(shift(ONE, b * u - i) for b in range(8 // gcd(16, u))))


def height(s):
    d = max(sum(gcd(i - j, 16) for j in s if j != i) for i in s)
    numer = [reduce(mul, (doubled_inverse(i, j) for j in s if j != i)) for i in s]
    squared = add(*(mul(a, conjugate(a, 15)) for a in numer))
    n = reduce(mul, (conjugate(squared, h) for h in (1, 3, 5, 7)))
    assert n[1:] == ZERO[1:]
    x, r = divmod(n[0] << d, 16**8)
    assert x > 0 and not r
    return x


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    prime()
    for i in range(16):
        for j in range(16):
            if i != j:
                diff = add(shift(ONE, i), shift(ONE, j + 8))
                assert mul(diff, doubled_inverse(i, j)) == add(ONE, ONE)
    maximum = max(height((0,) + a) for a in combinations(range(1, 16), 4))
    assert maximum == 1597696 and maximum**6 < 2**124 < P
    print("reference prime", P, "maximum product of row lengths", maximum)
