"""Check the equality table, exceptional reductions and dual weights for lifted septics."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: lift.py")

from itertools import combinations

names = "0123456789ABC"
main = [
    "023569ABC",
    "024679B",
    "234689ABC",
    "25678AC",
    "02345789BC",
    "0AB",
    "013456789A",
    "01346C",
    "015679ABC",
    "13589AC",
    "146789ABC",
    "1234578ABC",
    "01245789BC",
    "012378B",
    "012345689A",
    "01234567",
]
extra = {3: ["4B"], 7: ["8B"], 13: ["45", "6C"], 15: ["AB"]}
zero = (0,) * 8


def z(k):
    return tuple((-1) ** (k % 16 // 8) if j == k % 8 else 0 for j in range(8))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c * x for x in a)


def sub(a, b):
    return add(a, scale(-1, b))


def mul(a, b):
    c = [0] * 8
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[(i + j) % 8] += x * y * (1 if i + j < 8 else -1)
    return tuple(c)


def inverse2(j, k):
    u = next(r for r in range(1, 9) if (k - j) * r % 16 == 8)
    v = zero
    for i in range(u):
        v = add(v, z(i * (k - j) - j))
    assert mul(v, sub(z(j), z(k))) == scale(2, z(0))
    return v


def norm(a):
    v = z(0)
    for d in range(1, 16, 2):
        t = zero
        for i, x in enumerate(a):
            t = add(t, scale(x, z(i * d)))
        v = mul(v, t)
    assert v[1:] == zero[1:]
    return abs(v[0])


one = z(0)
c = {
    2: scale(4, mul(sub(one, z(1)), sub(one, z(6)))),
    3: scale(4, sub(one, z(6))),
    9: scale(-4, add(add(z(2), z(4)), z(6))),
    10: scale(4, mul(add(one, z(1)), sub(one, z(6)))),
    11: scale(4, add(z(2), z(4))),
}
values = {}
for i in names:
    S = [j for j, w in enumerate(main) if i in w]
    assert len(S) == 10 + (i == "0")
    assert i == "0" or set(S).intersection([2, 3, 11])
    for a in range(16):
        v = zero
        for j in S[:8]:
            u = c.get(j, zero)
            for k in S[:8]:
                if k != j:
                    u = mul(u, mul(sub(z(a), z(k)), inverse2(j, k)))
            v = add(v, u)
        assert all(x % 128 == 0 for x in v)
        values[i, a] = tuple(x // 128 for x in v)
        if a in S:
            assert values[i, a] == c.get(a, zero)

norms = set()
for i, k in combinations(names, 2):
    assert sum((i in w or k in w) and j not in c for j, w in enumerate(main)) >= 8
    for j in range(16):
        d = sub(values[i, j], values[k, j])
        assert (d == zero) == any(
            i in w and k in w for w in [main[j]] + extra.get(j, [])
        )
        if d != zero:
            norms.add(norm(d))
assert len(norms) == 24 and max(norms) == 2**36 and min(norms) > 0
for a in norms:
    for p in (2, 17, 31, 47):
        while a % p == 0:
            a //= p
    assert a == 1


def verify(image):
    rows = []
    for j in range(16):
        groups = {}
        for i in names:
            groups.setdefault(image(values[i, j]), []).append(i)
        rows.append(list(groups.values()))

    def price(t):
        m = [max(sum(i in block for i in t) for block in row) for row in rows]
        return sum(m), min(m)

    T = {t: price(t) for r in (3, 4) for t in combinations(names, r)}
    for r in (4, 5, 6):
        for S in combinations(names, r):
            checks = []
            for w in (3,) if r == 5 else (3, 4):
                for t in combinations(S, w):
                    P, a = T[t]
                    checks.append(
                        {
                            4: P < 11 * w and 2 * (P - a) <= 21 * w,
                            5: P <= 32,
                            6: P - a <= 10 * w,
                        }[r]
                    )
            assert any(checks)
    for i in names:
        assert any(
            i not in t and price(t) == (50, 2)
            for t in ("124AA", "234AA", "147AA", "356BB", "156BB")
        )
    assert price("11133344666667AAAAAAABBBBBBBC") == (290, 14)


if not __debug__:
    raise RuntimeError("Assertions must be enabled")

verify(lambda a: a)
for p in (17, 31, 47):
    factors = 0
    for b in range(p):

        def image(a, p=p, b=b):
            if p == 17:
                return sum(x * b**j for j, x in enumerate(a)) % p
            x, y = 0, 0
            for v in reversed(a):
                x, y = (v - y) % p, (x + b * y) % p
            return x, y

        if image((1, 0, 0, 0, 0, 0, 0, 0, 1)) != image(zero):
            continue
        factors += 1
        verify(image)
    assert factors == (8 if p == 17 else 4)
print("All interpolation, norm and optimality checks passed.")
