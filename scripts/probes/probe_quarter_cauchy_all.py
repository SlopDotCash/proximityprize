"""Cauchy test on a union supporting the actual incumbent quarter-rate attack."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

P = 2**158 + 192 * 2**30 + 1
assert P == 365375409332725729550921208179070755120141565953 and P % 3 == 2
R = 2**26


def det(M):
    M = [row[:] for row in M]
    out = 1
    for i in range(len(M)):
        j = next((j for j in range(i, len(M)) if M[j][i] % P), None)
        if j is None:
            return 0
        if i != j:
            M[i], M[j] = M[j], M[i]
            out = -out
        out = out * M[i][i] % P
        for j in range(i + 1, len(M)):
            c = M[j][i] * pow(M[i][i], -1, P) % P
            M[j] = [(u - c * v) % P for u, v in zip(M[j], M[i])]
    return out


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def add(a, b, c=1):
    out = a[:] + [0] * max(0, len(b) - len(a))
    for i, u in enumerate(b):
        out[i] = (out[i] + c * u) % P
    return trim(out)


def mul(a, b):
    out = [0] * (len(a) + len(b))
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i + j] = (out[i + j] + u * v) % P
    return trim(out)


def rem(a, b):
    while len(a) >= len(b):
        a = add(a, [0] * (len(a) - len(b)) + b, -a[-1] * pow(b[-1], -1, P))
    return a


def gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return mul(a, [pow(a[-1], -1, P)])


def power(a, n, b):
    out = [1]
    while n:
        if n % 2:
            out = rem(mul(out, a), b)
        a = rem(mul(a, a), b)
        n //= 2
    return out


def roots(a):
    if len(a) == 1:
        return []
    if len(a) == 2:
        return [-a[0] * pow(a[1], -1, P) % P]
    for i in range(1, 100):
        u = power([i, 1], (P - 1) // 2, a)
        b = gcd(a, add(u, [1], -1))
        c = gcd(a, add(u, [1]))
        if len(b) > 1 and len(c) > 1 and len(a) + 1 == len(b) + len(c):
            return roots(b) + roots(c)
    raise ArithmeticError


def run():
    w = next(
        t for i in range(2, 100) if pow(t := pow(i, (P - 1) // 16, P), 8, P) == P - 1
    )
    sites = [[pow(w, e, P) for e in row] for row in ((0, 1, 8), (2, 9, 10), (3, 5, 7))]
    A, B, C = sites

    def prod(xs):
        u = 1
        for v in xs:
            u = u * v % P
        return u

    quot = {
        prod([x - a for a in A]) * pow(prod([x - b for b in B]), -1, P) % P for x in C
    }
    assert len(quot) == 1 and 1 not in quot
    from itertools import combinations

    print("root", w)
    count = pairs = max_roots = 0
    for exps in combinations(range(16), 9):
        if exps[0] != 0:
            break
        orbit = {
            tuple(sorted((s * i + t) % 16 for i in exps))
            for s in (1, -1)
            for t in range(16)
        }
        if min(orbit) != exps:
            continue
        count += 1
        pairs += len(orbit)
        max_roots = max(max_roots, check([pow(w, i, P) for i in exps]))
    print(count, pairs, max_roots)
    assert (count, pairs) == (375, 11440)


def check(union):
    def test(j):
        return det(
            [
                [
                    2 * j - R - 1 if x == y else 2 * R * y * pow(x - y, -1, P) % P
                    for y in union
                ]
                for x in union
            ]
        )

    f, g = [], [1]
    for i in range(10):
        c = (test(i) - sum(u * i**j for j, u in enumerate(f))) % P
        c = c * pow(sum(u * i**j for j, u in enumerate(g)), -1, P) % P
        f = add(f, g, c)
        g = mul(g, [-i, 1])
    assert f[-1] == 2**9
    assert all(test(i) == sum(u * i**j for j, u in enumerate(f)) % P for i in range(15))
    linear = gcd(f, add(power([0, 1], P, f), [0, 1], -1))
    zs = sorted(roots(linear))
    assert len(zs) == len(linear) - 1 == len(set(zs))
    assert all(test(i) == 0 for i in zs)
    assert not any(1 <= i <= R for i in zs)
    half = (P + 1) // 2
    assert [(i - half) % P for i in zs if 1 <= (i - half) % P <= R] == [R // 2]
    z = (R + 1) * half % P
    assert sum(j * u * pow(z, j - 1, P) for j, u in enumerate(f) if j) % P
    return len(zs)


if __name__ == "__main__":
    run()
