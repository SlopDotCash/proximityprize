"""Exact arithmetic, local identities and finite algebra controls. Python standard library."""

import argparse
from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
if not __debug__:
    raise RuntimeError("This verifier requires Python assertions")

N = 2**30
P = 2**158 + 192 * N + 1
D = N // 4 - 2
assert P > 100 * N * N and P % 3 == 2


def power_gt(q, a):  # verify 2**q > a by rounding q downward
    d = 16384
    t = int(q * d // 1)
    return (a.denominator**d << max(t, 0)) > (a.numerator**d << max(-t, 0))


def verify(n, m, E):
    h = (2 * m).bit_length()
    assert m % 4 and check_top_level(n, E, h)
    print("length", n, "degree", m, "first forbidden index sum", E)
    for k in (0, 3, 6, 9, 11):
        width = n // (2 << k)
        a = Q(981, 1000) if k <= 6 else Q(980, 1000) if k == 9 else Q(975, 1000)
        b = Q(200, 1000)
        # Geometric means of the absolute projected minors divided by 2^h.
        assert power_gt(2 * (158 * (Q(13 * E, 6 * n) - Q(12, width)) - h), 3 * a * a)
        if k > 9:
            continue
        assert power_gt(2 * (158 * (Q(2 * E, n) - Q(12, width)) - h), 3 * b * b)
        weight = Q(2001, 2000) if k <= 6 else Q(999, 1000)
        assert 4 * (12 * a * a + 18 * b * b) > (7 * weight) ** 2
        print("  level", k, "two minor floors", a, b, "block factor", weight)
    assert Q(2001, 2000) * Q(511, 512) + Q(999, 1000) * Q(7, 4096) > 1
    # Exceptional alignment transfers one extra test per second-block index.
    assert 158 * (Q(n, 20) - 2) > (n // 4) * (n.bit_length() - 1)
    assert 158 * (Q(E, 3 * n) - Q(4, n // 1024)) > 4
    assert Q(980, 1000) ** 2 * 16 > 9
    # The first two levels suffice for v >= 3/5.
    assert power_gt(Q(6, 5), 2 / Q(980, 1000) ** 2)
    # For 1/4 <= v < 3/5 use the adjacent and two-step minors.
    assert power_gt(Q(1, 2), 4 / (3 * Q(980, 1000) ** 2))
    # For 1/8 <= v < 1/4 the last pair starts two levels later.
    assert power_gt(Q(1, 4), 2 * (Q(76, 100) ** 2 - Q(1, 5) ** 2) / Q(980, 1000) ** 2)
    assert Q(76, 100) + Q(975, 4000) > 1
    if m == D:
        print("min degree", m - E + 2, "min span", m - E + 1)
    if n in (4 * m + 8, 4 * m + 4):
        c = (m + 2 - 3 * (n - 4 * m) + 2) // 3
        assert (
            3 * (m + c - 1 + (n - 4 * m) - 2)
            < 4 * m - 4
            <= 3 * (m + c + (n - 4 * m) - 2)
        )
        print("plane lower bound", c)
    if n == 8 * m + 8:
        assert 2 * (9 + 1) - 3 * 6 == 2
        print("six-fiber lower bound", m - 8)


def check_top_level(n, E, h):
    for a, b, bonus in [(2, 3, 1), (5, 6, 1), (3, 4, Q(3, 2)), (4, 5, Q(3, 2))]:
        s, t = a & -a, b & -b
        r = (2 + Q(2, b) - Q(1, a)) * E / n - Q(2 * s + 2 * t + 2, n // 2)
        assert power_gt(2 * (158 * r + bonus - h), Q(3 * s * t))
    assert 158 * (3 * E // 4 - 12) > (n // 4) * (n.bit_length() - 1)
    assert 512**8 < P
    return True


verify(N, D, 93_360_000)
verify(N, D + 1, 93_360_000)
verify(N // 2, D // 2, 45_120_000)
verify(N, D // 2, 90_240_000)

# A,C polynomial coefficients, entries (z exponent,w exponent): coefficient
A = {(3, 1): 2, (0, 1): 1, (4, 0): -1, (1, 0): -2}
C = {(5, 1): 1, (2, 1): 5, (3, 0): -5, (0, 0): -1}
for f in A, C:
    for j in range(3):
        r = [0] * 3
        for (z, w), u in f.items():
            r[(z + w - j) % 3] += u * comb(z, j)
        assert not any(r)
    assert len({(z + w) % 3 for z, w in f}) == 1
y = [0] * 10
for (z, w), u in A.items():
    for (r, s), v in C.items():
        y[z + r] += (w - s) * u * v
assert y == [-1, 0, 0, 3, 0, 0, -3, 0, 0, 1]
print("cyclic identities, fixed jets and determinant", y)

# Each stabilizer contains all automorphisms trivial on zeta_16.
for n in [N, N // 2]:
    for i, j, d in [(9, 5, 4), (5, 3, 2)]:
        a = pow(i * pow(j, -1, n), d, n)
        assert a % 32 == 17 and pow(a, n // 16, n) == 1 and pow(a, n // 32, n) != 1
print("Galois stabilizer passed")


# Ring F2[x]/(x^8+1) via cyclic multiplication.
def subst(f, a):
    r = 0
    for j in range(8):
        if f >> j & 1:
            r ^= 1 << (a * j % 8)
    return r


def mul(f, g):
    r = 0
    for i in range(8):
        if g >> i & 1:
            r ^= (f << i | f >> (8 - i)) & 255
    return r


def wedge(f, g, a, b):
    return mul(subst(f, a), subst(g, b)) ^ mul(subst(f, b), subst(g, a))


count = 0
for f, g in product(range(256), repeat=2):
    if not wedge(f, g, 2, 3):
        assert not wedge(f, g, 5, 6) and not wedge(f, g, 6, 7)
        count += 1
print("truncated mod-2 test", count, "antecedents of 65536")


def counts(t):
    return tuple(t.count(j) for j in range(3))


def line(t):
    i, j, k = counts(t)
    return i - k, j - k


def steps(t):
    return tuple(a - b for a, b in zip(line(t[::2]), line(t[1::2])))


ok = [t for t in product(range(4), repeat=4) if steps(t) == (0, 0)]
assert all(counts(t[::2]) == counts(t[1::2]) for t in ok)
for t, u in product(ok, repeat=2):
    if line(t) == line(u):
        assert all(d % 4 == 0 for d in counts(t + u))
print("missing conductor tests", len(ok), "four-blocks", len(ok) ** 2, "paired blocks")


# True split triples from the campaign at order 16 with pullbacks.
# Also test arbitrary split locators via rational maps over P on selected roots.
def locator(xs):
    f = [1]
    for x in xs:
        f = [(a - x * b) % P for a, b in zip(f + [0], [0] + f)]
    return f


def moment_test(sets):
    for sign in [1, -1]:
        sites = [[pow(x, sign, P) for x in s] for s in sets]
        f, g, h = map(locator, sites)
        e = next(i for i in range(len(f)) if f[i] != g[i])
        vec = ((f[e] - h[e]) % P, (g[e] - h[e]) % P)
        assert vec[0] * vec[1] * (vec[0] - vec[1]) % P
        for a, b, c in zip(f, g, h):
            assert ((a - c) * vec[1] - (b - c) * vec[0]) % P == 0
        for j in range(2 * e):
            a, b, c = [sum(pow(x, j, P) for x in s) % P for s in sites]
            if j < e:
                assert a == b == c
            if j == e:
                assert a != b
            assert ((a - c) * vec[1] - (b - c) * vec[0]) % P == 0
        print("moment line", len(f) - 1, sign, e)


for k in (1, 2, 4):
    n = 16 * k
    w = next(
        pow(i, (P - 1) // n, P)
        for i in range(2, 200)
        if pow(i, (P - 1) // 2, P) == P - 1
    )
    moment_test(
        [
            [pow(w, i + 16 * j, P) for i in t for j in range(k)]
            for t in ((0, 1, 8), (2, 9, 10), (3, 5, 7))
        ]
    )
# Generic degree-m affine lines of monic polynomials with identical high coefficients.
# The fibers need not split. Check the jets using Newton recurrence.
for m, e in [(9, 4), (17, 6), (23, 10)]:
    f = [1] + [i * i + 1 for i in range(m)]
    g = [0] * e + [i + 2 for i in range(m - e + 1)]
    rows = []
    for a in (3, 7, 17):
        b = [(x + a * y) % P for x, y in zip(f, g)]
        t = [m]
        for j in range(1, 2 * e + 1):
            t.append((-j * b[j] - sum(b[l] * t[j - l] for l in range(1, j))) % P)
        rows.append(t)
    for j, (a, b, c) in enumerate(zip(*rows)):
        assert (
            ((a - c) * (-10) - (b - c) * (-14)) % P == 0
            if j < 2 * e
            else ((a - c) * (-10) - (b - c) * (-14)) % P != 0
        )
print("generic Newton cutoff controls passed")

# Orbit classes for reductions in Q(zeta_16).
# test residue class counting at all starting offsets for the two blocks.
for e in range(1, 400):
    for sign in (-1, 1):
        for j in range(1, 16, 2):
            assert 16 * sum((sign * x - j) % 16 == 0 for x in range(e, 2 * e)) >= e - 16
        for a, b in [(2, 3), (5, 6), (3, 4), (4, 5)]:
            num = sum(a * x >= e and b * x < 2 * e for x in range(1, e + 1, 2))
            assert 2 * a * b * (num + 1) >= (2 * a - b) * e
print("second block rounding passed")


def check_alignment():
    rng = Random(7889)

    def det(x, y):
        return x[0] * y[1] - x[1] * y[0]

    def sq(x):
        return sum(abs(a) ** 2 for a in x)

    def wedge(x, y):
        return det((x[0] - x[2], x[1] - x[2]), (y[0] - y[2], y[1] - y[2]))

    def project(x):
        return [3 * a - sum(x) for a in x]

    def dot(x, y):
        return sum(a * b.conjugate() for a, b in zip(x, y))

    # Using 3 times the projected vectors. Integral Gaussian inputs and weights 2,2,2,1.
    for _ in range(2000):
        L = [
            [complex(rng.randrange(-6, 7), rng.randrange(-6, 7)) for j in range(3)]
            for i in range(4)
        ]
        A = list(map(project, L))
        G = [[dot(u, v) for v in A] for u in A]
        weights = [2, 2, 2, 1]
        tr = sum(weights[i] * G[i][i].real for i in range(4))
        tr2 = sum(
            weights[i] * weights[j] * (G[i][j] * G[j][i]).real
            for i, j in product(range(4), repeat=2)
        )
        minors = sum(
            weights[i]
            * weights[j]
            * (27 * wedge(L[i], L[j]) * wedge(L[i], L[j]).conjugate()).real
            for i in range(4)
            for j in range(i)
        )
        assert tr**2 - tr2 == 2 * minors and tr**2 >= 4 * minors
    print("2000 exact small Gaussian Cauchy-Binet/area checks passed")
    # A rank zero column pays one even if the other is nonzero. Test both zero options.
    P = list(product(range(2), repeat=2))

    def gain(a, b):
        if a == (0, 0) and b == (0, 0):
            return 2
        return int(not det(a, b))

    count = 0
    for u, up, v, w in product(P, repeat=4):
        if det(u, up):
            continue
        # v=V2, w=V4. Case W34 has a forced zero column at v in W23 at both j and j'.
        for target in [0, 1]:
            if target and v != (0, 0):
                continue
            if det(u, (v, w)[target]):
                continue
            total = sum(gain(x, y) for x in (u, up) for y in (v, w))
            assert total >= 2 + 2 * target
            count += 1
    print(count, "aligned local vector cases passed")
    checks = 0
    for n in (64, 128, 256, 512, 1024):
        for s in (1, 2, 4, 8):
            w = n // (2 * s)
            for e in range(1, n // 10 + 1):
                for f in {1, e, n // 10 + 1 - e}:
                    J = range(-w + 1, w, 2)

                    def first(i, n=n, e=e, f=f):
                        return i % n < e or (-i) % n < f

                    def second(i, n=n, e=e, f=f):
                        return int(e <= i % n < 2 * e) - int(f <= (-i) % n < 2 * f)

                    sets = []
                    for a, b in [(2, 3), (3, 4)]:
                        Q = {
                            j
                            for j in J
                            if (e if j > 0 else f) <= s * a * abs(j)
                            and s * b * abs(j) < 2 * (e if j > 0 else f)
                        }
                        assert all(
                            second(s * a * j) == second(s * b * j) != 0 for j in Q
                        )
                        assert len(Q) * 6 * n >= w * (e + f) - 12 * n
                        sets.append(Q)
                    assert sets[0].isdisjoint(sets[1])
                    U = sets[0] | sets[1]
                    assert all(
                        (j - w if j > 0 else j + w) not in U
                        and not first(s * 3 * (j + w))
                        for j in U
                    )
                    for a in (2, 3, 4):
                        assert (
                            sum(first(s * a * j) for j in J) * n
                            >= w * (e + f) - 2 * (a & -a) * n
                        )
                    checks += 1
    print(checks, "interval and mate checks passed")


check_alignment()
