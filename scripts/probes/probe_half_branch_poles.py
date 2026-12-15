"""Check the pole residues and degree-seven interpolation in half-branch-escape.md."""

import argparse
from fractions import Fraction as Q
from itertools import pairwise, permutations
from math import prod

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
if not __debug__:
    raise RuntimeError("This verifier requires Python assertions")


def det(rows):
    n = len(rows)
    return sum(
        (-1) ** sum(j > k for i, j in enumerate(s) for k in s[i + 1 :])
        * prod(row[j] for row, j in zip(rows, s))
        for s in permutations(range(n))
    )


def interpolate(a, v):
    # Return coefficients in ascending order.
    return [
        sum(
            y
            / prod(x - t for t in a if x != t)
            * [prod(t for t in a if x != t), x - sum(a), 1][j]
            for x, y in zip(a, v)
        )
        for j in range(3)
    ]


def ev(c, x):
    return sum(y * x**i for i, y in enumerate(c))


def kernel(a, t, S, N, Sp, Np):
    # Solve for w0,w1,w2,D0 by maximal minors in the generic rank case.
    L = [x * S - N for x in a]
    top = [y / prod(x - t0 for t0 in a if x != t0) for x, y in zip(a, L)]
    rows = [
        [4 * x * top[j] - (S + t[i] * L[i] if j == i else 0) for j in range(3)] + [Q(1)]
        for i, x in enumerate(a)
    ]
    k = [(-1) ** j * det([row[:j] + row[j + 1 :] for row in rows]) for j in range(4)]
    A = interpolate(a, [y * w for y, w in zip(L, k)])
    C = interpolate(a, [(x * Sp - Np) * w for x, w in zip(a, k)])
    D = [k[3], 4 * A[2]]
    for i, x in enumerate(a):
        assert ev(A, x) == L[i] * k[i]
        assert ev(D, x) == (S + t[i] * L[i]) * k[i]
        assert ev(C, x) == (x * Sp - Np) * k[i]
    return A, C, D


def differences(v):
    return [b - a for a, b in pairwise(v)]


def local():
    a = list(map(Q, [0, 1, 3]))
    # Monic squarefree cubic making every t_i zero, and generic alternatives.
    polys = [
        [Q(18, 25), Q(96, 25), Q(-449, 100), Q(1)],
        [Q(7), Q(11), Q(2), Q(1)],
        [Q(-40), Q(38), Q(-11), Q(1)],
    ]
    residues = contacts = identities = 0
    for idx, P in enumerate(polys):
        c, b, h, _ = P
        assert h * h * b * b - 4 * b**3 - 4 * h**3 * c - 27 * c * c + 18 * h * b * c
        t = [
            sum(1 / (x - y) for y in a if x != y)
            + ev([b, 2 * h, 3], x) / (4 * ev(P, x))
            for x in a
        ]
        assert (not any(t)) == (idx == 0)
        series = []
        for i in range(2, 15):
            x = Q(i)
            S, N, Sp, Np = x * x + 7, 2 * x * x + x + 5, 2 * x, 4 * x + 1
            A, C, D = kernel(a, t, S, N, Sp, Np)
            assert any(A)
            series.append(A + C + D)
            # Fixed mark, T=a+m t+k t². Compute b'/b and H'/H by division of jets.
            for j, z in enumerate(a):
                m, k, jlog = Q(i + 1), Q(i * i + 5), Q(1, i)
                glog = Q(15, 2) / x
                bterm = (
                    glog
                    - 4 * jlog
                    - k / m
                    - m * sum(1 / (z - u) for u in a if u != z)
                    - (Sp * z + S * m - Np) / (S * z - N)
                )
                hterm = 4 * k / m - m * ev([b, 2 * h, 3], z) / ev(P, z)
                K = 4 * jlog - glog + bterm + hterm / 4
                assert ev(A, z) * K + ev(C, z) + ev(D, z) * m == 0
                contacts += 1
            # Simple pole T=I/J with I(0)=q, J=t. Compute residue before cancellation.
            # H=W²/(J*P_hom(I,J)), W=I'J-IJ', hence log residue -1.
            q = Q(1 + i * i)
            res = A[2] * q * q * Q(15, 4) - D[1] * q * q
            assert res == -A[2] * q * q / 4
            residues += bool(res)
            if idx == 0:
                assert A[2] == 0 and D[0]
                scale = D[0] / S
                assert A == [-N * scale, S * scale, 0] and C == [
                    -Np * scale,
                    Sp * scale,
                    0,
                ]
                z = N / S
                for vel in [Q(0), Q(i + 2)]:
                    slope = Sp * z + S * vel - Np
                    assert slope and ev(A, z) == 0
                    assert ev(C, z) + ev(D, z) * vel == scale * slope
                    identities += 1
        for values, degree in zip(zip(*series), [6, 6, 6, 5, 5, 5, 6, 6]):
            for _ in range(degree + 1):
                values = differences(values)
            assert not any(values)
    print(
        "Fixed jets",
        contacts,
        "nonzero pole residues",
        residues,
        "exceptional moving slopes",
        identities,
    )
    assert residues == 26 and identities == 26
    # Cleared collinearity condition at r=a_i gives independent equations on t.
    for a in permutations(map(Q, [0, 1, 3])):
        mat = []
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            row = [0] * 3
            row[j], row[k] = a[j] - a[i], a[i] - a[k]
            mat.append(row)
        assert abs(det(mat)) == 2 * abs(prod(a[i] - a[i - 1] for i in range(3)))
    print("Collinearity determinants passed in all six orders")


def bounds():
    n = 1 << 30
    d = n // 4 - 1
    p = n * ((1 << 128) + 192) + 1
    assert p > 100 * n * n

    # Independent binary searches for the first allowed integers.
    def first(f):
        lo, hi = -1, 4 * d
        assert not f(lo) and f(hi)
        while hi - lo > 1:
            m = (lo + hi) // 2
            if f(m):
                hi = m
            else:
                lo = m
        return hi

    def marking(rho, delta):
        b = 6 + rho + delta
        R3 = first(lambda r: 2 * r >= d - b)
        s = first(
            lambda s: 2 * d + 3 * rho - 1 + 1 + 4 + delta + s >= 3 * d - rho - delta
        )

        def excess(r):
            return 4 * b - 4 + 6 * r

        R = first(lambda r: 4 + 2 * r + excess(r) + excess(r) + r >= s)
        U = first(lambda u: u + (u - 4 - 2 * R) + R >= s)
        print("rho delta | R3 | s R4 U:", rho, delta, "|", R3, "|", s, R, U)
        assert (
            R == (d - 12 * rho - 10 * delta - 48 + 14) // 15
            and U == (s + 4 + R + 1) // 2
        )

        # For each R the combined U lower envelope is the maximum of
        # an increasing and decreasing affine function. Search their crossing.
        D = 2 * d + 6 - 4 * b
        cross = first(lambda r: s + 4 + r >= D - 5 * r)
        Ujoint = min((max(s + 4 + r, D - 5 * r) + 1) // 2 for r in (cross - 1, cross))
        Rjoint = first(lambda r: 3 * (8 * r + 4 * b) >= 2 * d + 6 + 3 * r)
        assert Ujoint == (7 * d - 18 - 24 * rho - 14 * delta + 11) // 12
        assert Rjoint == (2 * d + 6 - 12 * b + 20) // 21
        assert 9 * 100 < 4 * d + 32 - 8 * b
        print("with degree seven: R4 U", Rjoint, Ujoint)

    for rho, delta in [(2, 1), (2, 0), (1, 0)]:
        marking(rho, delta)


def lift_check():
    # Determine the coefficients of A directly from values and derivatives.
    marks = [Q(0), Q(1), Q(3)]
    targets = list(map(Q, [4, 7, 11, 12]))

    def solve(rows):
        for i, row in enumerate(rows):
            j = next(k for k in range(i, len(rows)) if rows[k][i])
            rows[i], rows[j] = rows[j], rows[i]
            rows[i] = [v / rows[i][i] for v in rows[i]]
            for k in range(len(rows)):
                if k != i:
                    rows[k] = [u - rows[k][i] * v for u, v in zip(rows[k], rows[i])]
        return [row[-1] for row in rows]

    count = 0
    for q in targets:
        for e in (1, 2):

            def lift(r, e=e, q=q):
                # monic diagonal of degree eight
                roots = marks + targets + [r]

                def jet(a):
                    other = list(roots)
                    other.remove(a)
                    deriv = prod(a - y for y in other)
                    half = sum(
                        prod(a - y for j, y in enumerate(other) if j != i)
                        for i in range(len(other))
                    )
                    return deriv, half

                rows = []
                for a in marks:
                    u, v = jet(a)
                    rows.append([a**i for i in range(8)] + [-u])
                    rows.append([Q(0)] + [i * a ** (i - 1) for i in range(1, 8)] + [-v])
                rows.append([Q(0)] * 7 + [Q(1), Q(-1)])
                rows.append([q**i for i in range(8)] + [-(e - 1) * jet(q)[0] / (2 * e)])
                return solve(rows)

            left, right = lift(Q(0)), lift(Q(1))
            for a in targets:
                f = lift(a)
                assert all(x + a * (y - x) == z for x, y, z in zip(left, right, f))
                assert (ev(f, a) == 0) == (a == q)
                count += 1
    print("Degree-seven specialization tests", count)


if __name__ == "__main__":
    local()
    lift_check()
    bounds()
