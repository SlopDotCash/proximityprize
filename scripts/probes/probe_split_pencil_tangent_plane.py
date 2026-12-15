"""Independent direct computation of the tangent plane series on cubic controls.
Uses the second named prime so all three target marks are in the ground field.
Tests identities only. The production inequalities are proved separately.
"""

import argparse
from itertools import permutations

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
if not __debug__:
    raise RuntimeError("This verifier requires Python assertions")

p = 2**159 + 13 * 2**30 + 1


def trim(t):
    q = [a % p for a in t]
    while q and q[-1] == 0:
        q.pop()
    return q


def add(*fs):
    t = [0] * max(map(len, fs))
    for f in fs:
        for i, a in enumerate(f):
            t[i] += a
    return trim(t)


def prod(*fs):
    t = [1]
    for f in fs:
        if type(f) == int:
            f = [f]
        q = [0] * (len(t) + len(f) - 1)
        for i, a in enumerate(t):
            for j, b in enumerate(f):
                q[i + j] += a * b
        t = trim(q)
    return t


def derivative(f):
    return trim(i * c for i, c in enumerate(f) if i)


def divide(f, g):
    assert g
    r = f.copy()
    q = [0] * max(0, len(f) - len(g) + 1)
    d = pow(g[-1], -1, p)
    while len(r) >= len(g):
        i = len(r) - len(g)
        q[i] = a = r[-1] * d % p
        for j, b in enumerate(g):
            r[i + j] = (r[i + j] - a * b) % p
        while r and not r[-1]:
            r.pop()
    return q, r


def exact(f, g):
    q, r = divide(f, g)
    assert not r
    return q


def gcd(f, g):
    while g:
        f, g = g, divide(f, g)[1]
    return f


def root(n):
    return next(
        w
        for i in range(2, 500)
        if (w := pow(i, (p - 1) // n, p)) != 1
        and pow(w, n, p) == 1
        and (n == 3 or pow(w, n // 2, p) != 1)
    )


def eval_at(f, x):
    return sum(a * pow(x, i, p) for i, a in enumerate(f)) % p


def order(f):
    return next(i for i, v in enumerate(f) if v)


def test(k):
    n = 16 * k
    m = 3 * k
    w, t = root(n), root(3)

    def loc(*indices):
        return prod(*[[-pow(w, i + 16 * j, p), 1] for i in indices for j in range(k)])

    a, b, c = loc(0, 1, 8), loc(2, 9, 10), loc(3, 5, 7)
    f, g = prod(a, eval_at(b, w**3)), prod(b, eval_at(a, w**3))
    exact(add(f, prod(-1, g)), c)
    l = (t * t - 1) * pow(t - t * t, -1, p) % p
    I = add(prod(l, t, f), g)
    J = add(prod(l, f), g)
    marks = prod(a, b, c)
    assert len(exact(add(prod(I, I, I), prod(-1, J, J, J)), marks)) == 1
    W = add(prod(derivative(I), J), prod(-1, I, derivative(J)))
    X = [0, 1]
    H = [-1] + [0] * (n - 1) + [1]
    R = prod(2, X, H, W)
    K = add(prod(2, X, derivative(H), W), prod(X, H, derivative(W)), prod(1 - n, H, W))

    def tang(U):
        return add(prod(K, U), prod(-1, R, derivative(U)))

    G, L = tang(I), tang(J)
    common = gcd(G, L)
    G, L = exact(G, common), exact(L, common)
    rad = exact(W, gcd(W, derivative(W)))
    off = len(exact(rad, gcd(rad, prod(X, H)))) - 1
    assert max(len(G), len(L)) - 1 == n + m + off
    A = add(
        prod(2, I, I, I, J, G),
        prod(J, J, J, J, G),
        prod(-1, I, I, I, I, L),
        prod(-2, I, J, J, J, L),
    )
    C = add(
        prod(I, I, I, I, I, G),
        prod(5, I, I, J, J, J, G),
        prod(-5, I, I, I, J, J, L),
        prod(-1, J, J, J, J, J, L),
    )
    rows = [[exact(h, prod(marks, marks, marks)) for h in [prod(J, A), prod(I, A), C]]]
    for _ in range(2):
        rows.append([derivative(h) for h in rows[-1]])
    det = add(
        *(
            prod(
                (-1) ** sum(v[i] > v[j] for i in range(3) for j in range(i + 1, 3)),
                *(rows[i][v[i]] for i in range(3)),
            )
            for v in permutations(range(3))
        )
    )
    bound = n - 3 * m + off
    assert det and max(map(len, rows[0])) <= bound + 1
    residual = exact(det, prod(W, W))
    assert len(residual) - 1 <= 3 * bound - 6 - 2 * (2 * m - 2)
    print(
        "n",
        n,
        "degree",
        m,
        "c",
        off,
        "residual series bound",
        bound,
        "Wronskian degree",
        len(det) - 1,
        "boundary weights",
        order(det),
        3 * bound - 6 - len(det) + 1,
    )


for k in [1, 2, 4, 8]:
    test(k)
