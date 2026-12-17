#!/usr/bin/env python3
"""Exact 1136-plane obstruction; an injective grid with no smoothness hypothesis."""

import argparse
from itertools import combinations
from collections import Counter

P = 65537


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def trim(a):
    a = [x % P for x in a]
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def add(a, b):
    return trim(
        [
            (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))
        ]
    )


def neg(a):
    return trim([-x for x in a])


def sub(a, b):
    return add(a, neg(b))


def mul(a, b):
    out = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def divrem(a, b):
    require(bool(b), "polynomial division by zero")
    a = list(a)
    q = [0] * max(0, len(a) - len(b) + 1)
    inv = pow(b[-1], -1, P)
    while a and len(a) >= len(b):
        k = len(a) - len(b)
        c = a[-1] * inv % P
        q[k] = c
        for j in range(len(b)):
            a[k + j] = (a[k + j] - c * b[j]) % P
        while a and not a[-1]:
            a.pop()
    return trim(q), tuple(a)


MOD = trim([-3] + [0] * 7 + [1])
ONE = (1,)


def fm(a, b):
    return divrem(mul(a, b), MOD)[1]


def fp(a, n):
    out = ONE
    while n:
        if n & 1:
            out = fm(out, a)
        a = fm(a, a)
        n //= 2
    return out


def fi(a):
    r, s, u, v = MOD, a, (), ONE
    while s:
        q, t = divrem(r, s)
        r, s, u, v = s, t, v, sub(u, mul(q, v))
    require(len(r) == 1, "noninvertible extension element")
    out = divrem(mul(u, (pow(r[0], -1, P),)), MOD)[1]
    require(fm(a, out) == ONE, "inverse check")
    return out


def ecadd(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (
        (v - y) * pow((u - x) % P, -1, P)
        if x != u
        else (3 * x * x - 1) * pow(2 * y, -1, P)
    ) % P
    z = (slope * slope - x - u) % P
    return z, (slope * (x - z) - y) % P


def ecmul(n, a):
    out = None
    while n:
        if n & 1:
            out = ecadd(out, a)
        a = ecadd(a, a)
        n //= 2
    return out


def det3(m):
    a, b, c = m
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    ) % P


def main():
    require(pow(3, (P - 1) // 2, P) == P - 1 and P < 2**32, "Fermat-prime certificate")
    theta = (0, 1)
    f = theta
    for _ in range(8):
        f = fp(f, P)
    require(f == theta, "Frobenius degree eight")
    f = theta
    for _ in range(4):
        f = fp(f, P)
    r, s = MOD, sub(f, theta)
    while s:
        r, s = s, divrem(r, s)[1]
    require(len(r) == 1, "Rabin irreducibility certificate")
    Q = (17727, 28728)
    R = (1, 0)
    require((Q[1] ** 2 - Q[0] ** 3 + Q[0]) % P == 0, "Q on elliptic curve")
    require(ecmul(32, Q) is None and ecmul(16, Q) is not None, "order 32")
    require(R not in [ecmul(i, Q) for i in range(32)], "independent two-torsion")
    pts = [ecadd(ecmul(2 * i + 1, Q), ecmul(j, R)) for i in range(16) for j in range(2)]
    require(len(set(pts)) == 32 and None not in pts, "coset of order 32")
    vec = [(1, x, y, x * x % P) for x, y in pts]
    planes = {}
    for triple in combinations(range(32), 3):
        rows = [vec[i] for i in triple]
        n = tuple(
            ((-1) ** j * det3([r[:j] + r[j + 1 :] for r in rows])) % P for j in range(4)
        )
        require(any(n), "no three collinear")
        inv = pow(next(x for x in n if x), -1, P)
        n = tuple(x * inv % P for x in n)
        planes[n] = planes.get(n, 0) + 1
    require(
        Counter(planes.values()) == Counter({4: 1136, 1: 416}), "complete plane census"
    )
    # C^{-1}(1,x,y,x^2)=(W,X,U,V), where C's last two columns are
    # (1,t,t^2,t^3) and its derivative. All calculations are in F_P[t]/(t^8-3).
    rows = []
    for x, y in pts:
        W = trim([x * x, 0, -3 * x, 2])
        iw = fi(W)
        rows.append((fm(trim([y, -2 * x, 1]), iw), iw, fm(trim([x, -1]), iw)))
    require(len({x for x, u, v in rows}) == 32, "injective transformed evaluation grid")
    labels = set()
    for n, tcount in planes.items():
        if tcount != 4:
            continue
        inv = fi(trim(n))
        der = trim([n[1], 2 * n[2], 3 * n[3]])
        label = fm(der, inv)
        require(label not in labels, "distinct finite label")
        labels.add(label)
        intercept = fm((-n[3] % P,), inv)
        slope = fm((-n[2] % P,), inv)
        hits = [
            i
            for i, (x, u, v) in enumerate(rows)
            if sub(add(u, fm(label, v)), add(intercept, fm(slope, x))) == ()
        ]
        source = [
            i for i, r in enumerate(vec) if sum(a * b for a, b in zip(n, r)) % P == 0
        ]
        require(hits == source and len(hits) == 4, "literal four-hit decoder")
        i, j, k = hits[:3]
        xi, ui, vi = rows[i]
        xj, uj, vj = rows[j]
        xk, uk, vk = rows[k]
        circuit = sub(fm(sub(xj, xi), sub(vk, vi)), fm(sub(xk, xi), sub(vj, vi)))
        require(bool(circuit), "nonjoint affine witness")
    require(len(labels) == 1136, "all 1136 actual labels")
    print(
        "PASS: 1136 distinct finite nonjoint four-hit labels on an injective 32-site grid."
    )
    print(
        "Field: F_(65537^8), modulus T^8-3; 1136 four-point planes, 416 ordinary planes."
    )
    print(
        "This grid is not asserted to be a multiplicative coset; no smooth-grid closure."
    )


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    main()
