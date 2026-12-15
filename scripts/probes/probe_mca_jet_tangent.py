"""Regular and boundary controls for the fixed-challenge tangent argument."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

P = 65537


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def add(*args):
    out = [0]*max(map(len, args))
    for f in args:
        for i, v in enumerate(f):
            out[i] = (out[i]+v) % P
    return trim(out)


def mul(*args):
    out = [1]
    for f in args:
        v = [0]*(len(out)+len(f)-1)
        for i, a in enumerate(out):
            for j, b in enumerate(f):
                v[i+j] = (v[i+j]+a*b) % P
        out = trim(v)
    return out


def diff(a):
    return trim([i*v % P for i, v in enumerate(a)][1:])


def order(f, x):
    d = 0
    while f and sum(v*x**i for i, v in enumerate(f)) % P == 0:
        d += 1
        f = diff(f)
    return d if f else P


def matrix_rank(rows):
    basis = {}
    for row in rows:
        for i in sorted(basis):
            if row[i]:
                row = [(u-row[i]*v) % P for u, v in zip(row, basis[i])]
        if any(row):
            i = next(j for j, v in enumerate(row) if v)
            basis[i] = [v*pow(row[i], -1, P) % P for v in row]
    return len(basis)


def check(n, k, size):
    # L(U) = V^3 (U/C)'', where C is a size-site divisor of V.
    factors = [[-x, 1] for x in range(1, n+1)]
    c, d = mul(*factors[:size]), mul(*factors[size:])
    a = add(mul([2], diff(c), diff(c)), mul([-1], c, diff(diff(c))))
    b, s = mul([-2], c, diff(c)), mul(c, c)
    a, b, s = (mul(d, d, d, t) for t in (a, b, s))

    def linear(q):
        return add(mul(a, q), mul(b, diff(q)), mul(s, diff(diff(q))))

    assert max(map(len, (a, b, s))) - 1 + k-1 == 3*n+k-size-1
    assert not linear(c) and not linear(mul(c, [0, 1]))
    assert [order(s, i) for i in range(1, n+1)] == [2]*size+[3]*(n-size)
    for i, t in enumerate(factors, 1):
        assert order(linear(t), i) >= 3
        assert order(linear(mul(t, t)), i) >= 3
        assert order(linear(mul(t, t, t)), i) >= 3
        assert order(a, i) == 0 if i <= size else order(a, i) >= 3
    images = [linear([0]*j+[1]) for j in range(k)]
    assert matrix_rank([f+[0]*(4*n-len(f)) for f in images]) == size

    # Compare the two Taylor equations in the kernel basis C, X*C.
    assert matrix_rank([(f+[0, 0, 0])[k:k+2] for f in (c, [0]+c)]) == 2+size-k
    if size == k:
        direction = [0]*k+[1]
        for z in (0, 1, 7, P-1):
            p = mul([z], add(direction, mul([-1], c)))
            assert len(p) <= k
            q = add(p, mul([-z], direction))
            assert not linear(q)
            hits = sum(order(q, i) > 0 for i in range(1, n+1))
            assert hits == (k if z else n)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    for n in (8, 12, 16):
        for k in range(4, n):
            check(n, k, k)
            check(n, k, k-1)
    print("24 regular and 24 boundary operators verified.")
