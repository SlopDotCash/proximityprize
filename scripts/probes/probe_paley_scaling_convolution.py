"""Exact finite enumeration of the convolution step, with complex arithmetic."""
from cmath import exp, pi
from collections import Counter
from itertools import permutations, product
from random import Random


def run(p, n, rng, mixed, k):
    g = next(x for x in range(2, p) if len({pow(x, i, p) for i in range(p-1)}) == p-1)
    logs = {pow(g, i, p): i for i in range(p-1)}
    chars = [{x: exp(2j * pi * ((i * logs[x]) % (p-1)) / (p-1)) for x in logs}
             for i in range(p-1)]
    inv = lambda x: pow(x, -1, p)
    labels = rng.sample(range(p), 2*n)
    A, C = labels[:n], labels[n:]
    X = lambda a, b, r, s: (a-b)*(r-s)*inv((a-s)*(r-b)) % p
    anchors = list(permutations(A, 2) if mixed else product(A, C))
    rows = lambda a: C if mixed else [x for x in A if x != a]
    cols = lambda b: C if mixed else [x for x in C if x != b]
    mu, nu = Counter(), Counter()
    for a, b in anchors:
        for r, s in product(rows(a), cols(b)):
            if r == s:
                continue
            z = X(a, b, r, s)
            if mixed:
                assert z == (1-X(a, r, b, s)) % p
            mu[z] += 1
            nu[z] += exp(2j * pi * rng.random())
    nu = {z: c/mu.total() for z, c in nu.items()}
    D = [sum(c*theta[x] for x, c in nu.items()) for theta in chars]
    power = {1: 1}
    for _ in range(k):
        tmp = Counter()
        for (x, c), (y, d) in product(power.items(), nu.items()):
            tmp[x*y % p] += c*d
        power = tmp
    q = {x: abs(c) for x, c in power.items()}
    assert sum(q.values()) <= 1+1e-10
    assert abs(sum(v*v for v in q.values())-sum(abs(d)**(2*k) for d in D)/(p-1)) < 1e-12
    I = sorted(range(p-1), key=lambda i: -abs(D[i]))[:int(p**0.5)]
    phase = {i: (D[i]/abs(D[i]))**(k-1) for i in I}
    K = {x: sum(phase[i]*chars[i][x] for i in I)/len(I) for x in logs}
    F = {u: sum(c*K[z*inv(u) % p] for z, c in nu.items()) for u in logs}
    for u in logs:
        assert abs(F[u]-sum(phase[i]*D[i]*chars[i][inv(u)] for i in I)/len(I)) < 1e-10
    target = sum(abs(D[i])**(k+1) for i in I)/len(I)
    assert abs(sum(c.conjugate()*F[u] for u, c in power.items())-target) < 1e-11
    M = {(z, u): abs(F[u])**0.5*abs(K[z*inv(u) % p]) for z, u in product(mu, q)}
    mean = sum(q[u]*mu[z]*M[z, u] for z, u in M)/mu.total()
    assert mean+1e-11 >= target**1.5
    pair = {(x, y): sum(q[u]*M[x, u]*M[y, u] for u in q) for x, y in product(mu, repeat=2)}
    L = n if mixed else n-1
    m = mean*(n-1)/L if mixed else mean
    e, c4, count = 0, 0, 0
    for a, b in anchors:
        for s, w in permutations(cols(b), 2):
            vals = [pair[X(a, b, r, s), X(a, b, r, w)] for r in rows(a) if r not in (s, w)]
            e += sum(vals)
            c4 += sum(x*y for x, y in permutations(vals, 2))
            count += len(vals)*(len(vals)-1)
    e /= len(anchors)*L**3
    c4 /= len(anchors)*L**4
    assert e+1e-12 >= m*m-m/L
    assert c4+1e-12 >= e*e-e/L
    assert count == n**2*(n-1)**2*(n-2)*(n-3 if mixed else n-2)
    return count


if __name__ == '__main__':
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions to verify this calculation")
    rng = Random(91111)
    checks = [run(p, n, rng, mixed, k) for p, n in [(17, 4), (29, 5), (67, 4), (101, 5)]
              for mixed in (False, True) for k in (1, 2, 3, 12)]
    print(f'{len(checks)} cases, {sum(checks)} ordered sextuples')
