#!/usr/bin/env python3
"""Exact finite checks for the order-32 eleven-site projection obstruction.

No field extensions are sampled. The charts, elimination, cyclotomic
norms, odd orbit reductions and projection gcd tests are integer arithmetic.
"""

from collections import Counter
from itertools import (
    combinations as C,
    combinations_with_replacement as cwr,
    permutations as P,
)
from math import gcd, isqrt


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


# Incidence classification.
V = range(11)


def cycle(seq):
    return {tuple(sorted(p)) for p in zip(seq, seq[1:] + seq[:1])}


leaves = [
    cycle(list(range(7))),
    cycle([0, 1, 2]) | cycle([3, 4, 5, 6]),
    cycle([0, 1, 2]) | cycle([0, 3, 4, 5]),
    cycle([0, 1, 2]) | cycle([0, 3, 1, 4]),
]


def systems(edges):
    left = set(C(V, 2)) - edges

    def visit(s):
        if not left:
            yield tuple(sorted(s))
            return
        best = None
        for i, j in left:
            poss = [
                tuple(sorted((i, j, k)))
                for k in V
                if i != k
                and j != k
                and tuple(sorted((i, k))) in left
                and tuple(sorted((j, k))) in left
            ]
            if not poss:
                return
            if best is None or len(poss) < len(best):
                best = poss
            if len(best) == 1:
                break
        for t in best:
            left.difference_update(C(t, 2))
            yield from visit(s + (t,))
            left.update(C(t, 2))

    yield from visit(())


def leave_group(E):
    d = Counter(sum(E, ()))
    least = min((i for i in V if not d[i]), default=11)
    for z in P(range(least)):
        if not all(d[i] == d[z[i]] for i in range(least)):
            continue
        if {tuple(sorted((z[i], z[j]))) for i, j in E} != E:
            continue
        for q in P(range(least, 11)):
            yield z + q


def reps(E):
    S = set(systems(E))
    print("systems", len(S))
    A = list(leave_group(E))
    print("autos", len(A))
    while S:
        t = min(S)
        orb = {tuple(sorted(tuple(sorted(p[i] for i in b)) for b in t)) for p in A}
        S -= orb
        yield t, len(orb)


def growth(T):
    vertices = set(sum(T, ()))

    def step(order, rec, free):
        cands = []
        for v in vertices - set(order):
            pairs = [
                tuple(n for n in t if n != v)
                for t in T
                if v in t and set(t) - set(order) == {v}
            ]
            if pairs:
                cands.append((len(pairs), v, pairs))
        if not cands:
            return order, rec
        cands.sort(reverse=True)
        if cands[0][0] > 1:
            _, v, pairs = cands[0]
            return step(order + [v], {**rec, v: pairs}, free)
        if free == 0:
            return order, rec
        out = order, rec
        for _, v, pairs in cands:
            o, r = step(order + [v], {**rec, v: pairs}, free - 1)
            if len(o) > len(out[0]):
                out = o, r
            if len(o) == len(vertices):
                break
        return out

    best = [], {}
    for frame in C(sorted(vertices), 4):
        if any(set(t) <= set(frame) for t in T):
            continue
        u = step(list(frame), {}, 1)
        if len(u[0]) > len(best[0]):
            best = u
        if len(u[0]) == len(vertices):
            break
    return best


# Univariate integer arithmetic. Lists store coefficients in ascending order.
class U:
    def __init__(self, x):
        if isinstance(x, U):
            self.c = x.c
        elif isinstance(x, int):
            self.c = [x]
        else:
            self.c = x
        while len(self.c) > 1 and not self.c[-1]:
            self.c.pop()

    def __add__(self, y):
        a = self.c
        b = U(y).c
        return U(
            [
                (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                for i in range(max(len(a), len(b)))
            ]
        )

    __radd__ = __add__

    def __neg__(self):
        return U([-i for i in self.c])

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return y + (-self)

    def __mul__(self, y):
        a = self.c
        b = U(y).c
        v = [0] * (len(a) + len(b) - 1)
        for i, p in enumerate(a):
            for j, q in enumerate(b):
                v[i + j] += p * q
        return U(v)

    __rmul__ = __mul__

    def __repr__(self):
        return str(self.c)


def cross(a, b):
    return [a[i - 2] * b[i - 1] - b[i - 2] * a[i - 1] for i in range(3)]


def det(a, b, c):
    return sum(x * y for x, y in zip(cross(a, b), c))


def trim(a):
    a = a[:]
    while a and not a[-1]:
        a.pop()
    return a


def primitive(a):
    a = trim(a)
    if not a:
        return a
    n = gcd(*a)
    if a[-1] < 0:
        n = -n
    return [x // n for x in a]


def ndiv(a, b):
    a = trim(a)
    b = trim(b)
    q = [0] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b):
        check(a[-1] % b[-1] == 0, "integer polynomial quotient")
        x = a[-1] // b[-1]
        k = len(a) - len(b)
        q[k] = x
        a = trim([v - x * (b[j - k] if j >= k else 0) for j, v in enumerate(a)])
    check(not a, "integer polynomial remainder")
    return q


def ngcd(a, b):
    a = primitive(a)
    b = primitive(b)
    while b:
        while len(a) >= len(b):
            k = len(a) - len(b)
            a = primitive(
                [
                    v * b[-1] - a[-1] * (b[j - k] if j >= k else 0)
                    for j, v in enumerate(a)
                ]
            )
        a, b = b, a
    return a


def norm(P):
    vals = [U(v).c for v in P]
    d = []
    for a in vals:
        d = ngcd(d, a)
    check(bool(d), "nonzero vector")
    new = [ndiv(v, d) for v in vals]
    coeff = gcd(*sum(new, []))
    return [U([x // coeff for x in row]) for row in new]


def matrix(T):
    order, recipe = growth(T)
    check(
        len(order) == 11 and sum(len(v) == 1 for v in recipe.values()) == 1,
        "one parameter",
    )
    A = {
        i: tuple(U(x) for x in v)
        for i, v in zip(order, [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)])
    }
    for i in order[4:]:
        lines = recipe[i]
        a, b = lines[0]
        if len(lines) == 1:
            P = [x + U([0, 1]) * y for x, y in zip(A[a], A[b])]
        else:
            c, d = lines[1]
            P = cross(cross(A[a], A[b]), cross(A[c], A[d]))
        A[i] = norm(P)
    return A


def polys(T, M):
    zero = []
    nonzero = []
    for tri in C(V, 3):
        p = trim(det(*(M[j] for j in tri)).c)
        if tri in T:
            if p:
                zero.append(p)
        else:
            nonzero.append(p)
    return zero, nonzero


def restrictions(T):
    M = matrix(T)
    z, w = polys(T, M)
    bad = set()

    def prim(a):
        a = trim(a)
        if not a:
            return a
        n = gcd(*a)
        bad.update(factors(n))
        return primitive(a)

    def pg(a, b):
        a = prim(a)
        b = prim(b)
        while b:
            while len(a) >= len(b):
                k = len(a) - len(b)
                a = prim(
                    [
                        v * b[-1] - a[-1] * (b[j - k] if j >= k else 0)
                        for j, v in enumerate(a)
                    ]
                )
            a, b = b, a
        return a

    d = []
    for q in z:
        d = pg(d, q)
    check(bool(d), "nonzero residual")
    for non in w:
        sub = ngcd(d, non)
        while len(sub) > 1:
            d = ndiv(d, sub)
            sub = ngcd(d, non)
    return bad, d


def mgcd(P, Q, p):
    a = trim([x % p for x in P])
    b = trim([x % p for x in Q])
    while b:
        while len(a) >= len(b):
            k = len(a) - len(b)
            a = trim(
                [
                    (x * b[-1] - a[-1] * (b[i - k] if i >= k else 0)) % p
                    for i, x in enumerate(a)
                ]
            )
        a, b = b, a
    return a


def local_check():
    representatives = []
    for E, expected in zip(leaves, [(1680, 7), (1296, 4), (2160, 5), (2160, 2)]):
        rows = list(reps(E))
        check((sum(w for _, w in rows), len(rows)) == expected, ("orbits", E))
        representatives.extend(t for t, w in rows)
    excluded = set()
    for i, t in enumerate(representatives):
        bad, d = restrictions(t)
        excluded.update(bad)
        if 11 in bad:
            zero, _ = polys(t, matrix(t))
            check(len(zero) == 2 and len(mgcd(*zero, 11)) == 1, "char 11")
        if i != 8:
            check(d == [1], ("type", i, d))
            continue
        check(d == [-1, -1, 1] and not bad, "quadratic survivor")
        # Reduce the chart modulo t^2-t-1. Check proportionality of the
        # displayed points. Both sides are nonzero in any faithful realization.
        t0 = U([0, 1])
        coords = {
            0: (1, 0, 0),
            1: (0, 1, 0),
            3: (0, 0, 1),
            5: (1, 0, 1),
            7: (0, 1, 1),
            8: (1, 1, 1),
            10: (t0, t0, 1 + t0),
            9: (1, t0, 1 + t0),
            4: (1, 2, 1 + t0),
        }
        for k, pt in coords.items():
            for h in cross(pt, matrix(t)[k]):
                ndiv(U(h).c, d)
    check(
        excluded == {2, 3, 5, 7, 11, 13, 23}
        and list(cases(excluded)) == [(11, 40, 1330)],
        "pivot exceptions",
    )
    print("Abstract types", len(representatives), "one quadratic survivor", flush=True)


# Integer cyclotomic arithmetic modulo z^16+1 and its quadratic subtowers.
def shift(v, i):
    n = len(v)
    return tuple((-1 if ((k - i) // n) % 2 else 1) * v[(k - i) % n] for k in range(n))


def diffprod(t):
    v = (1,) + (0,) * 15
    for i in t:
        v = tuple(x - y for x, y in zip(v, shift(v, i)))
    return v


def mul(a, b):
    d = len(a)
    r = [0] * (2 * d)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return tuple(r[k] - r[k + d] for k in range(d))


def factors(m):
    f = []
    n = 2
    while n * n <= m:
        if not m % n:
            f.append(n)
            while not m % n:
                m //= n
        n = 3 if n == 2 else n + 2
    if m > 1:
        f.append(m)
    return f


def cases(P):
    for p in sorted(P):
        q = p
        k = 1
        while q < 1413 * (1 << 128):
            if q >= 1128 * (1 << 128) and q % 32 == 1:
                yield p, k, q >> 128
            q *= p
            k += 1


def seed(p, X):
    # images 0=e1, 1=e2, 3=e3, 5=e1+e3, 7=e2+e3, 8=e1+e2+e3.
    lookup = {x: i for i, x in enumerate(X)}
    d = {(a - b) % p: pow(a - b, -1, p) for a, b in P(X, 2)}
    w = {
        (i, j, k): (X[k] - X[j]) * d[(X[i] - X[k]) % p] % p
        for i, j, k in P(range(32), 3)
    }
    a = X[0]
    out = []
    for i, j, k, h in P(range(1, 32), 4):
        ca = w[0, j, k]
        cb = w[i, j, h]
        den = (ca + cb + 1) % p
        if not den:
            continue
        v = lookup.get((ca * a + cb * X[i] + X[j]) * pow(den, -1, p) % p)
        if v is not None and v not in (0, i, j, k, h):
            out.append((0, i, j, k, h, v))
    return out


def desc(v):
    for i in range(4):
        a, b = v[::2], v[1::2]
        v = tuple(x - y for x, y in zip(mul(a, a), shift(mul(b, b), 1)))
    return abs(v[0])


def plus(*args):
    return tuple(map(sum, zip(*args)))


def neg(a):
    return tuple(-x for x in a)


def diff(t):
    v = (1,) + (0,) * 15
    for i, j in t:
        v = plus(shift(v, i), neg(shift(v, j)))
    return v


def golden(t):
    a, b, c, d, e, f, g = t
    R = diff([(a, d), (c, g), (f, e)])
    Q = diff([(d, c), (g, f), (e, a)])
    return plus(mul(R, R), mul(R, Q), neg(mul(Q, Q)))


def pasch_sieve():
    groups = [[] for _ in range(32)]
    products = {}
    for t in cwr(range(1, 32), 3):
        groups[sum(t) % 32].append(t)
        products[t] = diffprod(t)
    seen = set()
    count = 0
    odd = set()
    for group in groups:
        for a, b in cwr(group, 2):
            if (a, b) in seen:
                continue
            count += 1
            for k in range(1, 32, 2):
                seen.add(
                    tuple(sorted(tuple(sorted(k * x % 32 for x in v)) for v in (a, b)))
                )
            u = plus(products[a], neg(products[b]))
            if not any(u):
                continue
            n = desc(u)
            check(n > 0, "nonzero norm")
            while not n % 2:
                n //= 2
            r = isqrt(n)
            check(r * r == n, "odd norm")
            odd.add(r)
    primes = {p for n in odd for p in factors(n)}
    allowed = list(cases(primes))
    check(
        (count, len(seen), len(primes), max(primes)) == (30760, 467856, 138, 665857),
        "involution census",
    )
    check(allowed == [(1601, 13, 1334), (14431, 10, 1151)], "Pasch characteristics")
    print("Pasch exceptions", allowed, flush=True)


def lifted_seed(s):
    a, b, c, d, e, f = s
    return diff([(f, d), (a, c), (e, b)]) == diff([(f, b), (e, c), (a, d)])


def normcases():
    p = 2013265921
    z = 1835875777
    X = [pow(z, i, p) for i in range(32)]
    check(
        pow(z, 16, p) == p - 1 and all(p % r for r in range(2, isqrt(p) + 1)),
        "auxiliary field",
    )
    seeds = seed(p, X)
    check(len(seeds) == 35280, "Pasch seeds")
    print("seeds", len(seeds))
    reps = [
        s
        for s in seeds
        if all(s <= tuple(i * k % 32 for i in s) for k in range(1, 32, 2))
    ]
    check(len(reps) == 2484 and all(lifted_seed(r) for r in reps), "lifted seeds")
    check(
        {tuple(i * k % 32 for i in r) for r in reps for k in range(1, 32, 2)}
        == set(seeds),
        "seed orbit coverage",
    )
    out = Counter()
    records = []
    for r in reps:
        for g in set(range(32)) - set(r):
            G = golden((*r, g))
            m = desc(G)
            n = isqrt(m)
            check(n > 0 and n * n == m, "square norm")
            out[n] += 1
            records.append(((*r, g), n))
    print("norms", len(out), max(out), out[0])
    relevant = sorted(set(cases({p for n in out for p in factors(n)})))
    print("relevant", len(relevant), [p for p, *_ in relevant])
    pairs = [(rec, p) for rec, n in records for p, *_ in relevant if not n % p]
    check(
        (len(out), max(out), len(pairs)) == (2714, 4151944167424, 856), "golden sieve"
    )
    check(
        [p for p, _, _ in relevant]
        == [401, 1601, 14431, 14561, 14591, 160319, 161569, 161921, 896449],
        "golden primes",
    )
    return pairs


def extension_filter(s, p):
    a, b, c, d, e, f, g = s
    numerator = neg(diff([(a, d), (c, g), (f, e)]))
    denominator = diff([(d, c), (g, f), (e, a)])
    W = [diff([(c, d), (e, b)]), diff([(c, e), (d, a)]), diff([(d, a), (e, b)])]
    v = [mul(w, denominator) for w in W]
    t = [mul(w, numerator) for w in W]
    M = mgcd((1,) + (0,) * 15 + (1,), golden(s), p)
    check(len(M) >= 2, "primitive root for the norm divisor")
    # Independent choices of a primitive root for each target are allowed.
    # This is a relaxation of a genuine simultaneous projection.
    for j, values in enumerate(
        (
            (t[0], t[1], plus(t[2], v[2])),
            (v[0], t[1], plus(t[2], v[2])),
            (v[0], plus(v[1], v[1]), plus(t[2], v[2])),
        )
    ):
        N = plus(*(shift(x, k) for x, k in zip(values, (a, b, c))))
        D = plus(*values)
        possible = [g] if j == 0 else set(range(32)) - set(s)
        if not any(len(mgcd(M, plus(N, neg(shift(D, x))), p)) > 1 for x in possible):
            return j
    return 3


def special_grid(p):
    if p == 1601:
        check(pow(356, 16, p) == p - 1, "split primitive element")
        return [pow(356, i, p) for i in range(32)]
    check(p == 14431 and p % 4 == 3, "quadratic field")

    # Cayley parameters of a norm-one coset. Step by tan(theta/2)=408
    # and translate by tan(phi/2)=2. Multiplication is addition of angles.
    def step(v):
        return (v + 408) * pow(1 - 408 * v, -1, p) % p

    X = [2]
    for _ in range(31):
        X.append(step(X[-1]))
    check(len(set(X)) == 32 and step(X[-1]) == X[0], "Cayley orbit")
    return X


def exceptional(p):
    X = special_grid(p)
    lookup = {x: i for i, x in enumerate(X)}
    seeds = seed(p, X)
    out = Counter()
    roots = [t for t in range(p) if (t * t - t - 1) % p == 0]
    check(len(roots) == 2, "split golden parameter")
    for s in seeds:
        a, b, c, d, e, f = [X[i] for i in s]
        W = [(c - d) * (e - b), (c - e) * (d - a), (d - a) * (e - b)]
        for t in roots:
            used = set(s)
            for j, H in enumerate(((t, t, t + 1), (1, t, t + 1), (1, 2, t + 1))):
                den = sum(u * v for u, v in zip(H, W)) % p
                num = sum(u * v * x for u, v, x in zip(H, W, (a, b, c))) % p
                if (
                    not den
                    or (x := lookup.get(num * pow(den, -1, p) % p)) is None
                    or x in used
                ):
                    break
                used.add(x)
            else:
                j = 3
            out[j] += 1
    expected = {
        1601: (38448, {0: 75768, 1: 1088, 2: 40}),
        14431: (35376, {0: 70744, 1: 8}),
    }
    check((len(seeds), out) == expected[p], ("exceptional", p, out))
    print("Exceptional projection census", p, len(seeds), out, flush=True)


if __name__ == "__main__":
    local_check()
    pasch_sieve()
    pairs = normcases()
    failures = Counter(extension_filter(s, p) for s, p in pairs)
    check(failures == {1: 830, 2: 26}, ("golden branches", failures))
    print("First failed projection test", failures, flush=True)
    for p in (1601, 14431):
        exceptional(p)
