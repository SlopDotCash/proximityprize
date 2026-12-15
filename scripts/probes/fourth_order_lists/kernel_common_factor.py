"""Counterexample to the gcd inference for a full order-one interpolation kernel.

Run python3 scripts/probes/fourth_order_lists/kernel_common_factor.py.
No finite-field library is needed. The first test uses integer minors.
The second uses exact modular elimination at two primes.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from collections import defaultdict
from math import comb, gcd

# The exponent order is X, Y_0, Y_1.
G = {
    (34, 0, 1): 3, (33, 1, 0): -17, (28, 0, 0): 32, (23, 1, 1): -8,
    (22, 2, 0): 24, (18, 0, 1): -1, (17, 1, 0): -85, (12, 2, 1): 6,
    (12, 0, 0): 16, (11, 3, 0): 30, (7, 1, 1): 4, (6, 4, 1): 1,
    (6, 2, 0): 20, (5, 5, 0): -11, (2, 0, 1): -1, (1, 3, 1): -4,
    (1, 1, 0): -5, (0, 4, 0): -4,
}
U = {
    (28, 0, 0): -1, (17, 1, 0): 4, (12, 0, 0): -1, (11, 3, 0): -1,
    (6, 2, 0): -3, (1, 1, 0): 1, (0, 4, 0): 1,
}
V = {
    (32, 0, 0): -1, (21, 1, 0): 4, (16, 0, 0): -1, (10, 2, 0): -6,
    (5, 1, 0): 4, (4, 4, 0): 1, (0, 0, 0): -1,
}


def multiply(P, Q):
    out = defaultdict(int)
    for (x, a, b), c in P.items():
        for (y, t, u), v in Q.items():
            out[x+y, a+t, b+u] += c*v
    return {e: c for e, c in out.items() if c}


def character(col):
    x, a, b = col
    return (x + 11*a + 10*b) % 16


def expansion(col, m):
    """Coefficients of (1+T)^x (1+TZ+T^2 E)^a Z^b modulo T^m."""
    x, a, b = col
    for i in range(min(m, a+1)):
        for j in range(min((m-1-i)//2, a-i)+1):
            c = comb(a, i) * comb(a-i, j)
            for z in range(min(x+1, m-i-2*j)):
                yield (z+i+2*j, i+b, j), c*comb(x, z)


def check_contact(P, m):
    rows = defaultdict(int)
    for col, c in P.items():
        for key, v in expansion(col, m):
            rows[character(col), key] += c*v
    assert all(v == 0 for v in rows.values())


def blocks():
    """All columns of the support, including the jet-free terms."""
    columns = defaultdict(list)
    for b in range(2):
        for a in range(11-b):
            for x in range(74 - 7*(a+b)):
                col = (x, a, b)
                columns[character(col)].append(col)
    for t in range(16):
        cols = columns[t]
        rows = defaultdict(lambda: [0]*len(cols))
        for i, col in enumerate(cols):
            for key, v in expansion(col, 7):
                rows[key][i] += v
        yield t, cols, list(rows.values())


def bareiss_minor(matrix):
    """Fraction-free elimination. Return order and absolute determinant of a minor."""
    rank = 0
    det = 1
    rows, cols = len(matrix), len(matrix[0])
    for j in range(cols):
        pivot = next((i for i in range(rank, rows) if matrix[i][j]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        p = matrix[rank][j]
        for i in range(rank+1, rows):
            row = matrix[i]
            for k in range(j+1, cols):
                row[k], rem = divmod(row[k]*p - row[j]*matrix[rank][k], det)
                assert rem == 0
            row[j] = 0
        det = p
        rank += 1
    return rank, abs(det)


def verify():
    check_contact(G, 4)
    check_contact(U, 3)
    check_contact(V, 3)
    # Independence over F(X) from the cubic and quartic coefficients in Y_0.
    assert G[6, 4, 1] == 1 and U[11, 3, 0] == -1 and V[4, 4, 0] == 1
    assert all(a != 3 for x, a, b in V)
    assert all(b == 0 for _, _, b in U.keys() | V.keys())
    products = {8: multiply(G, U), 12: multiply(G, V)}
    for t, Q in products.items():
        check_contact(Q, 7)
        assert set(map(character, Q)) == {t}

    total = rank = 0
    for t, cols, rows in blocks():
        if t in products:
            assert set(products[t]) <= set(cols)
        r, first = bareiss_minor([row[:] for row in rows])
        rr, second = bareiss_minor(rows[::-1])
        assert r == rr == len(cols) - int(t in products)
        g = gcd(first, second)
        assert g > 0
        primes = []
        for q in (2, 3, 5, 7, 11, 13):
            if g % q == 0:
                primes.append(q)
                while g % q == 0:
                    g //= q
        assert g == 1
        total += len(cols)
        rank += r
        print(t, "columns", len(cols), "rank", r, "common prime divisors", primes)
    assert (total, rank) == (784, 782)
    print("columns", total, "rank", rank, "nullity", total-rank)


# Prime, primitive 32nd root, and c satisfying 2 c^8 = 1 + omega^8.
# The second prime is the BLS12-381 scalar prime.
PARAMS = [
    (65537, 65529, 28354),
    (52435875175126190479447740508185965837690552500527637822603658699938581184513,
     32311457133713125762627935188100354218453688428796477340173861531654182464166,
     47814505808039220805335848926353973329933537529100936467115584926949645382335),
]


def shifted_basis(c, p):
    """Seven explicit products in the original coordinates X,Y_0,Y_1."""
    # G0 is written in X,Z,H with Z=(X-c)Y_0, H=(X-c)Y_1+Y_0.
    G0 = {
        (33, 0, 1): 4, (17, 1, 1): -8, (16, 2, 0): -32, (16, 0, 0): 32,
        (1, 4, 1): -1, (1, 2, 1): 6, (1, 0, 1): -1,
        (0, 5, 0): 16, (0, 1, 0): -16,
    }
    Z = {(1, 1, 0): 1, (0, 1, 0): -c}
    H = {(1, 0, 1): 1, (0, 0, 1): -c, (0, 1, 0): 1}
    common = defaultdict(int)
    for (x, a, b), v in G0.items():
        term = {(x, 0, 0): v}
        for _ in range(a):
            term = multiply(term, Z)
        if b:
            term = multiply(term, H)
        for e, z in term.items():
            common[e] += z
    assert common[34, 0, 1] == 4
    common = {e: z % p for e, z in common.items() if z % p}

    u = {(16, 0, 0): 1, (1, 1, 0): -1, (0, 1, 0): c}
    r = pow(c, -16, p)
    w = {(15-j, 0, 0): -r*pow(c, j, p) for j in range(16)}
    w.update({(1, 2, 0): -1, (0, 2, 0): c, (0, 1, 0): r})
    assert all(a <= 1 for _, a, _ in u) and w[1, 2, 0] == -1
    for f, count in [(u, 3), (w, 4)]:
        product = multiply(common, f)
        for j in range(count):
            yield {(x+j, a, b): v % p for (x, a, b), v in product.items() if v % p}


def transformed(col, c, p):
    """Clear (X-c)^9 after Y_0=Z/(X-c), Y_1=H/(X-c)-Z/(X-c)^2."""
    x, a, b = col
    degree = 9-a-b
    for j in range(degree+1):
        yield (x+j, a, b), comb(degree, j)*pow(-c, degree-j, p)
    if b:
        for j in range(degree):
            yield (x+j, a+1, 0), -comb(degree-1, j)*pow(-c, degree-1-j, p)


def shifted_matrix(c, p):
    cols = [(x, a, b) for b in (0, 1) for a in range(9-b)
            for x in range(60 - 7*(a+b))]
    cols.sort(key=lambda col: (col[1]+col[2], col[2], col[0]))
    rows = defaultdict(lambda: [0]*len(cols))
    for j, col in enumerate(cols):
        for (x, a, b), k in transformed(col, c, p):
            t = (x + 16*a + 15*b) % 32
            for key, v in expansion((x, a, b), 4):
                rows[t, key][j] += k*v
    return cols, [[v % p for v in row] for row in rows.values()]


def rank_mod(matrix, p):
    pivots = {}
    for row in sorted(matrix, key=lambda r: sum(v != 0 for v in r)):
        entries = {j: a for j, a in enumerate(row) if a}
        while entries:
            j = min(entries)
            if j not in pivots:
                inv = pow(entries[j], -1, p)
                pivots[j] = {k: v*inv % p for k, v in entries.items()}
                break
            a = entries[j]
            for k, v in pivots[j].items():
                q = (entries.get(k, 0) - a*v) % p
                if q:
                    entries[k] = q
                else:
                    entries.pop(k, None)
    return len(pivots)


def verify_nonempty(p, omega, c):
    assert pow(omega, 16, p) == p-1
    i = pow(omega, 8, p)
    assert 2*pow(c, 8, p) % p == (1+i) % p
    sites = [pow(omega, j, p) for j in range(32)]
    assert len(set(sites)) == 32 and c not in sites
    # f=(1+i)(X^8-c^8)/(X-c), written as an explicit polynomial.
    def f(x):
        return (1+i)*sum(pow(x, 7-j, p)*pow(c, j, p) for j in range(8)) % p

    hits = [x for x in sites if f(x)*(x-c) % p == pow(x, 16, p)]
    assert len(hits) == 16
    cols, matrix = shifted_matrix(c, p)
    assert len(cols) == 516 and len(matrix) == 608
    polys = list(shifted_basis(c, p))
    assert len(polys) == 7
    for q in polys:
        assert set(q) <= set(cols)
        vector = [q.get(col, 0) for col in cols]
        assert all(sum(a*b for a, b in zip(row, vector)) % p == 0 for row in matrix)
    rank = rank_mod(matrix, p)
    assert rank == 509
    print("prime", p, "hits", len(hits), "rank", rank, "nullity", len(cols)-rank)


def verify_symbolic_contact():
    """Integer polynomial identity in t,T,J,K, truncated modulo T^3."""
    # Encode monomials in independent base-16 digits. In these products no
    # exponent reaches 16, so the encoding is injective and carries never occur.
    t, T, J, K = 1, 16, 16**2, 16**3

    def add(*terms):
        out = defaultdict(int)
        for c, f in terms:
            for e, v in f.items():
                out[e] += c*v
        return {e: v for e, v in out.items() if v}

    def mul(*factors):
        out = {0: 1}
        for f in factors:
            nxt = defaultdict(int)
            for i, a in out.items():
                for j, b in f.items():
                    if ((i+j)//T) % 16 < 3:
                        nxt[i+j] += a*b
            out = dict(nxt)
        return out

    one = {0: 1}
    x = {0: 1, T: 1}
    a = {0: 1, t+T: 2, 2*t+2*T: 2, t+2*T: -1}  # (1+T)^(2t)
    z = {0: 1, T+J: 1, 2*T+K: 1}
    b = add((4, mul(a, a)), (-8, mul(a, z)), (-1, mul(z, z, z, z)),
            (6, mul(z, z)), (-1, one))
    assert b == {2*t+2*T: 16, t+2*T+J: -16}
    g = add((1, mul(x, {J: 1}, b)),
            (4, mul({t: 1}, a, add((1, one), (-1, mul(z, z))))),
            (2, mul({t: 1}, add((1, mul(z, z, z, z, z)), (-1, z)))))
    assert not g


def verify_powers():
    """The order-one restriction at the rate-1/4 BLS support parameters."""
    n = 2**30
    t = n//4
    p = PARAMS[1][0]
    m, W, v, h = 78940, 64391, 140584, 185
    hits, cutoff = 479063278, 37778288956918
    r = m//4
    assert p % n == 1 and m == 4*r and 7*r <= v and r <= W and 2*W <= 155826
    assert hits <= 2*t and 7*t*r < cutoff <= m*hits - h*(hits-t+1)
    dimension = (r+1)*(cutoff - 7*t*r)
    assert dimension == 13721905713581328 > m*hits == 37817255165320
    margin = m*(2*t-2) - cutoff - 5*W
    assert margin == 4602300356527
    s = min(W, m//3, 1+margin//(t-11))
    assert (s-1)*(t-11) <= margin < s*(t-11)
    assert s == 17145 and s-h == 16960
    a = (2*(p-1)+1+h)//(h+1)
    assert (a-1)*(h+1) <= 2*(p-1) < a*(h+1)
    assert a*s//p == 184
    print("order one", "dimension at least", dimension, "power", s, "after compression", a*s//p)

    # The full order-three support and its Frobenius pieces.
    margin_curve = m*(2*t-2) - cutoff - 10*W
    mu = 1 + margin_curve//(t-1)
    assert (mu-1)*(t-1) <= margin_curve < mu*(t-1)
    cap = 16652
    assert mu == 17145 < m and mu-cap == 493
    a3 = (4*(p-1)+1+h)//(h+1)
    assert (a3-1)*(h+1) <= 4*(p-1) < a3*(h+1)
    curve = (a3*mu - 3*(p-1) + p-1)//p
    surface = (a3*(mu-cap) - 2*(p-1) + p-1)//p
    assert curve == 366 and surface == 9
    # Two constants agree, and G excludes all nonconstant candidates.
    assert p > t and 3*hits > 5*t and hits <= 2*t
    print("order three", "curve", mu, "surface", mu-cap, "after compression", curve, surface)

    # All orders through four, with W=4, m=16 and L=16A.
    margin_small = 16*(2*t-2) - 16*hits - 10*4
    assert 1 + margin_small//(t-1) == 4 and 16*hits > 7*t*4
    assert 4 - 4//2 == 2
    assert 2*(4*(2*t-2-hits) - 10) > t-1


if __name__ == "__main__":
    verify_symbolic_contact()
    verify_powers()
    verify()
    for params in PARAMS:
        verify_nonempty(*params)
