"""Direct forward Taylor matrices for the multiaffine GRAND obstruction.
See docs/research/proximity-gap/multiaffine-contact.md.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: multiaffine_contact.py")


from itertools import product
from math import comb

P1 = 365375409332725729550921208179070755120141565953
P2 = 730750818665451459101842416358141509841924915201
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def grid(n, p):
    assert (p - 1) % n == 0 and n & (n - 1) == 0
    for b in range(2, p):
        w = pow(b, (p - 1) // n, p)
        if pow(w, n // 2, p) != 1:
            return [pow(w, j, p) for j in range(n)]


def eval_poly(c, a, p):
    v = 0
    for x in reversed(c):
        v = (x + a * v) % p
    return v


def matrix_rank(p, points, y, D, r, m, L, b=1):
    # Each column is X^q times Y0^u (0<=u<=b) times a subset of Y1,...,Yr.
    # Apply the forward chart, keeping all T^h U^alpha with h < m[a].
    pivots = {}
    count = 0
    for bits in product(range(2), repeat=r):
        for u in range(b + 1):
            indices = [0] * u + [i for i, z in enumerate(bits, 1) if z]
            wt = sum(D - j for j in indices)
            if wt >= L:
                continue
            base = {}
            for a, value, mu in zip(points, y, m, strict=True):
                if mu == 0:
                    continue
                terms = {(0, ()): 1}
                for j in indices:
                    nxt = {}
                    for (t, I), coeff in terms.items():
                        key = t, I + (j - 1,) if j else I
                        nxt[key] = nxt.get(key, 0) + coeff * (1 if j else value)
                        if t + 1 < mu:
                            key = t + 1, I + (j,)
                            nxt[key] = nxt.get(key, 0) + coeff
                    terms = nxt
                for (t, I), v in terms.items():
                    if v % p:
                        base[a, t, I, mu] = v % p
            for q in range(L - wt):
                v = {}
                count += 1
                for (a, t, I, mu), c in base.items():
                    for z in range(min(q + 1, mu - t)):
                        key = a, t + z, I
                        v[key] = (v.get(key, 0) + c * comb(q, z) * pow(a, q - z, p)) % p
                v = {k: c for k, c in v.items() if c}
                while v:
                    pivot = min(v)
                    c = v[pivot]
                    if pivot not in pivots:
                        inv = pow(c, -1, p)
                        pivots[pivot] = {k: (inv * z) % p for k, z in v.items()}
                        break
                    for k, z in pivots[pivot].items():
                        w = (v.get(k, 0) - c * z) % p
                        if w:
                            v[k] = w
                        else:
                            v.pop(k, None)
    return len(pivots), count


def pair(p, points, D, e, offset=(3, 5, 7)):
    # Two messages differing on exactly n-D sites. Use the second on e of these.
    f = [eval_poly(offset[: D + 1], a, p) for a in points]
    g = []
    for a, v in zip(points, f, strict=True):
        h = 1
        for t in points[:D]:
            h = h * (a - t) % p
        g.append((h + v) % p)
    y = [g[i] if D <= i < D + e else f[i] for i in range(len(f))]
    assert (
        f != g
        and max(sum(a != b for a, b in zip(y, v, strict=True)) for v in (f, g)) <= e
    )
    return y


def check(p, x, y, D, r, e, m):
    L = sum(sorted(m)[: len(x) - e])
    R, N = matrix_rank(p, x, y, D, r, m, L)
    assert R == N, (p, x, y, D, r, e, m, R, N)
    return R


def cutoff(m, D, r):
    return min(
        [sum(m)] + [sum(m) - sum(z >= j + 1 for z in m) + D - j for j in range(r + 1)]
    )


def sharp(p, x, D, r, m):
    L = cutoff(m, D, r)
    R, N = matrix_rank(p, x, [0] * len(x), D, r, m, L)
    assert R == N
    R1, N1 = matrix_rank(p, x, [0] * len(x), D, r, m, L + 1)
    assert N1 > R1
    return (L, N, N1 - R1)


def main():
    assert __debug__
    x = [0, 1, 3, 7, 12, 34]
    # Exhaust ALL labelled multiplicity profiles, incl. zero multiplicities.
    p = 97
    D = r = 2
    e = 2
    y = pair(p, x, D, e)
    profiles = cols = 0
    for m in product(range(3), repeat=len(x)):
        cols += check(p, x, y, D, r, e, m)
        profiles += 1
    print("exhaustive irregular grid:", profiles, "profiles,", cols, "columns")
    # Every center, even when not a codeword, for the stronger homogeneous floor.
    p = 5
    x = list(range(4))
    D = r = 2
    m = [2] * 4
    L = cutoff(m, D, r)
    for y in product(range(p), repeat=4):
        R, N = matrix_rank(p, x, y, D, r, m, L)
        assert R == N
    print("all", p**4, "centers over F5, rank =", N, "at strict cutoff", L)
    for p in [17, 97, 65537, P1, P2, BLS]:
        x = grid(8, p)
        D = r = 3
        e = 3
        y = pair(p, x, D, e)
        profile_list = [
            [1] * 8,
            [2] * 8,
            [3] * 8,
            [1, 1, 1, 0, 1, 3, 1, 1],
            [1, 2, 1, 3, 2, 1, 3, 2],
            [2, 2, 2, 1, 2, 1, 1, 1],
        ]
        ranks = [check(p, x, y, D, r, e, m) for m in profile_list]
        sharp_results = [sharp(p, x, D, r, m) for m in profile_list[:3]]
        print(
            "p", p, "pair ranks", ranks, "sharp (L,rank,nullity at L+1)", sharp_results
        )
    for m in [
        [0, 1, 1, 1, 2, 2],
        [1, 2, 4, 2, 2, 2],
        [2, 3, 3, 3, 3, 3],
        [0, 0, 0, 1, 3, 2],
    ]:
        print("irregular", m, sharp(97, [0, 1, 3, 7, 12, 34], 2, 2, m))
    # Breaking the obstruction at the first relaxation: Y0^2.
    p = BLS
    x = grid(8, p)
    D = r = 2
    e = 3
    y = pair(p, x, D, e)
    out = [matrix_rank(p, x, y, D, r, [1] * 8, 5, b) for b in (1, 2)]
    assert out[0][0] == out[0][1] and out[1][0] < out[1][1]
    print("relaxing Y0, (rank,columns)", out)
    # Exceptional equality n-D=2 and all affordable uniform orders.
    for p, n in [(5, 4), (7, 5), (7, 6), (11, 6)]:
        x = list(range(n))
        D = n - 2
        e = 1
        y = pair(p, x, D, e)
        for mu in range(2, D + 2):
            check(p, x, y, D, D, e, [mu] * n)
        print("distance two", p, n, D, "orders checked", D)
    if profiles != 729:
        raise AssertionError("incomplete mask run")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
