"""Exact local Taylor ranks at arbitrary order. See all-order-taylor.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: all_order_rank.py")


from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from math import comb, prod


def wt(e):
    return sum(j * x for j, x in enumerate(e, 1))


def key(e):
    return wt(e), e[::-1]


def ceildiv(a, b):
    return -((-a) // b)


def costs(e, W, M, c):
    """Return t_min and factor construction data. None means infeasible for every t."""
    s = len(e)
    C = c - e[-1]
    width = W - M
    if C < 0 or width < e[-1]:
        return

    # min v>=0 with (length-1)*v+min(v,C)>=q
    def inv(length, q):
        if length == 1:
            return max(0, q) if q <= C else W + 1
        return max(0, ceildiv(q, length), ceildiv(q - C, length - 1))

    d = e[-1]
    a = [0] * s
    total = 0
    for i in range(s - 2, -1, -1):
        d += e[i]
        a[i] = max(a[i + 1], inv(s - 1 - i, d + total - width))
        if i == 0:
            a[i] = max(a[i], inv(s, M - wt(e) + d))
        total += a[i]
    if s == 1:
        if M > C:
            return
        a[0] = M  # slot convention only for constructing products at s>=2
        total = M
    if wt(e) + total > W:
        return
    return d + a[0], a


def factors(e, t, W, M, c):
    t0, a = costs(e, W, M, c)
    assert t >= t0
    s = len(e)
    C = c - e[-1]
    slots = [[sum(i >= q for i in a), s - int(q > C), []] for q in range(1, a[0] + 1)]
    free = []
    for i in range(s, 0, -1):
        for _ in range(e[i - 1]):
            for h, r, I in slots:
                if h >= i and len(I) < r - h:
                    I.append(i)
                    break
            else:
                free.append(i)
    assert len(free) <= W - M
    gap = max(0, M - wt(e) - sum(a) + len(free))
    initial_gap = gap
    for z in slots:
        step = min(gap, z[1] - z[0] - len(z[2]))
        z[0] += step
        gap -= step
    assert gap == 0
    shapes = [(h, *I) for h, r, I in slots]
    assert all(L[0] + len(L) - 1 <= s for L in shapes)
    assert sum(map(len, shapes)) + len(free) <= t
    assert sum(L[0] + len(L) - 1 == s for L in shapes) + free.count(s) <= c
    wh = sum(map(sum, shapes)) + sum(free)
    assert wh - len(free) >= M and wh <= W
    assert wh == wt(e) + sum(a) + initial_gap
    assert sorted(free + [i for L in shapes for i in L[1:]]) == [
        i for i, q in enumerate(e, 1) for _ in range(q)
    ]
    return shapes, free


def partitions(W, t, s):
    if s == 0:
        if W == 0:
            yield ()
        return
    for x in range(ceildiv(W, s), min(t, W) + 1):
        for z in partitions(W - x, x, s - 1):
            yield (x,) + z


def compress(pts, s):
    for k in reversed(range(s)):
        counts = Counter(p[:k] + p[k + 1 :] for p in pts)
        pts = {p[:k] + (a,) + p[k:] for p, n in counts.items() for a in range(n)}
    return pts


def exps(W, s):
    if s == 0:
        yield ()
        return
    for r in range(W // s + 1):
        for u in exps(W - r * s, s - 1):
            yield u + (r,)


def rankmod(P, s, p):
    # Independent finite-field elimination of all binomial rows. Earlier columns first.
    rows = {}
    for x in P:
        row = {
            z: prod(comb(i, j) for i, j in zip(x, z)) % p
            for z in product(*(range(i + 1) for i in x))
        }
        row = {z: v for z, v in row.items() if v}
        while row:
            e = min(row, key=key)
            v = row[e]
            if e not in rows:
                f = pow(v, -1, p)
                rows[e] = {z: i * f % p for z, i in row.items()}
                break
            for z, b in rows[e].items():
                row[z] = (row.get(z, 0) - v * b) % p
                if not row[z]:
                    del row[z]
    return set(rows)


def jt(L, s):
    """Jacobi-Trudi determinant, z_j = X_1 ... X_j, z_0=1, z_negative=0."""
    m = len(L)
    F = Counter()
    for perm in permutations(range(m)):
        J = [i - a + b for a, (i, b) in enumerate(zip(L, perm))]
        if min(J) < 0:
            continue
        sign = (-1) ** sum(x > y for a, x in enumerate(perm) for y in perm[a + 1 :])
        x = tuple(sum(z >= j for z in J) for j in range(1, s + 1))
        assert sum(x) == sum(L) and x[0] <= m and x[-1] <= int(L[0] + m - 1 == s)
        F[x] += sign
    # Check leading coefficient by integer binomial expansion.
    E = Counter()
    for x, v in F.items():
        if v:
            for z in product(*(range(i + 1) for i in x)):
                E[z] += v * prod(comb(i, j) for i, j in zip(x, z))
    e = tuple(L[1:].count(i) for i in range(1, s + 1))
    assert min((z for z, v in E.items() if v), key=key) == e and E[e] == 1, (L, s)


def local_rank(s, m, v, W, c):
    """Enlarged local rank by summing compressed pivots across all blocks."""
    assert s >= 1 and min(m, v, W, c) >= 0
    total = 0
    for e in exps(W, s):
        d, u = sum(e), wt(e)
        if e[-1] > c or d > v:
            continue
        # Signed projection differences, summed for d <= t <= v.
        total += (v + 1 - d) * m - (v + d) * (v + 1 - d) // 2
        # M <= 0, where the lower bound on the partition sum is vacuous.
        n = max(0, v - m - u)
        total += n * (n + 1) // 2
        for M in range(1, W + 1):
            data = costs(e, W, M, c)
            if data is not None:
                total += max(0, v + 1 - max(data[0], m + u + 1 - M))
    return total


def direct_rank(s, m, v, W, c, p):
    """Eliminate the actual substituted source modulo T^m over F_p."""
    pivots = {}
    for alpha in product(range(v + 1), repeat=s + 1):
        if sum(alpha) > v or wt(alpha[1:]) > W or alpha[-1] > c:
            continue
        for k in range(m - alpha[0]):
            row = {}
            # beta[j-1] factors choose T U_j from (U_{j-1}+T U_j).
            for beta in product(*(range(a + 1) for a in alpha[1:])):
                order = k + alpha[0] + sum(beta)
                if order >= m:
                    continue
                coeff = prod(comb(a, b) for a, b in zip(alpha[1:], beta)) % p
                powers = [alpha[0], *beta]
                for j, b in enumerate(beta):
                    powers[j] += alpha[j + 1] - b
                if coeff:
                    row[(order, *powers)] = coeff
            while row:
                lead = min(row)
                a = row[lead]
                if lead not in pivots:
                    inv = pow(a, -1, p)
                    pivots[lead] = {z: b * inv % p for z, b in row.items()}
                    break
                for z, b in pivots[lead].items():
                    row[z] = (row.get(z, 0) - a * b) % p
                    if not row[z]:
                        del row[z]
    return len(pivots)


def checks():
    if not __debug__:
        raise RuntimeError("Run the checks with Python assertions enabled")

    for s in range(1, 8):
        count = points = slots = 0
        for h in range(1, s + 1):
            for N in range(s - h + 1):
                for I in combinations_with_replacement(range(1, h + 1), N):
                    jt((h, *I[::-1]), s)
                    slots += 1
        for W in range(13):
            E = list(exps(W, s))
            pts = [x for u in range(W + 1) for x in partitions(u, W, s)]
            for c in range(W // s + 1):
                for M in range(W + 1):
                    by_e = {e: costs(e, W, M, c) for e in E}
                    for t in range(W + 1):
                        P = {x for x in pts if x[0] <= t and x[-1] <= c and sum(x) >= M}
                        C = compress(P, s)
                        D = {e for e, v in by_e.items() if v and v[0] <= t}
                        assert C == D, (s, t, W, M, c, C - D, D - C)
                        if s >= 2:
                            for e in C:
                                factors(e, t, W, M, c)
                        points += len(D)
                        count += 1
        print("s", s, "JT", slots, "bands", count, "points", points)
    for s, t, W, M, c in [
        (5, 4, 8, 6, 2),
        (5, 5, 12, 9, 2),
        (5, 6, 15, 11, 2),
        (5, 6, 16, 14, 3),
        (6, 5, 12, 8, 2),
    ]:
        P = {x for u in range(M, W + 1) for x in partitions(u, t, s) if x[-1] <= c}
        C = compress(P, s)
        for p in (2, 3, 65537):
            assert rankmod(P, s, p) == C
        print(
            (s, t, W, M, c),
            len(C),
            "rank prefix <=W-1",
            sum(wt(e) < W for e in C),
            "prefix <8",
            sum(wt(e) < 8 for e in C),
        )
    controls = 0
    for s in range(1, 7):
        for m, v, W, c in [
            (0, 2, 3, 2),
            (1, 3, 4, 1),
            (2, 3, 0, 0),
            (2, 3, 5, 0),
            (3, 3, 6, 1),
            (5, 2, 8, 2),
        ]:
            value = local_rank(s, m, v, W, c)
            for p in (2, 3, 65537):
                direct = direct_rank(s, m, v, W, c, p)
                assert value == direct, (s, m, v, W, c, p, value, direct)
                controls += 1
    print("direct local rank checks", controls)


if __name__ == "__main__":
    checks()
