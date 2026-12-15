#!/usr/bin/env python3
"""Check the cyclic-cut proof for skew Paley matrices and its row-budget obstruction."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, isqrt, prod

from probe_paley_shift_multiplicities import evaluate, require


def widths(n, d):
    for a in range(2, min(n, d + 1) + 1):
        for x in range(1, a // 2 + 1):
            yield a, x


def row_cost(value, size, x):
    excess = max(0, value**2 - (size - 2*x)**2)
    require(excess % 4 == 0, "row parity")
    return excess // 4


def ideal_cost(n, a, x):
    inside = x*(x + 1)*a - x*(x + 1)*(4*x + 2)//3
    return (n - a)*x*(a - x) + inside


def pivot_bound(n, d, a, x):
    excess = ideal_cost(n, a, x) - x*(d + a - 2*x)
    closed = x*(n*n - 4*d - (2*a - n - 2*x)**2)*3 - 4*x*(x*x + 2)
    require(closed == 12*excess, "completed square")
    return (n*max(0, excess) + 8*a - 5) // (8*a - 4)


def check_signed_sources(n):
    """Every abstract signed source is dominated by a forward prefix."""
    checked = 0
    for signs in product((-1, 0, 1), repeat=n):
        a = sum(map(abs, signs))
        if a < 2:
            continue
        partial = -sum(signs)
        values = []
        for sign in signs:
            values.append(partial + sign)
            partial += 2*sign
        internal = sorted(abs(v) for v, s in zip(values, signs) if s)
        ideal = sorted(abs(2*r + 1 - a) for r in range(a))
        require(all(u <= v for u, v in zip(internal, ideal)), "midpoint order")
        for x in range(1, a // 2 + 1):
            cost = sum(row_cost(v, a - abs(s), x) for v, s in zip(values, signs))
            require(cost <= ideal_cost(n, a, x), "prefix dominance")
            checked += 1
    return checked


def check_rotations(n, backward, lengths):
    for a, x in widths(n, n):
        ideal = [2*r + 1 - a if r < a else a for r in range(n)]
        sizes = [a - int(r < a) for r in range(n)]
        h = [v if row_cost(v, size, x) else 0 for v, size in zip(ideal, sizes)]
        expected = ideal_cost(n, a, x)
        require(sum(row_cost(v, size, x) for v, size in zip(ideal, sizes)) == expected,
                "forward row cost")
        loss = 0
        for start in range(n):
            actual = ideal.copy()
            tangent = 0
            for i, j in backward:
                r, s = sorted(((i - start) % n, (j - start) % n))
                if r < a:
                    actual[s] -= 2
                    tangent += h[s]
                if s < a:
                    actual[r] += 2
                    tangent -= h[r]
            cost = sum(row_cost(v, size, x) for v, size in zip(actual, sizes))
            require(expected - cost <= tangent, "tangent inequality")
            loss += tangent
        require(loss <= (4*a - 2)*lengths, "cyclic loss bound")


def check_tournaments(m):
    """Arbitrary labeled m-vertex tournaments plus a winning pivot."""
    edges = list(combinations(range(m), 2))
    for flips in product((-1, 1), repeat=len(edges)):
        matrix = [[0]*m for _ in range(m)]
        for (i, j), sign in zip(edges, flips):
            matrix[i][j] = sign
            matrix[j][i] = -sign
        triangles = sum(matrix[i][j] == matrix[j][k] == matrix[k][i]
                        for i, j, k in combinations(range(m), 3))
        order = sorted(range(m), key=lambda i: -matrix[i].count(1))
        degrees = [matrix[i].count(1) for i in order]
        backward = [(i + 1, j + 1) for i, j in edges if matrix[order[i]][order[j]] < 0]
        lengths = sum(j - i for i, j in backward)
        cuts = [sum(i <= r < j for i, j in backward) for r in range(1, m)]
        weighted = sum(c*(1 + degrees[i] - degrees[i+1]) for i, c in enumerate(cuts))
        require(weighted == 2*triangles and sum(cuts) == lengths <= weighted,
                "degree-sorted cuts")
        check_rotations(m + 1, backward, lengths)
    return 2**len(edges)


def paley_matrix(p):
    residues = {x*x % p for x in range(1, p)}
    lifts = [(x, 1) for x in range(p)] + [(1, 0)]

    def sign(t):
        if t % p == 0:
            return 0
        return 1 if t % p in residues else -1

    return [[sign(a*d - b*c) for c, d in lifts] for a, b in lifts]


def check_field(p):
    matrix = paley_matrix(p)
    n = p + 1
    d = p // 2
    counts = [0] * (1 << n)
    for sites in combinations(range(n), 4):
        # Compute the determinant by permutation expansion, independently of the pivot test.
        det = 0
        for image in permutations(sites):
            inversions = sum(x > y for x, y in combinations(image, 2))
            det += (-1)**inversions * prod(matrix[i][j] for i, j in zip(sites, image))
        singular = det % 3 == 0
        counts[sum(1 << i for i in sites)] = int(singular)
        for pivot in sites:
            i, j, k = (v for v in sites if v != pivot)

            def switched(u, v):
                return matrix[pivot][u] * matrix[u][v] * matrix[pivot][v]

            cyclic = switched(i, j) == switched(j, k) == switched(k, i)
            require(cyclic == singular, "pivot cyclicity")
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                counts[mask] += counts[mask ^ bit]
    bounds = {s: max(pivot_bound(s, d, a, x) for a, x in widths(s, d))
              for s in range(4, n + 1)}
    for mask, count in enumerate(counts):
        s = bin(mask).count("1")
        if s >= 4:
            for i in range(n):
                if mask & (1 << i):
                    require(count - counts[mask ^ (1 << i)] >= bounds[s], "pivot bound")
            require(4*count >= s*bounds[s], "four-subset count")
    return len(counts)


def divide_root(poly, root, p):
    """Synthetic division by Z-root with a mandatory zero remainder."""
    work = poly[:]
    for i in range(len(work) - 1, 0, -1):
        work[i-1] = (work[i-1] + root*work[i]) % p
    require(work and work[0] == 0, "forced factor")
    return work[1:]


def residual(p, sites, signs, interval):
    a = len(interval)
    degree = p//2 + a - 2
    weights = [signs[u]*pow(prod(u - v for v in interval if v != u), -1, p)
               for u in interval]
    poly = [comb(degree, j)*sum(c*pow(-u, degree-j, p)
                              for c, u in zip(weights, interval)) % p
            for j in range(degree + 1)]
    while poly and not poly[-1]:
        poly.pop()
    for u in sites:
        if u not in interval:
            for _ in range(a - 1):
                poly = divide_root(poly, u, p)
        elif u in (interval[0], interval[-1]):
            for _ in range(a - 2):
                poly = divide_root(poly, u, p)
    require(poly and len(poly) - 1 <= (p+1)//2 - len(sites)**2//4, "residual degree")
    return poly


def check_windows():
    """All ordered restrictions of a sharp projective example, in a finite chart."""
    p = 31
    affine = (0, 1, 8, 5, 2, 9, 10)
    # The pole 3 avoids the set. The old infinity maps to zero.
    sites = [0] + [pow(u - 3, -1, p) for u in affine]
    matrix = paley_matrix(p)
    # The affine sequence has the reverse orientation. Choose its order after switching.
    signs = {u: matrix[0][u] for u in sites[1:]}
    signs[0] = 1
    if matrix[sites[1]][sites[2]]*signs[sites[1]]*signs[sites[2]] < 0:
        sites[1:] = reversed(sites[1:])
    require(all(matrix[u][v]*signs[u]*signs[v] == 1 for u, v in combinations(sites, 2)),
            "transitive equality example")
    require(len(sites)*(len(sites)+1) == 2*p + 10, "two-window equality")
    checked = 0
    for n in range(4, len(sites)+1):
        a = n//2 + 1
        gamma = (a - 1 + (p//2 - 1)*pow(a, -1, p)) % p
        for subset in combinations(sites, n):
            for i in range(n - a + 1):
                window = subset[i:i+a]
                poly = residual(p, subset, signs, window)
                derivative = [j*poly[j] % p for j in range(1, len(poly))]
                for t in set(subset).difference(window):
                    value = evaluate(poly, t, p)
                    require(value != 0, "exterior denominator")
                    lhs = evaluate(derivative, t, p)*pow(value, -1, p)
                    lhs += (a - 2)*sum(pow(t-u, -1, p) for u in (window[0], window[-1]))
                    lhs -= gamma*sum(pow(t-u, -1, p) for u in window)
                    rhs = -(a - 1)*sum(pow(t-u, -1, p) for u in subset if u != t)
                    require((lhs-rhs) % p == 0, "common exterior logarithmic derivative")
                    checked += 1
    return checked



def check_certificates():
    for p in range(3, 512, 4):
        d = p // 2
        for n in range(4, p + 2):
            a = min(d + 1, n // 2 + 1)
            require((pivot_bound(n, d, a, 1) > 0) == (n*n//4 > d + 1),
                    "exact transitive threshold")
    p, n = 100151, 447
    require(all(p % u for u in range(2, isqrt(p) + 1)), "four-window prime")
    r = (p + 1)//2 - n*n//4
    h = (n + 1)//2
    require(2*r >= h - 4 and 4*r < 3*(h - 16), "four-window improvement")
    p, n = 65539, 384
    require(all(p % u for u in range(2, isqrt(p) + 1)), "prime example")
    bound = pivot_bound(n, p // 2, 244, 58)
    require(bound == max(pivot_bound(n, p // 2, a, x) for a, x in widths(n, p // 2)),
            "optimizing the example")
    require((bound, (n*bound + 3)//4, comb(n, 4)) == (33580, 3223680, 891881376),
            "384-site certificate")
    c, y, z = Fraction(3, 2), Fraction(19, 30), Fraction(3, 20)
    margin = Fraction(1, 4) - 1/(2*c*c) - z*z/3 - (y - Fraction(1, 2) - z)**2
    require(3*z*margin/(4*y) == Fraction(27, 7600), "asymptotic example")


if __name__ == "__main__":
    sources = sum(check_signed_sources(n) for n in range(2, 9))
    tournaments = sum(check_tournaments(m) for m in range(3, 6))
    subsets = sum(check_field(p) for p in (3, 7, 11))
    identities = check_windows()
    check_certificates()
    print(f"{identities} residual identities on restrictions of the 31-prime example")
    print(f"{sources} signed source tests, {tournaments} tournaments, {subsets} projective subsets")
    print("p=65539 n=384: at least 33,580 per pivot and 3,223,680 singular four-subsets")
