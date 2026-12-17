#!/usr/bin/env python3
"""p-adic lifting depth of split pencils on mu_n (lane 15, seed (a)).

A split pencil of degree d on mu_n in F_p is a triple of pairwise disjoint d-subsets A, B, C of
mu_n with Z_C = alpha Z_A + (1 - alpha) Z_B (monic locators).  Every point of mu_n in F_p has a
unique Teichmuller lift in Z_p, so the triple has a canonical lift.  Its DEPTH is the largest m
such that Z_C = alpha Z_A + (1 - alpha) Z_B holds modulo p^m for the lifted locators and some
alpha in Z/p^m.  Depth infinity (here: >= the working precision K) means the triple is a pencil
over Q(zeta_n); depth exactly 1 is an "accident" that does not even lift to Z/p^2.

Modes
  certs            depth, residual valuations, Jacobian ranks and the first obstruction class at
                   the eight published accident certificates
  census n d PMAX  exhaustive census of all pencils of degree d on mu_n for every prime
                   p = 1 mod n, p <= PMAX, with the depth histogram and the first-moment prediction
Exact integer arithmetic only.  Standard library only.
"""
import sys
from itertools import combinations
from math import comb

K_DEFAULT = 6


def is_prime(m):
    if m < 2:
        return False
    i = 2
    while i * i <= m:
        if m % i == 0:
            return False
        i += 1
    return True


def element_of_order(n, p):
    for a in range(2, p):
        g = pow(a, (p - 1) // n, p)
        if pow(g, n // 2, p) != 1:
            return g
    raise ValueError


def teich(x, p, K):
    q = p ** K
    t = x % q
    for _ in range(K):
        t = pow(t, p, q)
    return t


def locator(pts, q):
    poly = [1]
    for x in pts:
        new = [0] * (len(poly) + 1)
        for k, c in enumerate(poly):
            new[k + 1] = (new[k + 1] + c) % q
            new[k] = (new[k] - x * c) % q
        poly = new
    return poly  # poly[k] = coefficient of X^k


def vp(x, p, K):
    x %= p ** K
    if x == 0:
        return K
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def depth_data(n, p, g, A, B, C, K=K_DEFAULT):
    """Return (depth, residual valuations by coefficient, alpha mod p, obstruction vector)."""
    q = p ** K
    tg = teich(g, p, K)
    pts = [pow(tg, i, q) for i in range(n)]
    ZA, ZB, ZC = (locator([pts[i] for i in S], q) for S in (A, B, C))
    d = len(A)
    U = [(ZB[k] - ZA[k]) % q for k in range(d)]
    V = [(ZC[k] - ZA[k]) % q for k in range(d)]
    t = next(k for k in range(d - 1, -1, -1) if U[k] % p)
    beta = V[t] * pow(U[t], -1, q) % q
    E = [(V[k] - beta * U[k]) % q for k in range(d)]
    vals = [vp(e, p, K) for e in E]
    depth = min(vals)
    obstruction = None
    if 1 <= depth < K:
        pd = p ** depth
        obstruction = [(e // pd) % p for e in E]
    return depth, vals, (1 - beta) % p, obstruction, t


def rank_mod_p(M, p):
    M = [row[:] for row in M]
    r = 0
    rows = len(M)
    cols = len(M[0]) if M else 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c] % p), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], -1, p)
        M[r] = [x * inv % p for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] % p:
                f = M[i][c]
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[r])]
        r += 1
        if r == rows:
            break
    return r


def jacobian_ranks(n, p, g, A, B, C):
    """Ranks modulo p of two Jacobians at the point (A, B, C, alpha).

    free:  the d coefficient equations of Z_C - alpha Z_A - (1-alpha) Z_B in the 3d + 1 unknowns
           (roots of A, B, C and alpha), no torsion condition.  Rank d means the pencil variety
           is smooth of dimension 2d + 1 there.
    rigid: the same d equations together with the 3d equations x^n - 1 = 0.  Rank 3d + 1 (full
           column rank) means the configuration scheme is unramified over Z_p at the point.
    """
    d = len(A)
    pts = [pow(g, i, p) for i in range(n)]
    ra, rb, rc = ([pts[i] for i in S] for S in (A, B, C))
    ZA, ZB, ZC = (locator(S, p) for S in (ra, rb, rc))
    U = [(ZB[k] - ZA[k]) % p for k in range(d)]
    V = [(ZC[k] - ZA[k]) % p for k in range(d)]
    t = next(k for k in range(d - 1, -1, -1) if U[k])
    beta = V[t] * pow(U[t], -1, p) % p
    alpha = (1 - beta) % p

    def dlocator(roots, j):
        # derivative of prod (X - x_i) with respect to x_j is -prod_{i != j} (X - x_i)
        others = roots[:j] + roots[j + 1:]
        L = locator(others, p)
        return [(-c) % p for c in L] + [0]

    cols = []
    for j in range(d):
        D = dlocator(ra, j)
        cols.append([(-alpha * D[k]) % p for k in range(d)])
    for j in range(d):
        D = dlocator(rb, j)
        cols.append([(-beta * D[k]) % p for k in range(d)])
    for j in range(d):
        D = dlocator(rc, j)
        cols.append([D[k] % p for k in range(d)])
    cols.append([(ZB[k] - ZA[k]) % p for k in range(d)])  # d/d alpha
    free = [[cols[c][k] for c in range(3 * d + 1)] for k in range(d)]
    rigid = [row[:] for row in free]
    allroots = ra + rb + rc
    for j, x in enumerate(allroots):
        row = [0] * (3 * d + 1)
        row[j] = n * pow(x, n - 1, p) % p
        rigid.append(row)
    return rank_mod_p(free, p), rank_mod_p(rigid, p)


def cyc_mul(a, b, h):
    r = [0] * h
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    k = i + j
                    if k < h:
                        r[k] += x * y
                    else:
                        r[k - h] -= x * y
    return r


def locator_char0(S, n):
    h = n // 2
    poly = [[1] + [0] * (h - 1)]
    for s in S:
        z = [0] * h
        e = s % n
        if e < h:
            z[e] = 1
        else:
            z[e - h] = -1
        new = [[0] * h for _ in range(len(poly) + 1)]
        for k, c in enumerate(poly):
            new[k + 1] = [x + y for x, y in zip(new[k + 1], c)]
            zc = cyc_mul(z, c, h)
            new[k] = [x - y for x, y in zip(new[k], zc)]
        poly = new
    return poly


def char0_pencil(A, B, C, n):
    """Exact test in Z[x]/(x^(n/2)+1): are the three locators linearly dependent."""
    h = n // 2
    ZA, ZB, ZC = (locator_char0(S, n) for S in (A, B, C))
    d = len(A)
    U = [[x - y for x, y in zip(ZB[k], ZA[k])] for k in range(d)]
    V = [[x - y for x, y in zip(ZC[k], ZA[k])] for k in range(d)]
    t = max(k for k in range(d) if any(U[k]))
    return all(cyc_mul(V[t], U[k], h) == cyc_mul(U[t], V[k], h) for k in range(d))


CERTS = [
    (64, 193, 125,
     [6, 14, 18, 20, 27, 36, 38, 41, 45, 49, 62],
     [2, 15, 19, 23, 26, 28, 37, 44, 46, 50, 58],
     [0, 4, 10, 11, 13, 30, 34, 51, 53, 54, 60]),
    (64, 257, 81,
     [1, 11, 15, 28, 39, 40, 43, 44, 47, 51, 52],
     [12, 13, 17, 20, 21, 24, 25, 36, 49, 53, 63],
     [0, 2, 6, 7, 18, 23, 41, 46, 57, 58, 62]),
    (64, 449, 391,
     [5, 16, 19, 20, 21, 26, 27, 49, 53, 55, 62],
     [2, 9, 11, 15, 37, 38, 43, 44, 45, 48, 59],
     [1, 8, 12, 25, 29, 32, 35, 39, 52, 56, 63]),
    (64, 193, 125,
     [1, 6, 11, 18, 19, 20, 21, 27, 28, 35, 50, 55, 60, 62],
     [2, 4, 9, 14, 29, 36, 37, 43, 44, 45, 46, 53, 58, 63],
     [0, 3, 8, 13, 16, 23, 24, 32, 40, 41, 48, 51, 56, 61]),
    (32, 193, 185,
     [0, 3, 7, 10, 11, 12, 16], [14, 18, 19, 20, 23, 27, 30], [1, 2, 9, 21, 28, 29, 31]),
    (32, 257, 136,
     [0, 4, 6, 8, 10, 12, 16], [2, 5, 7, 15, 17, 19, 26], [1, 9, 11, 14, 22, 29, 31]),
    (32, 353, 294,
     [0, 2, 4, 12, 15, 21, 24], [1, 6, 9, 13, 20, 26, 28], [3, 8, 10, 16, 23, 27, 30]),
    (32, 97, 28,
     [6, 8, 10, 13, 15, 27], [5, 17, 19, 22, 24, 26], [0, 1, 4, 16, 28, 31]),
]

# characteristic-0 controls: the cubic pencil on mu_16 and a power-map pencil
CONTROLS = [
    (16, "x^4 - c", [0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14]),
    (32, "x^8 - c", list(range(0, 32, 4)), list(range(1, 32, 4)), list(range(2, 32, 4))),
]


def run_certs():
    print("accident certificates (n, d, p): depth, residual valuations, Jacobian ranks")
    for (n, p, g, A, B, C) in CERTS:
        d = len(A)
        depth, vals, alpha, obs, t = depth_data(n, p, g, A, B, C)
        rf, rr = jacobian_ranks(n, p, g, A, B, C)
        c0 = char0_pencil(A, B, C, n)
        print("  (%d,%d,%d): depth %d; v_p of residual coefficients %s; free rank %d of %d; "
              "rigid rank %d of %d columns; char-0 pencil %s"
              % (n, d, p, depth, vals, rf, d, rr, 3 * d + 1, c0))
        print("      first obstruction class (E/p mod p, pivot coefficient %d set to 0): %s"
              % (t, obs))
        assert depth == 1 and rf == d and rr == 3 * d + 1 and not c0
    print("characteristic-0 controls reduced at several primes")
    for (n, name, A, B, C) in CONTROLS:
        d = len(A)
        assert char0_pencil(A, B, C, n)
        for p in [q for q in range(n + 1, 2000, n) if is_prime(q)][:4]:
            g = element_of_order(n, p)
            depth, vals, alpha, obs, t = depth_data(n, p, g, A, B, C)
            rf, rr = jacobian_ranks(n, p, g, A, B, C)
            print("  %s on mu_%d at p=%d: depth >= %d; free rank %d of %d; rigid rank %d of %d"
                  % (name, n, p, depth, rf, d, rr, 3 * d + 1))
            assert depth == K_DEFAULT and rf == d and rr == 3 * d + 1
    print("OK: Jacobian ranks are full at accidents and at characteristic-0 pencils alike;")
    print("    the accidents are the points of depth 1.")


def census(n, d, pmax, K=4, verbose=True):
    """All unordered pencils {A, B, C} of degree d on mu_n for primes p = 1 mod n up to pmax."""
    sets = list(combinations(range(n), d))
    ntriples = comb(n, d) * comb(n - d, d) * comb(n - 2 * d, d) // 6
    total = {}
    for p in range(n + 1, pmax + 1, n):
        if not is_prime(p):
            continue
        g = element_of_order(n, p)
        pts = [pow(g, i, p) for i in range(n)]
        locs = [tuple(locator([pts[i] for i in S], p)[:d]) for S in sets]
        masks = [sum(1 << i for i in S) for S in sets]
        found = set()
        for ia, S in enumerate(sets):
            La = locs[ia]
            ma = masks[ia]
            table = {}
            for ib in range(ia + 1, len(sets)):
                if masks[ib] & ma:
                    continue
                diff = [(x - y) % p for x, y in zip(locs[ib], La)]
                t = next(k for k in range(d - 1, -1, -1) if diff[k])
                inv = pow(diff[t], -1, p)
                key = tuple(x * inv % p for x in diff)
                table.setdefault(key, []).append(ib)
            for key, lst in table.items():
                if len(lst) < 2:
                    continue
                for i in range(len(lst)):
                    for j in range(i + 1, len(lst)):
                        if masks[lst[i]] & masks[lst[j]]:
                            continue
                        found.add((ia, lst[i], lst[j]))
        hist = {}
        nchar0 = 0
        deep = []
        for (ia, ib, ic) in found:
            A, B, C = sets[ia], sets[ib], sets[ic]
            depth, vals, alpha, obs, t = depth_data(n, p, g, list(A), list(B), list(C), K)
            if depth >= K:
                c0 = char0_pencil(A, B, C, n)
                if c0:
                    nchar0 += 1
                    continue
            hist[depth] = hist.get(depth, 0) + 1
            if depth >= 2:
                deep.append((depth, A, B, C))
        nonpencil = ntriples - nchar0
        pred = [nonpencil / p ** (m * (d - 1)) for m in (1, 2, 3)]
        total[p] = (len(found), nchar0, dict(sorted(hist.items())), pred)
        if verbose:
            print("n=%d d=%d p=%d: %d pencils, %d from char 0; accident depth histogram %s; "
                  "first-moment prediction for depth>=1,2,3: %.1f, %.3f, %.5f"
                  % (n, d, p, len(found), nchar0, dict(sorted(hist.items())),
                     pred[0], pred[1], pred[2]))
            for (depth, A, B, C) in sorted(deep)[:3]:
                print("     depth-%d accident: A=%s B=%s C=%s (g=%d)" % (depth, A, B, C, g))
        sys.stdout.flush()
    return total


def main(argv):
    if len(argv) >= 2 and argv[1] in ("-h", "--help"):
        print(__doc__)
        return
    if len(argv) < 2 or argv[1] == "certs":
        run_certs()
    elif argv[1] == "census":
        n, d, pmax = int(argv[2]), int(argv[3]), int(argv[4])
        census(n, d, pmax)
    else:
        print(__doc__)


if __name__ == "__main__":
    main(sys.argv)
