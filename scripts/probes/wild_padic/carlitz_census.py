#!/usr/bin/env python3
"""Function-field analogue of the transfer question (lane 15, seed (d)).

Dictionary.  Z -> A = F_2[t];  a prime p = 1 mod n -> an irreducible P = 1 mod t^nu;
F_p -> F = A/P (a field with 2^deg(P) elements);  mu_n -> the t^nu-torsion W of the Carlitz
module C_t(x) = t x + x^2 in F, which has 2^nu points exactly when t^nu | P - 1;
Q(zeta_n) -> the Carlitz cyclotomic field K(Lambda_{t^nu}) (the "generic fibre").
W is an F_2-subspace of F of dimension nu, stable under x -> theta x + x^2 (theta = t mod P).

A split pencil of degree d on W is a triple of pairwise disjoint d-subsets with linearly
dependent monic locators.  The census enumerates all of them for every admissible P of each
degree and separates
  subspace type: the three fibres are cosets of one F_2-subspace V of W (then Z_S = L_V - c
                 with L_V the additive polynomial of V; such pencils exist for every P),
  equal-sum, pullback, other: see classify().
usage: carlitz_census.py NU D MMAX     (NU = 4 or 5; field degree deg P <= MMAX <= 16)
"""
import sys
from itertools import combinations
from math import comb


def poly_mulmod(a, b, P, m):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> m & 1:
            a ^= P
    return r


def is_irreducible(P):
    m = P.bit_length() - 1
    # x^(2^m) = x mod P and gcd conditions via repeated squaring for prime divisors of m
    def powx(e):
        x = 2
        for _ in range(e):
            x = poly_mulmod(x, x, P, m)
        return x
    if powx(m) != 2:
        return False
    for r in range(2, m + 1):
        if m % r == 0 and all(r % s for s in range(2, r)):
            y = powx(m // r) ^ 2
            # gcd(y, P) must be 1
            a, b = P, y
            while b:
                while a.bit_length() >= b.bit_length() and a:
                    a ^= b << (a.bit_length() - b.bit_length())
                a, b = b, a
            if a != 1:
                return False
    return True


class GF:
    def __init__(self, P):
        self.P = P
        self.m = P.bit_length() - 1
        self.q = 1 << self.m
        # find a generator and build log tables
        for g in range(2, self.q):
            x = 1
            exp = [0] * (2 * self.q)
            log = [0] * self.q
            ok = True
            for i in range(self.q - 1):
                exp[i] = x
                if i and x == 1:
                    ok = False
                    break
                log[x] = i
                x = poly_mulmod(x, g, P, self.m)
            if ok and x == 1:
                for i in range(self.q - 1, 2 * self.q):
                    exp[i] = exp[i - (self.q - 1)]
                self.exp, self.log = exp, log
                return
        raise ValueError

    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        return self.exp[self.log[a] + self.log[b]]

    def inv(self, a):
        return self.exp[self.q - 1 - self.log[a]]


def torsion(F, nu):
    theta = 2  # the class of t
    W = []
    for x in range(F.q):
        y = x
        for _ in range(nu):
            y = F.mul(theta, y) ^ F.mul(y, y)
        if y == 0:
            W.append(x)
    return W


def locator(F, pts):
    poly = [1]
    for x in pts:
        new = [0] * (len(poly) + 1)
        for k, c in enumerate(poly):
            new[k + 1] ^= c
            new[k] ^= F.mul(x, c)
        poly = new
    return poly


def pencils(F, W, d):
    n = len(W)
    sets = list(combinations(range(n), d))
    locs = [tuple(locator(F, [W[i] for i in S])[:d]) for S in sets]
    masks = [sum(1 << i for i in S) for S in sets]
    found = []
    for ia in range(len(sets)):
        La, ma = locs[ia], masks[ia]
        table = {}
        for ib in range(ia + 1, len(sets)):
            if masks[ib] & ma:
                continue
            diff = [x ^ y for x, y in zip(locs[ib], La)]
            t = next(k for k in range(d - 1, -1, -1) if diff[k])
            inv = F.inv(diff[t])
            key = tuple(F.mul(x, inv) for x in diff)
            table.setdefault(key, []).append(ib)
        for lst in table.values():
            for i in range(len(lst)):
                for j in range(i + 1, len(lst)):
                    if not masks[lst[i]] & masks[lst[j]]:
                        found.append((sets[ia], sets[lst[i]], sets[lst[j]]))
    return found


def is_subspace_type(W, tr):
    A, B, C = ([W[i] for i in S] for S in tr)
    V = {a ^ A[0] for a in A}
    if any((x ^ y) not in V for x in V for y in V):
        return False
    return {b ^ B[0] for b in B} == V and {c ^ C[0] for c in C} == V


def xor_all(S):
    r = 0
    for x in S:
        r ^= x
    return r


def classify(W, tr):
    """subspace | equal-sum | pullback | other  (first matching class in that order).

    equal-sum: the three fibres have the same sum in F (the X^(d-1) coefficients agree), which
               for subsets of an F_2-subspace is a combinatorial condition and removes one of the
               d - 1 field conditions.
    pullback:  the three fibres are all stable under translation by one nonzero v in W, so the
               pencil is the pullback of a pencil of degree d/2 under X -> X^2 + vX.
    """
    if is_subspace_type(W, tr):
        return "subspace"
    A, B, C = ([W[i] for i in S] for S in tr)
    for v in W:
        if v and all({x ^ v for x in S} == set(S) for S in (A, B, C)):
            return "pullback"
    if xor_all(A) == xor_all(B) == xor_all(C):
        return "equal-sum"
    return "other"


def count_equal_sum_triples(n, d):
    """Unordered triples of pairwise disjoint d-subsets of F_2^nu with one common sum."""
    by_sum = {}
    for S in combinations(range(n), d):
        by_sum.setdefault(xor_all(S), []).append(sum(1 << i for i in S))
    total = 0
    for lst in by_sum.values():
        for i in range(len(lst)):
            ok = [m for m in lst[i + 1:] if not m & lst[i]]
            for j in range(len(ok)):
                total += sum(1 for m in ok[j + 1:] if not m & ok[j])
    return total


def main(argv):
    if len(argv) != 4:
        print(__doc__)
        return
    nu, d, mmax = int(argv[1]), int(argv[2]), int(argv[3])
    n = 1 << nu
    ntr = comb(n, d) * comb(n - d, d) * comb(n - 2 * d, d) // 6
    neq = count_equal_sum_triples(n, d)
    print("nu=%d (n=%d points), d=%d: %d triples of disjoint d-sets, %d of them with equal sums"
          % (nu, n, d, ntr, neq))
    print("first moments per prime: naive = triples / 2^(m(d-1)); "
          "equal-sum = equal-sum triples / 2^(m(d-2))")
    for m in range(nu + 1, mmax + 1):
        rows = []
        for u in range(1 << (m - nu - 1), 1 << (m - nu)) if m > nu else [1]:
            P = 1 | ((u | (1 << (m - nu))) << nu)
            if P.bit_length() - 1 != m or not is_irreducible(P):
                continue
            F = GF(P)
            W = torsion(F, nu)
            assert len(W) == n, (bin(P), len(W))
            hist = {"subspace": 0, "equal-sum": 0, "pullback": 0, "other": 0}
            for tr in pencils(F, W, d):
                hist[classify(W, tr)] += 1
            rows.append((P, hist))
        if not rows:
            continue
        tot = {key: sum(r[1][key] for r in rows) for key in rows[0][1]}
        print("deg P = %2d: %3d primes; subspace per prime %s; totals over primes: equal-sum %d, "
              "pullback %d, other %d; first moments summed over primes: naive %.2f, equal-sum %.2f"
              % (m, len(rows), sorted({r[1]["subspace"] for r in rows}), tot["equal-sum"],
                 tot["pullback"], tot["other"], len(rows) * ntr / 2.0 ** (m * (d - 1)),
                 len(rows) * neq / 2.0 ** (m * max(d - 2, 0))))
        sys.stdout.flush()


if __name__ == "__main__":
    main(sys.argv)
