#!/usr/bin/env python3
"""Moving cofactor tests for #4784. Python standard library only.

The spherical counting step consumes the two established BLS lattice
exclusions listed in quotient-escape.md. It does not re-run those searches.
Run at the repository root, with assertions enabled.
"""

import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb

from sponsor_ceilings.new_quotient import count

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
P1 = 365375409332725729550921208179070755120141565953
P2 = 730750818665451459101842416358141509841924915201
PRIMES = (65537, P1, P2, BLS)
BUDGET = BLS >> 128


def grid(p, n):
    assert (p - 1) % n == 0 and n & (n - 1) == 0
    z = next(
        u
        for b in range(2, 200)
        if pow(u := pow(b, (p - 1) // n, p), n // 2, p) == p - 1
    )
    return tuple(pow(z, j, p) for j in range(n))


def loc(T, p):
    a = [1]
    for z in T:
        a = [(u - z * v) % p for u, v in zip([0] + a, a + [0])]
    return tuple(a)


def mul(A, B, p):
    v = [0] * (len(A) + len(B) - 1)
    for j, a in enumerate(A):
        for k, b in enumerate(B):
            v[j + k] += a * b
    return tuple(x % p for x in v)


def evaluate(A, z, p):
    a = 0
    for c in reversed(A):
        a = (z * a + c) % p
    return a


def divmod_monic(A, D, p):
    assert D[-1] == 1
    t = list(A)
    q = [0] * (len(A) - len(D) + 1)
    for i in reversed(range(len(q))):
        c = q[i] = t.pop()
        for j, d in enumerate(D[:-1]):
            t[i + j] = (t[i + j] - c * d) % p
    return tuple(q), tuple(t)


def exchange_histogram(p):
    xs = grid(p, 16)
    quartets = [
        (sum(1 << i for i in ids), loc((xs[i] for i in ids), p))
        for ids in combinations(range(16), 4)
    ]
    inv = {}
    histogram = Counter()
    for i, (mask, a) in enumerate(quartets):
        for other, b in quartets[:i]:
            if mask & other or a[3] == b[3]:
                continue
            t = (a[3] - b[3]) % p
            if t not in inv:
                inv[t] = pow(t, -1, p)
            c = inv[t]
            histogram[tuple((a[j] - b[j]) * c % p for j in range(3))] += 1
    census = Counter(histogram.values())
    assert census == {1: 440912, 2: 2432, 3: 832, 4: 96, 5: 96, 6: 96, 22: 8, 44: 8}
    peaks = []
    for x in (xs[1], 1):
        D = (0, -x % p, 0, 1)
        allowed = sum(1 << i for i, y in enumerate(xs) if evaluate(D, y, p))
        remainders = [(mask, divmod_monic(a, D, p)[1]) for mask, a in quartets]
        raw = max(Counter(r for _, r in remainders).values())
        legal = max(
            Counter(r for mask, r in remainders if mask & allowed == mask).values()
        )
        peaks.append((histogram[D[:3]], raw, legal))
    assert peaks == [(44, 2, 2), (22, 7, 2)]
    print("histogram", p, sorted(census.items()), "exchanges/raw/legal", peaks)


def cofactor(L, ell, p, beta):
    """Unique monic cofactor forcing L*A = beta mod Y^ell, when ell>0."""
    a = []
    inv = pow(L[0], -1, p)
    for j in range(ell):
        c = beta if j == 0 else 0
        a.append((c - sum(L[j - i] * a[i] for i in range(j))) * inv % p)
    return tuple(a + [1])


def moving(p, n, t, beta, report=False):
    """Exhaust a fixed jet slice. D=Y^ell (Y^3-1), reserve 1."""
    xs = grid(p, n)
    assert 1 not in xs[1:] and beta % p != 0
    stats = []
    for ell in range(4):
        D = (0,) * ell + (p - 1, 0, 0, 1)
        groups = {}
        for T in combinations(xs[1:], t):
            L = loc(T, p)
            A = cofactor(L, ell, p, beta)
            P = mul(A, L, p)
            if ell:
                assert P[:ell] == (beta,) + (0,) * (ell - 1)
            # Check only the cubic part. The forced zero jet is fixed.
            key = tuple(sum(P[j::3]) % p for j in range(3))
            groups.setdefault(key, []).append((P, A))
        raw = max(map(len, groups.values()))

        # Order by merged products first and prefer varying cofactors on ties.
        def score(g):
            return len({v[0] for v in g}), len({v[1] for v in g}), -len(g)

        winner = max(groups.values(), key=score)
        merged, cofs, _ = score(winner)
        reduced = {P for P, A in winner}
        _, residue = divmod_monic(winner[0][0], D, p)
        # Explicit centre on the quotient, including an arbitrary pole value.
        R = winner[0][0]
        w = {x: evaluate(R, x, p) * pow(evaluate(D, x, p), -1, p) % p for x in xs[1:]}
        w[1] = 0
        messages = set()
        for P in reduced:
            assert divmod_monic(P, D, p)[1] == residue
            q, rem = divmod_monic(tuple((x - y) % p for x, y in zip(R, P)), D, p)
            assert not any(rem) and q[-1] == 0 and len(q) == t - 2
            v = tuple(evaluate(q, x, p) for x in xs)
            assert sum(v[j] == w[x] for j, x in enumerate(xs)) >= t
            messages.add(v)
        assert len(messages) == merged
        stats.append((raw, merged, cofs))
        if report:
            print("centre", p, n, t, ell, "D", D, "R", R, "w", tuple(w[x] for x in xs))
    print("slice", p, n, t, beta, stats)
    return stats


def controls():
    # A single product has four support descriptions. No list of four messages.
    p = 65537
    S = grid(p, 16)[1:5]
    products = [mul(loc(T, p), loc(set(S) - set(T), p), p) for T in combinations(S, 3)]
    assert len(products) == 4 and len(set(products)) == 1
    assert all(x == loc(S, p) for x in products)
    # Al Kindi at eighth rate. The cubic construction at quarter rate.
    assert comb(255, 33) // 256 >= 2**128
    assert count(9, 3, 132) == 780065740149614783437684101026995903093214576
    assert count(9, 3, 132) // 512 >= 2**128
    n = 2**30
    assert n - (33 * 2**22 + 2**22 - 1) == 931135489
    assert n - (132 * 2**21 + 2**21 - 1) == 794820609
    # Disjoint balls of radius 15 in the Johnson graph on 131-subsets.
    ball = sum(comb(131, i) * comb(124, i) for i in range(16))
    assert 2**128 * ball > comb(255, 131)
    print("packing radius 15", comb(255, 131) // ball, "BLS budget", BUDGET)


def cap(R, j):
    """Spherical upper bound for profiles, with b chosen in thousandths."""
    b = Q(j, 1000)
    n = 65
    alpha = 1 - Q(135, 2 * R)
    assert alpha < b < 1
    v = [Q(1), b]
    while v[-1] > 0:
        k = len(v) - 1
        v.append(((2 * k + n - 2) * b * v[-1] - k * v[-2]) / (k + n - 2))
    assert v[-1] <= 0
    H = [
        comb(n - 1 + k, k) - (comb(n - 3 + k, k - 2) if k >= 2 else 0)
        for k in range(len(v) - 1)
    ]
    g = sum(a * x for a, x in zip(H, v))
    w = sum(a * x * x for a, x in zip(H, v))
    return (1 - alpha) * g * g // ((b - alpha) * w)


def mask(lo, z):
    """Weighted inverse-pair count per prescribed profile."""
    assert z >= 1
    a = [Q(1)]
    for _ in range(7):
        t = [0, 0] + a + [0, 0]
        a = [z * (u * u + w * w) + v * v for u, v, w in zip(t, t[1:], t[2:])]
    return max(a) // z**lo


def profile_bound():
    # At most cap(R,b) profiles have a representative of weight <= R.
    # Price a profile by its lightest representative, including ALL heavier masks.
    # Parameters in thousandths (sphere) and hundredths (masks) are witnesses.
    params = [
        (124, 100),
        (124, 100),
        (124, 100),
        (124, 100),
        (124, 100),
        (124, 100),
        (124, 100),
        (124, 100),
        (124, 100),
        (140, 100),
        (211, 101),
        (211, 102),
        (211, 104),
        (211, 106),
        (211, 108),
        (211, 110),
        (212, 112),
        (216, 114),
        (241, 116),
        (280, 118),
        (280, 120),
        (280, 122),
        (280, 124),
        (280, 126),
        (281, 128),
        (284, 130),
        (304, 133),
        (337, 135),
        (337, 137),
        (337, 140),
        (337, 142),
        (337, 145),
        (338, 148),
        (342, 150),
        (359, 153),
        (386, 154),
        (386, 155),
        (386, 158),
        (386, 161),
        (386, 164),
        (386, 167),
        (391, 170),
        (406, 174),
        (428, 177),
        (428, 181),
        (428, 186),
        (428, 190),
        (428, 195),
        (429, 200),
        (433, 207),
        (447, 213),
        (465, 221),
        (465, 230),
        (465, 241),
        (465, 255),
        (465, 272),
        (466, 297),
        (470, 336),
        (481, 415),
        (498, 1299),
    ]
    assert len(params) == 60  # weights 68 through 127
    previous = total = 0
    last_price = None
    for R in range(128):
        if R <= 67:
            # Pairwise distances have square > 135. Sum over unordered pairs.
            C = 135 // (135 - 2 * R)
            t = 100
        else:
            j, t = params[R - 68]
            C = cap(R, j)
        assert C >= previous
        # At depth d from the leaves the disjoint vectors have squared norm 2^-d.
        # Hence <=64 singletons implies at most one orientation with prescribed jets.
        assert sum(Q(1, 2**d) for d in range(7)) == Q(127, 64)
        price = mask(R, Q(t, 100)) * (1 if R >= 63 else 64)
        if last_price is not None:
            price = min(last_price, price)
        total += (C - previous) * price
        previous = C
        last_price = price
    bound = 2 * total
    print("cumulative profile bound", bound, BUDGET // bound)
    print(
        "one to three moving factors",
        bound * 256,
        bound * comb(257, 2),
        bound * comb(258, 3),
    )
    assert bound * comb(258, 3) < BUDGET
    assert bound * 256 * 19000 < BUDGET


def paired_bound():
    # At order 512 remove the j singletons. A fixed corrected two-jet
    # determines a two-jet on the t remaining antipodal pairs, now at order 256.
    z = Q(1, 2)
    a = [Q(1)]
    for _ in range(7):
        w = [0, 0] + a + [0, 0]
        a = [h * h + z * v * v + z * z * u * u for u, v, h in zip(w, w[1:], w[2:])]
    total = 0
    for j in range(0, 13, 2):
        t = (68 - j) // 2
        # Centre occupancies at t/127. Including -1 only decreases the bound.
        r = 2 * t - Q(t * t, 127)
        assert 2 * r < 135
        C = 135 // (135 - 2 * r)
        M = max(a) // (z**t)
        total += comb(256, j) * 2**j * 2 * C * M
        print("paired", j, t, C, M, total)
    print("paired jet classes", BUDGET // total, "linear moving bound", 512 * total)
    assert total * 512 < BUDGET


def jet_cap():
    choices = [
        (80, 211, 100),
        (84, 212, 105),
        (88, 280, 115),
        (92, 281, 120),
        (96, 337, 130),
        (100, 338, 140),
        (104, 386, 150),
        (108, 386, 160),
        (112, 428, 170),
        (116, 429, 185),
        (120, 465, 205),
        (124, 466, 240),
        (127, 498, 335),
    ]
    lo = total = 0
    for R, j, t in choices:
        C = cap(R, j)
        M = mask(lo, Q(t, 100))
        print(lo, R, C, M, C * M)
        assert lo <= R
        total += C * M
        lo = R + 1
    print("weighted", total)
    bound = total * 256 * 2 * 64
    print(bound, bound.bit_length(), BUDGET // bound)
    assert lo == 128 and bound < 2**123 and bound < BUDGET
    assert total == 33005217941479444053661277937900
    assert BUDGET == 154095187621958656428822154526901524485
    assert BUDGET // (total * 128) == 36475
    assert total * 128 * 32896 == 138974675123572197323422899077780275200


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    if not __debug__:
        raise SystemExit("run without -O")
    controls()
    jet_cap()
    profile_bound()
    paired_bound()
    for p in PRIMES:
        exchange_histogram(p)
    for n, t, p, expected in (
        (16, 7, 17, [(5, 5), (17, 4), (37, 5), (120, 5)]),
        (16, 7, 97, [(2, 2), (2, 2), (8, 2), (8, 2)]),
        (16, 7, 65537, [(2, 2), (2, 2), (1, 1), (8, 1)]),
        (16, 7, BLS, [(2, 2), (2, 2), (1, 1), (1, 1)]),
        (32, 5, 97, [(5, 5), (4, 4), (18, 5), (27, 4)]),
        (32, 5, 65537, [(2, 2), (12, 2), (6, 1), (6, 1)]),
        (32, 5, BLS, [(2, 2), (2, 2), (1, 1), (1, 1)]),
    ):
        values = moving(p, n, t, 2, report=(p == 97 and n == 16))
        assert [v[:2] for v in values] == expected
