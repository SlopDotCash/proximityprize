#!/usr/bin/env python3
"""Exact list/concurrent-flat versus MCA/transversal-line certificates.

Standard library only. All claims use integer or prime-field arithmetic.
The large-length assertion uses the cited BGM theorem, not this finite probe.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from itertools import combinations
from math import comb, prod

DOMAIN = (0, 1, 3, 7, 12, 20, 30, 44)
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
CHAR_BOUND = 469_437_409  # Exclusive upper bound on absolute certificate entries.


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def locator(xs):
    ans = [1]
    for x in xs:
        nxt = [0] * (len(ans) + 1)
        for i, a in enumerate(ans):
            nxt[i] -= x * a
            nxt[i + 1] += a
        ans = nxt
    return tuple(ans)


def det(rows):
    """Fraction-free Bareiss determinant, including row swaps."""
    a = [list(row) for row in rows]
    n, sign, previous = len(a), 1, 1
    for j in range(n - 1):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            sign = -sign
        v = a[j][j]
        for i in range(j + 1, n):
            for k in range(j + 1, n):
                numerator = a[i][k] * v - a[i][j] * a[j][k]
                require(numerator % previous == 0, "Bareiss exact division")
                a[i][k] = numerator // previous
            a[i][j] = 0
        previous = v
    return sign * a[-1][-1]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def peval(f, x, p=None):
    ans = 0
    for a in reversed(f):
        ans = ans * x + a
        if p:
            ans %= p
    return ans


def interpolate(xs, ys, p):
    ans = [0] * len(xs)
    for i, (x, y) in enumerate(zip(xs, ys)):
        others = xs[:i] + xs[i + 1 :]
        scale = y * pow(prod(x - z for z in others) % p, -1, p) % p
        for j, a in enumerate(locator(others)):
            ans[j] = (ans[j] + scale * a) % p
    return tuple(ans)


def near_words(word, p):
    """Independent exhaustive interpolation: every cubic with >=5 hits."""
    found = {}
    for S in combinations(range(8), 4):
        f = interpolate(tuple(DOMAIN[i] for i in S), tuple(word[i] for i in S), p)
        hits = tuple(i for i, x in enumerate(DOMAIN) if peval(f, x, p) == word[i])
        if len(hits) >= 5:
            found[f] = hits
    return found


def list_upper_certificate():
    """Exclude four distinct errors of weight <=3 with the same syndrome."""
    triples = list(combinations(range(8), 3))
    sets = {T: frozenset(T) for T in triples}
    normals = {T: locator(tuple(DOMAIN[i] for i in T)) for T in triples}
    four_count, mixed_count, max_minor = 0, 0, 0
    for family in combinations(triples, 4):
        if any(len(sets[A] & sets[B]) > 1 for A, B in combinations(family, 2)):
            continue
        value = det([normals[T] for T in family])
        require(value != 0, ("four triple errors not excluded", family))
        max_minor = max(max_minor, abs(value))
        four_count += 1
    for pair in combinations(range(8), 2):
        Q = locator(tuple(DOMAIN[i] for i in pair))
        pair_normals = [Q + (0,), (0,) + Q]
        remaining = [T for T in triples if not set(pair) & sets[T]]
        for family in combinations(remaining, 3):
            if any(len(sets[A] & sets[B]) > 1 for A, B in combinations(family, 2)):
                continue
            rows = pair_normals + [normals[T] for T in family]
            minor = next(
                (
                    det([rows[i] for i in inds])
                    for inds in combinations(range(5), 4)
                    if det([rows[i] for i in inds])
                ),
                0,
            )
            require(
                minor != 0, ("one pair and three triples not excluded", pair, family)
            )
            max_minor = max(max_minor, abs(minor))
            mixed_count += 1
    require((four_count, mixed_count) == (42840, 3360), "support census totals")
    require(max_minor < CHAR_BOUND, "characteristic certificate")
    print(
        "Integer list upper certificate:",
        four_count,
        "four-triple systems,",
        mixed_count,
        "mixed systems; largest chosen minor",
        max_minor,
    )
    return triples, normals


def barycentric_syndrome_word(a):
    # H_i = (1,x_i,x_i^2,x_i^3)/Z_D'(x_i). This integer row has syndrome v(a).
    return tuple(
        prod(a - DOMAIN[j] for j in range(4) if j != i)
        * prod(DOMAIN[i] - DOMAIN[j] for j in range(4, 8))
        if i < 4
        else 0
        for i in range(8)
    )


def list_lower_certificate(triples, normals):
    family = ((0, 1, 2), (3, 4, 5), (0, 6, 7))
    rows = [normals[T] for T in family]
    syndrome = tuple(
        (-1) ** j * det([row[:j] + row[j + 1 :] for row in rows]) for j in range(4)
    )
    require(any(syndrome), "nonzero list syndrome")
    errors = []
    for T in family:
        vandermonde = [[DOMAIN[i] ** j for i in T] for j in range(3)]
        denominator = det(vandermonde)
        coeff = []
        for col in range(3):
            replacement = [row[:] for row in vandermonde]
            for j in range(3):
                replacement[j][col] = syndrome[j]
            coeff.append(Fraction(det(replacement), denominator))
        require(all(coeff), "full triple error support")
        require(
            all(
                sum(coeff[pos] * DOMAIN[i] ** j for pos, i in enumerate(T))
                == syndrome[j]
                for j in range(4)
            ),
            "equal exact syndromes",
        )
        errors.append((T, coeff))
    integers = [abs(c.numerator) for _, cs in errors for c in cs]
    integers += [c.denominator for _, cs in errors for c in cs]
    require(max(integers) < CHAR_BOUND, "lower-list characteristic bound")
    print(
        "Integer list lower certificate: syndrome",
        syndrome,
        "on supports",
        family,
        "; largest numerator/denominator",
        max(integers),
    )
    return errors


def pair_test(triples, normals):
    """Test whether a secant can meet the common line of two disjoint triple planes."""
    values = []
    for T, U in combinations(triples, 2):
        if set(T) & set(U):
            continue
        x, y = (DOMAIN[i] for i in range(8) if i not in T and i not in U)
        rows = [[peval(normals[V], z) for z in (x, y)] for V in (T, U)]
        values.append(det(rows))
    require(len(values) == 280, "pair with two unordered triples")
    require(max(map(abs, values)) == CHAR_BOUND - 1, "sharp determinant bound")
    require(all(0 < abs(x) < CHAR_BOUND for x in values), "two-error separation")
    print(
        "Two-error determinants",
        len(values),
        "max absolute value",
        max(map(abs, values)),
    )


def line_integer_certificate(triples):
    ratios = [
        (prod(2 - DOMAIN[i] for i in T), prod(5 - DOMAIN[i] for i in T))
        for T in triples
    ]
    require(all(a * b != 0 for a, b in ratios), "nonzero line endpoints")
    cross = [a * d - b * c for (a, b), (c, d) in combinations(ratios, 2)]
    require(all(cross), "distinct rational scalar labels")
    maximum = max(map(abs, cross))
    require(
        maximum < CHAR_BOUND
        and max(abs(x) for pair in ratios for x in pair) < CHAR_BOUND,
        "line-label characteristic bound",
    )
    print(
        "Integer line certificate: 56 labels, 1540 nonzero separation determinants;",
        "largest",
        maximum,
    )
    return ratios


def check_field(p, triples, ratios, lower_errors):
    u, v = barycentric_syndrome_word(2), barycentric_syndrome_word(5)
    u, v = tuple(x % p for x in u), tuple(x % p for x in v)
    derivative = [prod(x - y for y in DOMAIN if y != x) % p for x in DOMAIN]
    for row, a in ((u, 2), (v, 5)):
        require(
            all(
                sum(
                    row[i] * pow(derivative[i], -1, p) * pow(x, j, p)
                    for i, x in enumerate(DOMAIN)
                )
                % p
                == pow(a, j, p)
                for j in range(4)
            ),
            "actual RS syndrome normalization",
        )
    labels = [(-a * pow(b % p, -1, p)) % p for a, b in ratios]
    require(len(set(labels)) == 56, "finite-field label separation")
    witnesses = {}
    for T, z in zip(triples, labels):
        word = tuple((a + z * b) % p for a, b in zip(u, v))
        found = near_words(word, p)
        S = tuple(i for i in range(8) if i not in T)
        require(
            len(found) == 1 and next(iter(found.values())) == S, "singleton folded list"
        )
        for row in (u, v):
            f = interpolate(
                tuple(DOMAIN[i] for i in S[:4]), tuple(row[i] for i in S[:4]), p
            )
            require(
                any(peval(f, DOMAIN[i], p) != row[i] for i in S),
                "nonjoint exact support",
            )
        witnesses[S] = (z, next(iter(found)))
    # All 70 maximal joint supports are precisely the four-subsets.
    # Their 280 core-extension incidences cover each bad scalar exactly five times.
    incidence = {S: 0 for S in witnesses}
    for A in combinations(range(8), 4):
        heads = [
            interpolate(tuple(DOMAIN[i] for i in A), tuple(row[i] for i in A), p)
            for row in (u, v)
        ]
        joint = tuple(
            i
            for i, x in enumerate(DOMAIN)
            if all(peval(f, x, p) == row[i] for f, row in zip(heads, (u, v)))
        )
        require(joint == A, "maximal joint core")
        for i in range(8):
            if i in A:
                continue
            S = tuple(sorted((*A, i)))
            z, f = witnesses[S]
            require(
                tuple((a + z * b) % p for a, b in zip(*heads)) == f,
                "core explains projected witness",
            )
            incidence[S] += 1
    require(set(incidence.values()) == {5}, "core-extension multiplicities")
    # Affine planes in the binary indexing cube form a Steiner quadruple system.
    # Their complements give a disjoint 14-head cover of the 56 witnesses.
    cover = [A for A in combinations(range(8), 4) if A[0] ^ A[1] ^ A[2] ^ A[3] == 0]
    require(
        len(cover) == 14
        and all(sum(set(A) <= set(S) for A in cover) == 1 for S in witnesses),
        "optimal 14-head cover",
    )
    if 1 not in labels:
        require(
            not near_words(tuple((u[i] + v[i]) % p for i in range(8)), p),
            "ordinary non-hit scalar",
        )
    T, coeff = lower_errors[0]
    center = [0] * 8
    for i, c in zip(T, coeff):
        center[i] = derivative[i] * c.numerator * pow(c.denominator, -1, p) % p
    require(len(near_words(center, p)) == 3, "attained global list maximum")
    print(
        "Field",
        p,
        ": L(3)=3; M(3)=56; 56 singleton observations;",
        "70 maximal size-4 cores; 280 incidences; optimal head cover 14.",
    )


def general_parameters():
    # BGM Theorem 1.6, with L=n-k-1; plus the transversal-line union bound.
    for n in (8, 16, 22):
        k = n // 2
        r = n - k
        H = comb(n, k + 1)
        c = 2 * (r - 1) * n * n * sum(comb(n, j) for j in range(r + 1)) ** r
        line = H + 2 * comb(H, 2)
        require(BLS > max(c, line, comb(r, 2)), "BLS generic-domain existence")
        print(
            "BLS generic-domain existence:",
            (n, k),
            "L <=",
            r - 1,
            "M =",
            H,
            "BGM constant =",
            c,
            "line bound =",
            line,
        )
    # Simple bounds are used at production length, not billion-entry binomial sums.
    n = 2**30
    r = n // 2
    # c <= 2(r-1)n^2 * 2^(nr) < 2^(nr+91).
    exponent = n * r + 91
    require(exponent > 256, "generic-field estimate is outside sponsor regime")
    print(
        "Production n=2^30 generic counterexample sufficient field bound: q > 2^",
        exponent,
        "; not a BLS-length certificate.",
        sep="",
    )
    print("BLS 128-bit budget =", BLS // 2**128)
    t = 722350000  # A fixed test of the intersection obstruction.
    require(t * t < n * (n // 2 - 1), "pair-intersection threshold below dimension")
    print("At 722350000 production hits, t^2-n(k-1) =", t * t - n * (n // 2 - 1))


def certified_budget_prime():
    p = 21 * 2**128 + 1
    require(pow(5, (p - 1) // 2, p) == p - 1, "Proth certificate")
    require(p < (2**128 + 1) ** 2, "prime-factor size contradiction")
    # Every prime divisor l has 2^128 | l-1 by the order of 5. Two such
    # divisors (counted with multiplicity) would have product greater than p.
    require(p // 2**128 == 21 and 3 <= 21 < 56, "128-bit profile separation")
    print("Certified prime:", p, "= 21*2^128+1; witness 5; budget 21.")
    return p


def main():
    require(
        det([[1, 2], [3, 4]]) == -2 and det([[0, 1], [2, 3]]) == -2,
        "determinant controls",
    )
    triples, normals = list_upper_certificate()
    pair_test(triples, normals)
    errors = list_lower_certificate(triples, normals)
    ratios = line_integer_certificate(triples)
    print("All certificate entries have absolute value at most", CHAR_BOUND - 1)
    print(
        "Received integer rows:",
        barycentric_syndrome_word(2),
        barycentric_syndrome_word(5),
    )
    for p in (2**61 - 1, 2**127 - 1, BLS, certified_budget_prime()):
        check_field(p, triples, ratios, errors)
    general_parameters()
    print("All exact certificates passed. No production threshold is claimed.")


if __name__ == "__main__":
    main()
