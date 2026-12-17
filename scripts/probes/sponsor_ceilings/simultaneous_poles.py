#!/usr/bin/env python3
"""Check the half-rate simultaneous-locator counts with standard-library Python.

See docs/research/proximity-gap/simultaneous-pole-lists.md for the general proof.
The finite-field checks below use no discrete logarithms or random samples.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: simultaneous_poles.py")


from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def profile(depth):
    """Unrestricted counts F_d(v), for 0 <= v <= 2d."""
    row = [1]
    for _ in range(depth):
        sq = [0, 0] + [a * a for a in row] + [0, 0]
        row = [a + 4 * b + c for a, b, c in zip(sq, sq[1:], sq[2:])]
    return row


def sizes(depth):
    """Count by (path sum, half the number of selected points)."""
    table = {0: Counter({0: 1})}
    for _ in range(depth):
        nxt = defaultdict(Counter)
        for v, counts in table.items():
            for i, a in counts.items():
                for j, b in counts.items():
                    for e, w in enumerate((1, 4, 1)):
                        nxt[v + e][i + j + e] += w * a * b
        table = nxt
    check([sum(table[v].values()) for v in range(2 * depth + 1)] == profile(depth),
          "size refinement")
    return table


def reserved(order):
    """Exact largest product class on the Al Kindi quotient with 1 excluded."""
    size = order // 2 + 1
    rows = [[0] * order for _ in range(size + 1)]
    rows[0][0] = 1
    for a in range(1, order):
        for j in range(min(a, size), 0, -1):
            for residue in range(order):
                rows[j][residue] += rows[j - 1][(residue - a) % order]
    return max(rows[-1])


def check_concentration():
    """Small controls for the uniform multiplicity and variance estimates."""
    bins = defaultdict(Counter)
    w = 1, 2, 1
    for a, b, c, d, e, f in product(range(3), repeat=6):
        mask = a - b, c - d, e - f, b + d, b + f
        bins[mask][a + b + c + d + e + f] += w[a] * w[b] * w[c] * w[d] * w[e] * w[f]
    check(bins.pop((0, 0, 0, 2, 2)) == {4: 1, 6: 64, 8: 1}, "central polynomial")
    check(max(sum(row.values()) for row in bins.values()) == 34, "other populations")
    check(6**4 * 66 * 36**3 < 256**4, "sparse central blocks")
    check(8 * 5**8 < 8**8, "sparse singleton blocks")
    for d in range(1, 7):
        table = sizes(d)
        central = sum(table[d].values())
        baseline = 2**d - 1
        for v, row in table.items():
            f = sum(row.values())
            first = sum((j - baseline) * n for j, n in row.items())
            second = sum((j - baseline)**2 * n for j, n in row.items())
            if abs(v - d) == 1:
                check(5 * f <= 2 * central, "first flank")
            if abs(v - d) >= 2:
                check(20 * f <= central, "other flanks")
            check(abs(first) <= 6 * central, "first moment")
            check(second <= 546 * baseline * f + 1000 * (v != d) * central,
                  "second moment")
    print("Depth-two cardinality polynomials and moment controls passed")


def norm_signature(roots, s, depth):
    """Formal exponents of the primitive chords at both anchors."""
    return tuple(
        sum(((sign * j * 2**t + a) % s in roots)
            for sign in (1, -1) for t in range(depth + 1))
        for a in (0, s // 2) for j in range(1, s // 2, 2)
    )


def check_norm_max(depth):
    s = 4 << depth
    sites = set(range(s)) - {0, s // 2}
    histogram = Counter(
        norm_signature(set(u), s, depth)
        for r in range(s - 1) for u in combinations(sites, r)
    )
    row = profile(depth)
    check(max(histogram.values()) == 2 * (row[depth] + row[depth - 1]),
          "formal pair-signature maximum")
    print(f"s={s} checked {sum(histogram.values())} subsets, "
          f"largest norm fibre {max(histogram.values())}")


def locator(roots, p):
    """Ascending coefficients of the monic vanishing polynomial."""
    out = [1]
    for z in roots:
        out = [(a - z * b) % p for a, b in zip([0] + out, out + [0])]
    return out


def evaluate(coeffs, x, p):
    v = 0
    for a in reversed(coeffs):
        v = (v * x + a) % p
    return v


def check_lift(p):
    """All central masks at depth three and one whole selected list at n=64."""
    s, h, d = 32, 2, 3
    n = s * h
    base = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
    g = pow(base, (p - 1) // n, p)
    check(pow(g, n // 2, p) == p - 1, "generator")
    u = pow(g, h, p)
    i = pow(u, s // 4, p)

    @lru_cache(None)
    def masks(depth, j, path):
        if not 0 <= path <= 2 * depth:
            return ()
        if depth == 0:
            return (((), 1, 1),)
        z = pow(u, j, p)
        inv = pow(z, -1, p)
        choices = (
            ((), 1, 1), ((z, -z), 1, 1),
            ((inv, -inv), -inv * inv, 1),
            ((z, -inv), inv, -1), ((inv, -z), -inv, -1),
            ((z, -z, inv, -inv), -inv * inv, 1),
        )
        out = []
        for local, lam, sign in choices:
            child = path - len(local) // 2
            for left, l, a in masks(depth - 1, j // 2, child):
                for right, r, b in masks(depth - 1, j // 2 + s // 4, child):
                    out.append((local + left + right, lam * l * r % p, sign * a * b))
        return tuple(out)

    buckets = defaultdict(list)
    for v in (d, d + 1):
        population = masks(d, s // 8, v)
        seen = set()
        for roots, lam, sign in population:
            key = frozenset(x % p for x in roots)
            check(len(key) == len(roots) and key not in seen, "distinct subsets")
            seen.add(key)
            poly = locator(key, p)
            check(pow(lam, s, p) == 1, "phase")
            check(poly[0] == lam**2 * pow(-i, v, p) % p, "constant")
            check(evaluate(poly, 1, p) == lam * pow(1 - i, v, p) % p, "+1 anchor")
            check(evaluate(poly, -1, p) == sign * lam * pow(1 - i, v, p) % p, "-1 anchor")
            if v == d + 1 and len(roots) == s // 2:
                buckets[lam, sign].append(locator(roots + (i,), p))
        check(len(seen) == profile(d)[v], "enumerated tree")
    check(sum(map(len, buckets.values())) == sizes(d)[d + 1][s // 4] == 4098,
          "fixed-size tree")
    selected = max(buckets.values(), key=len)
    reference = selected[0]
    a = pow(g, 3 * s // 4, p)
    grid = [pow(g, j, p) for j in range(n)]
    center = []
    for x in grid:
        y = pow(x, h, p)
        center.append(0 if y in (1, p - 1) else
                      (x - a) * evaluate(reference, y, p) * pow(y, -1, p) % p)
    words = set()
    for poly in selected:
        diff = [(r - t) % p for r, t in zip(reference, poly)]
        check(diff[0] == diff[-1] == 0, "division and leading cancellation")
        q = diff[1:-1]
        check((len(q) - 1) * h + h - 1 < n // 2, "degree")
        word = tuple((x - a) * evaluate(q, x**h, p) % p for x in grid)
        check(sum(v == w for v, w in zip(word, center)) == n // 2 + 4 * h - 1,
              "agreement")
        words.add(word)
    check(len(words) == len(selected) and len(words) * 2 * s >= 4098, "list population")
    print(f"p={p} checked both depth-three path sums, {len(words)} words at 39/64")


def main():
    check([profile(d)[d] for d in range(5)] == [1, 4, 66, 18224, 1399428402],
          "small central populations")
    check_concentration()
    for d in (1, 2):
        check_norm_max(d)
    p = 4753 * 2**232 + 1
    check(4753 < 2**232 and pow(3, (p - 1) // 2, p) == p - 1, "Proth witness")
    for prime in (193, 257, p):
        check_lift(prime)
    count = sizes(6)[6][64]
    check(count == 50251813285194757064044684985929247802, "order-256 count")
    guaranteed = (count + 511) // 512
    budget = p // 2**128
    old = reserved(128)
    check(old < budget < guaranteed, "comparison")
    print(f"R(128)={old}, B={budget}, 256 lower bound={guaranteed}")
    print(f"Failure by {124 * 2**22 + 1} errors at length 2^30")
    bits = profile(19)[19].bit_length()
    check(bits == 1063804, "entropy constant")
    check(20290470 * 2**19 < (bits + 1) * 10**7 and
          (bits + 3) * 10**7 < 20290509 * 2**19, "rational bounds")
    print("2.0290470 < c < 2.0290509")


if __name__ == "__main__":
    main()
