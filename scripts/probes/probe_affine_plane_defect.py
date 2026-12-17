#!/usr/bin/env python3
"""Exact 32-site certificates for affine-plane-defect.md and affine-four-core-defect.md."""

import argparse
from collections import Counter
from itertools import combinations
from math import comb, gcd, isqrt
from random import Random


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def integer_bound(n, slack=(34, 27)):
    records = []
    for lines in range(comb(n, 2) // 3 + 1):
        a, b = divmod(3 * lines, n)
        edges = (n - b) * comb(a, 2) + b * comb(a + 1, 2)
        # 3 R + 4 E <= 3 (n-3) L; T <= C(n,3)-L.
        cap = (3 * (n - 3) * lines - 4 * edges) // 3
        if cap < 0:
            continue  # Such a line population cannot exist.
        num, den = slack
        upper = (den * (comb(n, 3) - lines + cap) - num * edges) // (4 * den)
        records.append((upper, lines, edges, cap))
    return max(x[0] for x in records), records


def rank_plane(points, triple, p):
    i, j, k = triple
    a = tuple((points[j][d] - points[i][d]) % p for d in range(3))
    b = tuple((points[k][d] - points[i][d]) % p for d in range(3))
    v = (
        (a[1] * b[2] - a[2] * b[1]) % p,
        (a[2] * b[0] - a[0] * b[2]) % p,
        (a[0] * b[1] - a[1] * b[0]) % p,
    )
    if v == (0, 0, 0):
        return None
    scale = pow(next(x for x in v if x), -1, p)
    v = tuple(x * scale % p for x in v)
    return v + (sum(v[d] * points[i][d] for d in range(3)) % p,)


def line_support(points, i, j, p):
    # All controls have different x coordinates.
    dx = pow((points[j][0] - points[i][0]) % p, -1, p)
    slope = tuple((points[j][d] - points[i][d]) * dx % p for d in (1, 2))
    return frozenset(
        k
        for k, x in enumerate(points)
        if all(
            (x[d] - points[i][d] - (x[0] - points[i][0]) * slope[d - 1]) % p == 0
            for d in (1, 2)
        )
    )


def geometry_control(name, points, p):
    n = len(points)
    require(n == 32 and len({x[0] for x in points}) == n, "noninjective control")
    lines = set(line_support(points, i, j, p) for i, j in combinations(range(n), 2))
    triples = [line for line in lines if len(line) == 3]
    planes = {}
    for t in combinations(range(n), 3):
        eq = rank_plane(points, t, p)
        if eq is not None and eq not in planes:
            v, rhs = eq[:3], eq[3]
            planes[eq] = frozenset(
                i
                for i, x in enumerate(points)
                if sum(v[d] * x[d] for d in range(3)) % p == rhs
            )
    rich = [s for s in planes.values() if len(s) >= 4]
    three_inc = Counter(i for line in triples for i in line)
    E = sum(comb(three_inc[i], 2) for i in range(n))
    E_direct = sum(bool(a & b) for a, b in combinations(triples, 2))
    require(E == E_direct, name + ": edge identity")
    R = sum(len(s) == 4 and any(line <= s for line in triples) for s in rich)
    T = comb(n, 3) - sum(comb(len(line), 3) for line in lines)
    require(4 * len(rich) <= T + R, name + ": triple charge")
    require(
        27 * (4 * len(rich) - T - R) + 34 * E <= 0,
        name + ": strengthened triple charge",
    )
    require(
        3 * R + 4 * E <= 3 * (n - 3) * len(triples),
        name + ": collapsed-direction charge",
    )
    for line in triples:
        incident = [s for s in planes.values() if line <= s]
        # Every exterior point defines precisely one plane through this line.
        require(
            sum(len(s) - 3 for s in incident) == n - 3, name + ": exterior partition"
        )
        deg = sum(bool(line & other) for other in triples if other != line)
        r = sum(len(s) == 4 for s in incident)
        require(3 * r + 2 * deg <= 3 * (n - 3), name + ": local direction collapse")
        for s in incident:
            h = len(s) - 3
            neighbors = sum(
                other != line and bool(other & line) and other <= s for other in triples
            )
            require(2 * neighbors <= 3 * h, name + ": three matching bound")
    four_lines = [line for line in lines if len(line) == 4]
    four_E = sum(bool(a & b) for a, b in combinations(four_lines, 2))
    four_R = sum(len(s) == 5 and any(line <= s for line in four_lines) for s in rich)
    five_rich = [s for s in rich if len(s) >= 5]
    require(
        2 * four_R + 3 * four_E <= 56 * len(four_lines),
        name + ": four-core direction collapse",
    )
    require(
        39 * (8 * len(five_rich) - T - 2 * four_R) + 113 * four_E <= 0,
        name + ": five-rich charge",
    )
    require(len(five_rich) <= 705, name + ": five-rich cap")
    pencil_control(points, four_lines, five_rich, lines, name)
    local_edges = 0
    for support in rich:
        local_lines = [line for line in lines if line <= support]
        local_three = [line for line in local_lines if len(line) == 3]
        local_E = sum(bool(a & b) for a, b in combinations(local_three, 2))
        local_T = comb(len(support), 3) - sum(
            comb(len(line), 3) for line in local_lines
        )
        if len(support) >= 7:
            local_four = [line for line in local_lines if len(line) == 4]
            E4 = sum(bool(a & b) for a, b in combinations(local_four, 2))
            require(39 * (local_T - 8) >= 113 * E4, name + ": local four-core surplus")
        if len(support) >= 5:
            require(27 * (local_T - 4) >= 34 * local_E, name + ": local surplus")
        local_edges += local_E
    require(local_edges == E, name + ": edge-plane partition")
    require(len(rich) <= integer_bound(n)[0], name + ": final geometric cap")
    print(
        name,
        "line sizes",
        dict(sorted(Counter(map(len, lines)).items())),
        "three-lines",
        len(triples),
        "edges",
        E,
        "four-rich planes",
        len(rich),
        "R",
        R,
    )


def prime_check(p):
    require(p >= 2 and all(p % d for d in range(2, isqrt(p) + 1)), "prime check failed")


def full_circuit_witness(p=998244353, base=3):
    if p == 998244353:
        prime_check(p)
    else:
        two_power_prime_certificate(p, base, 80)
    require(p > comb(comb(32, 3), 2), "field below generic existence bound")
    b = pow(base, (p - 1) // 32, p)
    require(pow(b, 32, p) == 1 and pow(b, 16, p) != 1, "not an order-32 root")
    xs = [pow(b, j, p) for j in range(32)]
    rng = Random(2026121708)
    for attempt in range(100):
        u = [rng.randrange(p) for _ in xs]
        v = [rng.randrange(p) for _ in xs]
        labels = set()
        good = True
        for i, j, k in combinations(range(32), 3):

            def determinant(row):
                return (
                    (xs[j] - xs[i]) * (row[k] - row[i])
                    - (xs[k] - xs[i]) * (row[j] - row[i])
                ) % p

            du, dv = determinant(u), determinant(v)
            if not dv:
                good = False
                break
            z = -du * pow(dv, -1, p) % p
            if z in labels:
                good = False
                break
            labels.add(z)
            # Independent affine interpolation checks the literal fold and nonjointness.
            inv = pow((xs[j] - xs[i]) % p, -1, p)
            fold = [(u[a] + z * v[a]) % p for a in (i, j, k)]
            slope = (fold[1] - fold[0]) * inv % p
            require(
                (fold[2] - fold[0] - slope * (xs[k] - xs[i])) % p == 0, "fold fails"
            )
            vslope = (v[j] - v[i]) * inv % p
            require((v[k] - v[i] - vslope * (xs[k] - xs[i])) % p != 0, "joint witness")
        if good:
            require(len(labels) == 4960, "wrong full circuit count")
            print(
                "all-circuit witness: prime",
                p,
                "generator",
                b,
                "seed 2026121708, attempt",
                attempt,
                "distinct finite labels",
                len(labels),
            )
            return
    raise ArithmeticError("bounded witness search failed")


def local_slack_certificate():
    # T >= 4E/3 handles E >= 54. At x >= 14 and E <= 53,
    # the circuit-density floor T >= C(x-1,2) handles everything.
    require(27 * (4 * 54 - 12) >= 3 * 34 * 54, "large-edge algebra")
    require(27 * (comb(13, 2) - 4) >= 34 * 53, "large-support algebra")
    rows = []
    for x in range(5, 14):
        m = (x - 1) // 2
        L = x * m // 3
        if x == 5:
            L = 2  # Three linear triples have union at least six.
        if x == 7:
            L = 6  # Fano is impossible in odd characteristic.
        T = comb(x, 3) - L
        E = min(comb(L, 2), 3 * L * (m - 1) // 2)
        require(27 * (T - 4) >= 34 * E, "small maximum-three state")
        rows.append((x, L, T, E))
    count = 0
    for x in range(5, 14):
        for D in range(4, x):
            r = x - D
            D2 = min(D, r + 1)
            T = comb(x, 3) - comb(D, 3) - D2 * comb(r, 2) // 3
            E = D * comb(r // 2, 2) + r * comb(min((x - 1) // 2, r - 1), 2)
            require(
                27 * (T - 4) >= 34 * E, "small large-core state " + str((x, D, T, E))
            )
            count += 1
    print(
        "local surplus certificate: nine maximum-three states",
        rows,
        "and",
        count,
        "large-core states",
    )
    # Projective Fano negative control and affine Hesse equality control.
    for p, points, target in [
        (
            2,
            [
                (a, b, c)
                for a in range(2)
                for b in range(2)
                for c in range(2)
                if (a, b, c) != (0, 0, 0)
            ],
            (28, 21),
        ),
        (3, [(a, b, 1) for a in range(3) for b in range(3)], (72, 54)),
    ]:

        def det(a, b, c):
            return (
                a[0] * (b[1] * c[2] - b[2] * c[1])
                - a[1] * (b[0] * c[2] - b[2] * c[0])
                + a[2] * (b[0] * c[1] - b[1] * c[0])
            ) % p

        ls = {
            frozenset(
                k
                for k in range(len(points))
                if det(points[i], points[j], points[k]) == 0
            )
            for i, j in combinations(range(len(points)), 2)
        }
        ts = [line for line in ls if len(line) == 3]
        T = comb(len(points), 3) - sum(comb(len(line), 3) for line in ls)
        E = sum(bool(a & b) for a, b in combinations(ts, 2))
        require((T, E) == target, "projective control counts")
        if p == 2:
            require(
                27 * (T - 4) < 34 * E and 7 * (T - 4) == 8 * E,
                "characteristic-two negative control",
            )
        else:
            require(27 * (T - 4) == 34 * E, "Hesse sharpness control")
        print("local field control", p, "triples", T, "edges", E)


def balanced_pairs(w, total):
    a, b = divmod(total, w)
    return (w - b) * comb(a, 2) + b * comb(a + 1, 2)


def pencil_certificate():
    # Check every admissible union size, retaining unrealizable profiles.
    failures = set()
    states = 0
    for x in range(7, 33):
        for D in range(4, x):
            r = x - D
            if D == 4:
                upper = x * ((x - 1) // 3) // 4
            else:
                upper = (D * (r // 3) + r * min((x - 1) // 3, (r - 1) // 2)) // 4
            for l_count in range(2, upper + 1):
                if D == 4:
                    T = comb(x, 3) - comb(x, 2) // 3 - 2 * l_count
                else:
                    T = comb(x, 3) - comb(D, 3) - min(D, r + 1) * comb(r, 2) // 3
                for w in range(7, min(4 * l_count, x) + 1):
                    if 4 * l_count > w * ((w - 1) // 3):
                        continue
                    if balanced_pairs(w, 4 * l_count) > comb(l_count, 2):
                        continue
                    states += 1
                    if T - 8 + 2 * l_count * (x - 4) < 13 * (4 * l_count - w):
                        failures.add((x, D, l_count, w))
    require(failures == {(13, 4, 12, 13), (13, 4, 13, 13)}, "pencil exceptions")
    require(balanced_pairs(13, 48) == comb(12, 2), "twelve-line equality")
    # In the 12-line case every line meets the 11 others, hence has
    # exactly one degree-three site and three degree-four sites.
    require(
        [j for j in range(5) if 2 * j + 3 * (4 - j) == 11] == [1], "pencil structure"
    )
    # A smooth coset in characteristic three needs 8 | extension degree.
    require([j for j in range(1, 9) if pow(3, j, 32) == 1] == [8], "order of three")
    require(3**80 < 672 * 2**128 < 1128 * 2**128 < 3**88, "field-size exclusion")
    require((comb(32, 3) + 13 * 32) // 8 == 672, "pencil cap")
    require(comb(32, 2) <= 672 and 672 * 2**128 > 1271288, "list and field bounds")
    print(
        "pencil certificate:", states, "states; two excluded profiles", sorted(failures)
    )


def pencil_control(points, four_lines, rich, lines, name):
    # Direct geometry test over the small odd primes used in the seven controls.
    total_excess = 0
    cost = 0
    for s in rich:
        cores = [k for k in four_lines if k <= s]
        deg = Counter(i for k in cores for i in k)
        excess = sum(v - 1 for v in deg.values())
        require(excess == 4 * len(cores) - len(deg), name + ": union identity")
        total_excess += excess
        charge = len(cores) * (len(s) - 4) if len(s) >= 6 else 0
        cost += charge
        special = int(len(s) == 5 and bool(cores))
        triples = comb(len(s), 3) - sum(comb(len(k), 3) for k in lines if k <= s)
        require(
            8 + 13 * excess <= triples + 2 * special + 2 * charge,
            name + ": pencil price",
        )
    exceptional = sum(len(s) == 5 and any(k <= s for k in four_lines) for s in rich)
    require(cost + exceptional == 28 * len(four_lines), name + ": exact exterior usage")
    require(
        4 * len(four_lines) <= len(points) + total_excess, name + ": pencil covering"
    )
    require(len(rich) <= 672, name + ": five-agreement cap")


def five_hit_certificate():
    require(39 * (3 * 78 - 8) == 113 * 78, "large four-core edge threshold")
    require(39 * (comb(23, 2) - 8) >= 113 * 77, "large four-core support threshold")
    small_count = large_count = 0
    for x in range(7, 24):
        m = (x - 1) // 3
        L = x * m // 4
        if x in (7, 8):
            L = min(L, 2)
        T = comb(x, 3) - comb(x, 2) // 3 - 2 * L
        E = min(comb(L, 2), 2 * L * (m - 1))
        require(39 * (T - 8) >= 113 * E, "maximum-four local state")
        small_count += 1
        for D in range(5, x):
            r = x - D
            T = comb(x, 3) - comb(D, 3) - min(D, r + 1) * comb(r, 2) // 3
            E = D * comb(r // 3, 2) + r * comb(min((x - 1) // 3, (r - 1) // 2), 2)
            require(39 * (T - 8) >= 113 * E, "large-core four-line state")
            large_count += 1
    records = []
    for L in range(comb(32, 2) // 6 + 1):
        a, b = divmod(4 * L, 32)
        E = (32 - b) * comb(a, 2) + b * comb(a + 1, 2)
        R = (56 * L - 3 * E) // 2
        if R >= 0:
            records.append(((39 * (4960 - 4 * L + 2 * R) - 113 * E) // 312, L, E, R))
    top = max(row[0] for row in records)
    require(
        top == 705 and [row[1] for row in records if row[0] == top] == [24],
        "five-hit bound",
    )
    print(
        "five-hit certificate:",
        small_count,
        "maximum-four states,",
        large_count,
        "large-core states,",
        len(records),
        "global populations; cap 705 at L=24",
    )
    # PG(2,3) attains the local surplus coefficient 113/39.
    points = []
    for a in range(3):
        for b in range(3):
            for c in range(3):
                v = (a, b, c)
                if any(v) and next(t for t in v if t) == 1:
                    points.append(v)

    def det(a, b, c):
        return (
            a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0])
        ) % 3

    lines = {
        frozenset(
            k for k in range(len(points)) if det(points[i], points[j], points[k]) == 0
        )
        for i, j in combinations(range(len(points)), 2)
    }
    E = sum(bool(a & b) for a, b in combinations(lines, 2))
    T = comb(len(points), 3) - sum(comb(len(line), 3) for line in lines)
    require(
        len(points) == 13
        and len(lines) == 13
        and all(len(line) == 4 for line in lines),
        "PG(2,3) lines",
    )
    require((T, E) == (234, 78) and 39 * (T - 8) == 113 * E, "PG(2,3) surplus equality")
    print("PG(2,3) equality control: 13 points, 13 four-lines, T=234, E=78")


def four_hit_product_witness(p=998244353, base=3):
    if p != 998244353:
        two_power_prime_certificate(p, base, 80)
    z = pow(base, (p - 1) // 32, p)
    xs = [pow(z, j, p) for j in range(32)]
    hist = Counter(sum(S) % 32 for S in combinations(range(32), 4))
    require(hist[2] == 1128 and max(hist.values()) == 1128, "four-product census")
    words = []
    for S in combinations(range(32), 4):
        if sum(S) % 32 != 2:
            continue
        poly = [1]
        for i in S:
            root = xs[i]
            nxt = [0] * (len(poly) + 1)
            for j, c in enumerate(poly):
                nxt[j] = (nxt[j] - root * c) % p
                nxt[j + 1] = (nxt[j + 1] + c) % p
            poly = nxt
        require(poly[0] == xs[2] and poly[4] == 1, "common locator constant")
        f = tuple(-poly[j] % p for j in range(1, 4))
        words.append((S, f))

    def ev(f, b):
        return (f[0] + b * (f[1] + b * f[2])) % p

    anchor = None
    for b in range(2, 102):
        if b not in xs and len({ev(f, b) for _, f in words}) == 1128:
            anchor = b
            break
    require(anchor is not None, "bounded anchor search failed")
    b = anchor
    v = [pow((x - b) % p, -1, p) for x in xs]
    u = [(pow(x, 4, p) + xs[2]) * pow(x, -1, p) * vv % p for x, vv in zip(xs, v)]
    labels = set()
    for S, f in words:
        label = -ev(f, b) % p
        labels.add(label)
        # The divided difference of f is f[1]+f[2]*(X+b).
        for i in S:
            decoder = (f[1] + f[2] * (xs[i] + b)) % p
            require((u[i] + label * v[i]) % p == decoder, "four-hit fold")
        i, j, k = S[:3]
        slope = (v[j] - v[i]) * pow((xs[j] - xs[i]) % p, -1, p) % p
        require(
            (v[k] - v[i] - slope * (xs[k] - xs[i])) % p != 0, "four-hit nonjointness"
        )
    require(len(labels) == 1128, "product-label collisions")
    require(32 + 2 * comb(1128, 2) == 1271288, "uniform anchor field condition")
    print("four-hit product witness: 1128 finite labels; field", p, "anchor", b)


def two_power_prime_certificate(p, a, power):
    factor = 1 << power
    require(
        p > 2 and (p - 1) % factor == 0 and factor * factor > p,
        "prime-certificate size",
    )
    require(pow(a, p - 1, p) == 1, "prime-certificate full power")
    require(gcd(pow(a, (p - 1) // 2, p) - 1, p) == 1, "prime-certificate half power")
    # For every prime divisor ell of p, ord_ell(a) has the full two-part
    # of p-1, hence ell >= factor+1 > sqrt(p). Thus p is prime.
    z = pow(a, (p - 1) // 32, p)
    require(pow(z, 32, p) == 1 and pow(z, 16, p) == p - 1, "certificate subgroup order")
    return z


def literal_fields():
    entries = [
        (672, 63, 17, 228669750570870723609714371915786244587521),
        (705, 3, 7, 239899068679261620368456557083284113195009),
        (1413, 25, 3, 480818984459286079096893810666817850441729),
    ]
    for B, j, a, p in entries:
        require(p == (B * 2**48 + j) * 2**80 + 1, "literal field mismatch")
        require(p // 2**128 == B and p < 2**256, "literal field budget")
        z = two_power_prime_certificate(p, a, 80)
        print("certified field budget", B, "prime", p, "order-32 root", z)
    four_hit_product_witness(entries[0][3], entries[0][2])
    four_hit_product_witness(entries[1][3], entries[1][2])
    full_circuit_witness(entries[2][3], entries[2][2])


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    bound, records = integer_bound(32)
    require(bound == 1413, "wrong upper endpoint")
    extremal = [L for value, L, _, _ in records if value == bound]
    require(extremal == [42, 43, 44], "wrong maximizing line populations")
    old = 29 * comb(32, 3) // (comb(4, 3) + 28 * comb(3, 2))
    require(old == 1634 and old - bound == 221, "old/new interval comparison")
    # Convexity is checked independently by the one-unit balancing identity.
    for a in range(17):
        for b in range(a + 2, 17):
            require(
                comb(a, 2) + comb(b, 2) - comb(a + 1, 2) - comb(b - 1, 2) == b - a - 1,
                "degree balancing failed",
            )
    # All local matching capacities, including odd and even exterior populations.
    for s in range(30):
        require(2 * min(comb(s, 2), 3 * (s // 2)) <= 3 * s, "matching capacity")
    print(
        "integer certificate:",
        len(records),
        "feasible line populations; cap",
        bound,
        "maximizers",
        extremal,
        "; new budgets 1413..1633",
    )
    require(integer_bound(32, (8, 7))[0] == 1419, "characteristic-free bound")
    pre, candidates = integer_bound(32, (0, 1))
    require(
        pre == 1538
        and [L for v, L, _, _ in candidates if v == pre] == list(range(74, 87)),
        "pre-surplus bound",
    )
    require(len(records) == len(candidates) == 166, "line range")
    local_slack_certificate()
    five_hit_certificate()
    pencil_certificate()
    four_hit_product_witness()
    p = 65537
    rng = Random(8032)
    controls = [
        ("generic", [(i, rng.randrange(p), rng.randrange(p)) for i in range(32)])
    ]
    for sizes in [
        (6, 5, 4, 3, 3, 3, 3, 3, 2),
        (3,) * 10 + (2,),
        (8, 8, 8, 8),
        (16, 8, 4, 3, 1),
    ]:
        pts = []
        for block, size in enumerate(sizes):
            a, b, c, d = [rng.randrange(p) for _ in range(4)]
            for _ in range(size):
                x = len(pts)
                pts.append((x, (a + b * x) % p, (c + d * x) % p))
        controls.append(("mixed " + str(sizes), pts))
    # Several cores meeting the same actual anchor, plus a disjoint line.
    pts = [(0, 0, 0)]
    for j in range(1, 7):
        for _ in range(4):
            x = len(pts)
            pts.append((x, j * x % p, j * j * x % p))
    for _ in range(7):
        x = len(pts)
        pts.append((x, (17 + 19 * x) % p, (23 + 29 * x) % p))
    controls.append(("six cores at one anchor", pts))
    # Dense planar triple systems test shared and unselected planes. An injective
    # linear x-coordinate on an affine 4-by-8 grid embeds the graph in one plane.
    controls.append(
        ("planar grid", [(a + 4 * b, a, b) for b in range(8) for a in range(4)])
    )
    cube = [
        (a + 3 * b + 9 * c, b, c) for c in range(3) for b in range(3) for a in range(3)
    ]
    cube += [(i, rng.randrange(p), rng.randrange(p)) for i in range(27, 32)]
    controls.append(("cube with five free sites", cube))
    controls.append(
        (
            "four-by-four-by-two grid",
            [
                (a + 4 * b + 16 * c, b, c)
                for c in range(2)
                for b in range(4)
                for a in range(4)
            ],
        )
    )
    for small in (37, 97):
        geometry_control(
            "cube modulo " + str(small),
            [(x, u % small, v % small) for x, u, v in cube],
            small,
        )
    for name, points in controls:
        geometry_control(name, points, p)
    full_circuit_witness()
    literal_fields()
    print(
        "smooth budgets 672..1127: last MCA good count 27, first bad 28; list first bad 31"
    )
    for B in range(1413, 4960):
        require(bound <= B < comb(32, 3), "budget comparison")
        require(comb(32, 2) <= B < 2**128 * B, "list endpoint comparison")
    print(
        "PASS: safety at 28 errors and failure at 29 for every budget 1413..4959 in odd characteristic;"
    )
    print("list safety at 30 errors and failure at 31 on the same interval;")
    print(
        "the seven-agreement cell is not closed; finite controls are not a production proof."
    )


if __name__ == "__main__":
    main()
