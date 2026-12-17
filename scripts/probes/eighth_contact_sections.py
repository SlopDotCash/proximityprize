"""Exact coefficient certificates for the joint profile of probe_retained_cascade.

The finite tables are rational dual multipliers, not cached ranks. Each
is checked against every local state and every unknown excess degree.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import ceil, comb, gcd

n = 2**30
D = 2**27 - 1


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


DUALS = {
    (): ("1/3", "1/3"),
    (1,): ("0", "1/2", "1/2"),
    (1, 1): ("0", "1/2", "1/2"),
    (2,): ("0", "1/2", "1/2"),
    (1, 1, 1): ("1/14", "4/7", "4/7"),
    (1, 2): ("0", "0", "1/3", "2/3", "2/3"),
    (3,): ("0", "1", "1"),
    (1, 1, 1, 1): ("1/18", "2/3", "2/3"),
    (1, 1, 2): ("0", "0", "1/3", "2/3", "2/3"),
    (1, 3): ("0", "0", "0", "1", "1"),
    (2, 2): ("1/4", "1/2", "1/2"),
    (4,): ("0", "1", "1"),
    (1, 1, 1, 1, 1): ("1/20", "4/5", "4/5"),
    (1, 1, 1, 2): ("1/30", "0", "4/15", "4/5", "4/5"),
    (1, 1, 3): ("0", "0", "1/2", "1", "1"),
    (1, 2, 2): ("0", "3/10", "1/5", "4/5", "4/5"),
    (1, 4): ("0", "3/4", "1/4", "1/2", "1/2"),
    (2, 3): ("0", "0", "1", "1", "1"),
    (5,): ("1", "1/3", "1/3"),
    (1, 1, 1, 1, 1, 1): ("1/20", "1", "1"),
    (1, 1, 1, 1, 2): ("1/24", "0", "1/4", "1", "1"),
    (1, 1, 1, 3): ("0", "0", "1/2", "1", "1"),
    (1, 1, 2, 2): ("0", "1/2", "0", "1", "1"),
    (1, 1, 4): ("0", "3/4", "1/4", "1/2", "1/2"),
    (1, 2, 3): ("0", "0", "0", "0", "0", "1", "1", "1"),
    (1, 5): ("0", "1", "0", "1/2", "1/2"),
    (2, 2, 2): ("1/6", "2/3", "2/3"),
    (2, 4): ("0", "0", "1", "1", "1"),
    (3, 3): ("1/2", "1", "1"),
    (6,): ("1", "1/3", "1/3"),
    (1, 1, 1, 1, 1, 1, 1): ("1/20", "6/5", "6/5"),
    (1, 1, 1, 1, 1, 2): ("1/20", "0", "7/30", "19/15", "19/15"),
    (1, 1, 1, 1, 3): ("0", "0", "1/2", "4/3", "4/3"),
    (1, 1, 1, 2, 2): ("1/6", "1/2", "0", "4/3", "4/3"),
    (1, 1, 1, 4): ("0", "1/2", "1/2", "1", "1"),
    (1, 1, 2, 3): ("1/10", "0", "0", "0", "2/5", "1", "6/5", "6/5"),
    (1, 1, 5): ("0", "1", "0", "1/2", "1/2"),
    (1, 2, 2, 2): ("0", "5/18", "2/9", "4/3", "4/3"),
    (1, 2, 4): ("0", "0", "0", "0", "1", "1", "2", "2"),
    (1, 3, 3): ("0", "1/2", "0", "1", "1"),
    (1, 6): ("0", "1", "0", "1/2", "1/2"),
    (2, 2, 3): ("0", "0", "1", "4/3", "4/3"),
    (2, 5): ("0", "1", "0", "1/2", "1/2"),
    (3, 4): ("0", "0", "1", "1", "1"),
    (7,): ("1", "1/3", "1/3"),
    (1, 1, 1, 1, 1, 1, 1, 1): ("1/20", "7/5", "7/5"),
    (1, 1, 1, 1, 1, 1, 2): ("1/20", "0", "7/30", "22/15", "22/15"),
    (1, 1, 1, 1, 1, 3): ("1/20", "0", "9/20", "17/10", "17/10"),
    (1, 1, 1, 1, 2, 2): ("1/24", "1/4", "1/4", "3/2", "3/2"),
    (1, 1, 1, 1, 4): ("0", "1", "0", "1", "1"),
    (1, 1, 1, 2, 3): ("1/6", "0", "0", "0", "1/3", "1", "2", "2"),
    (1, 1, 1, 5): ("0", "1", "0", "1", "1"),
    (1, 1, 2, 2, 2): ("0", "1/4", "1/4", "3/2", "3/2"),
    (1, 1, 2, 4): ("0", "0", "0", "0", "1", "1", "2", "2"),
    (1, 1, 3, 3): ("1/2", "1/2", "0", "2", "2"),
    (1, 1, 6): ("0", "1", "0", "1/2", "1/2"),
    (1, 2, 2, 3): ("0", "1/2", "0", "0", "0", "1", "2", "2"),
    (1, 2, 5): ("0", "0", "1", "0", "0", "0", "1", "1"),
    (1, 3, 4): ("0", "0", "0", "0", "1", "1", "2", "2"),
    (1, 7): ("0", "1", "0", "1/2", "1/2"),
    (2, 2, 2, 2): ("1/6", "1", "1"),
    (2, 2, 4): ("0", "0", "1", "1", "1"),
    (2, 3, 3): ("0", "1/2", "1", "2", "2"),
    (2, 6): ("0", "1", "0", "1/2", "1/2"),
    (3, 5): ("0", "1", "0", "1", "1"),
    (4, 4): ("1/2", "1", "1"),
    (8,): ("1", "1/3", "1/3"),
}


def partitions(n, lo=1):
    if n == 0:
        yield ()
    for x in range(lo, n + 1):
        for tail in partitions(n - x, x):
            yield (x,) + tail


ADJACENT_DUALS = {
    (): ("1/2", "1/2"),
    (1,): ("0", "1/2", "1/2"),
    (1, 1): ("1/6", "2/3", "2/3"),
    (2,): ("0", "1", "1"),
    (1, 1, 1): ("0", "1", "1"),
    (1, 2): ("0", "0", "0", "1", "1"),
    (3,): ("0", "1", "1"),
    (1, 1, 1, 1): ("1/12", "1", "1"),
    (1, 1, 2): ("0", "0", "1/2", "1", "1"),
    (1, 3): ("0", "0", "1", "2", "2"),
    (2, 2): ("1/2", "1", "1"),
    (4,): ("1", "1/2", "1/2"),
}


def chart_rows(t, g, deleted=(), last=1):
    result = defaultdict(dict)
    for last_index in range(last + 1):
        for j in range((6 - 3 * last_index) // 2 + 1):
            for i in range(7 - 3 * last_index - 2 * j):
                if (i, j, last_index) in deleted:
                    continue
                s = t - i - j - last_index
                if s < 0:
                    continue
                for a in range(g):
                    source = (a, s, i, j, last_index)
                    for b in range(s + 1):
                        for c in range(s - b + 1):
                            for e in range(s - b - c + 1):
                                p = a + s + b + 2 * c + 3 * e
                                if p >= g:
                                    break
                                out = (p, i + s - b - c - e, j + b, last_index + c, e)
                                val = (
                                    comb(s, b)
                                    * comb(s - b, c)
                                    * comb(s - b - c, e)
                                    * (-1) ** (b + e)
                                )
                                result[out][source] = F(val)
    return list(result.values())


def add_scaled(v, w, a):
    for j, b in w.items():
        c = v.get(j, F(0)) + a * b
        if c:
            v[j] = c
        else:
            v.pop(j, None)


def certificate(rows, target):
    # Keep the explicit row combination, then check it from scratch.
    piv = {}
    for i, row in enumerate(rows):
        v = dict(row)
        w = {i: F(1)}
        while v:
            j = min(v)
            a = v[j]
            if j not in piv:
                piv[j] = (
                    {k: b / a for k, b in v.items()},
                    {k: b / a for k, b in w.items()},
                )
                break
            r, c = piv[j]
            add_scaled(v, r, -a)
            add_scaled(w, c, -a)
    v = {target: F(1)}
    w = {}
    while v:
        j = min(v)
        a = v[j]
        require(j in piv, ("local coefficient not forced", target))
        r, c = piv[j]
        add_scaled(v, r, -a)
        add_scaled(w, c, a)
    check = {}
    for i, c in w.items():
        add_scaled(check, rows[i], c)
    require(check == {target: F(1)}, ("row combination replay", target))
    den = 1
    for c in w.values():
        den = den * c.denominator // gcd(den, c.denominator)
    return den


def face_local_checks():
    den = 1
    count = 0
    for g in (5, 6):
        for jet in [(1, 1, 1), (0, 3, 0)]:
            for a in range(g):
                for s in range(9):
                    if 2 * a + s >= g:
                        continue
                    d = certificate(chart_rows(s + sum(jet), g), (a, s, *jet))
                    den = den * d // gcd(den, d)
                    count += 1
        for a in range(g - 1):
            for s in range(g - 1 - a):
                d = certificate(chart_rows(s + 2, g, ((1, 1, 1),)), (a, s, 0, 1, 1))
                den = den * d // gcd(den, d)
                count += 1
    require(count == 67, ("local identity count", count))
    require(den == 30, ("local denominator guard", den))
    print("PASS:", count, "exact free-chart row identities; common denominator", den)


def adjacent_local_checks():
    den = 1
    count = 0
    for jet in [(1, 1, 1), (0, 3, 0)]:
        for a in range(4):
            for ss in range(5):
                if 2 * a + ss >= 4:
                    continue
                d = certificate(chart_rows(ss + 3, 4), (a, ss, *jet))
                den = den * d // gcd(den, d)
                count += 1
    for a in range(3):
        for ss in range(3 - a):
            d = certificate(chart_rows(ss + 2, 4, ((1, 1, 1),)), (a, ss, 0, 1, 1))
            den = den * d // gcd(den, d)
            count += 1
    for g in (5, 6):
        for a in range(g):
            for ss in range(9):
                if 2 * a + ss >= g:
                    continue
                d = certificate(chart_rows(ss + 2, g, last=2), (a, ss, 0, 0, 2))
                den = den * d // gcd(den, d)
                count += 1
    require(count == 39 and den <= 60, ("adjacent local identities", count, den))
    print("adjacent local identities", count, "common denominator", den, flush=True)


# name, degree, anchor delta, height endpoints, contact pair, alpha,
# off-contact floor, low-contact deficit floor, right delta slope,
# coefficient degree/cap, ordinary coefficient degree cap.
JOINT_ROWS = (
    ("E3", 11, 11 * D, (220, 560), 5, 0, 859000, 859000, F(1, 1000), 8, 8 * D, 9 * D),
    (
        "E2d",
        10,
        1448000000,
        (250, 560),
        5,
        0,
        859000,
        859000,
        F(1, 500),
        8,
        8 * D,
        9 * D,
    ),
    (
        "E6",
        6,
        D + 3 * 321974000,
        (423, 560),
        4,
        0,
        890000,
        890000,
        F(1, 600),
        4,
        3 * 321974000 - 2 * D,
        3 * 321974000 - D,
    ),
    (
        "E6",
        7,
        D + 3 * 321974000,
        (423, 560),
        4,
        0,
        890000,
        890000,
        F(1, 600),
        4,
        3 * 321974000 - 2 * D,
        3 * 321974000 - D,
    ),
    ("Q2", 10, 10 * D, (128, 560), 5, 9000, 531000, 0, F(1, 1000), 8, 8 * D, None),
)


OFFCORE_ROWS = (
    ("E3", 11, 11 * D, (220, 560), 5, 0, 859000, 886694, F(1, 1000), 8, 8 * D, 9 * D),
    (
        "E2d",
        10,
        1448000000,
        (249, 560),
        5,
        0,
        859000,
        886694,
        F(1, 500),
        8,
        8 * D,
        9 * D,
    ),
    (
        "E6",
        5,
        D + 3 * 321974000,
        (423, 560),
        4,
        0,
        890000,
        890000,
        F(1, 600),
        4,
        3 * 321974000 - 2 * D,
        3 * 321974000 - D,
    ),
    (
        "E6",
        6,
        D + 3 * 321974000,
        (423, 560),
        4,
        0,
        890000,
        890000,
        F(1, 600),
        4,
        3 * 321974000 - 2 * D,
        3 * 321974000 - D,
    ),
    (
        "E6",
        7,
        D + 3 * 321974000,
        (423, 560),
        4,
        0,
        890000,
        890000,
        F(1, 600),
        4,
        3 * 321974000 - 2 * D,
        3 * 321974000 - D,
    ),
    ("Q2", 10, 10 * D, (128, 560), 5, 9000, 531000, 0, F(1, 1000), 8, 8 * D, None),
)


def joint_local_checks():
    count = 0
    den = 1
    # C=[U2 U3] after Q=[U1 U2 U3] is zero. For g>=5 the
    # already verified g=5 statement implies ordinary contact >=4.
    # The g=4 identity was checked in the adjacent-row block.
    for g in (2, 3):
        for a in range(g - 1):
            for ss in range(g - 1 - a):
                d = certificate(chart_rows(ss + 2, g, ((1, 1, 1),)), (a, ss, 0, 1, 1))
                den = den * d // gcd(den, d)
                count += 1
    require(count == 4 and den == 1, ("low-contact identities", count, den))
    print(
        "joint budget: four exact low-contact identities; denominator", den, flush=True
    )


def checked_duals(table, degree, contact):
    # v above ceil(contact/2) is covered by the all-zero horizontal
    # state at that ceiling, by nonnegativity.
    expected = {p for a in range(degree + 1) for p in partitions(a)}
    require(set(table) == expected, "complete multiplicity partitions")
    states_checked = 0
    for part, raw in table.items():
        es = sorted(set(part))
        ds = [part.count(e) for e in es]
        z = len(es)
        pairs = [(j, k) for j in range(z) for k in range(j + 1, z)]
        coeff = list(map(F, raw))
        require(
            len(coeff) == z + len(pairs) + 2 and min(coeff) >= 0,
            ("dual length/sign", part),
        )
        diag = coeff[:z]
        cross = coeff[z:-2]
        vert, excess = coeff[-2:]
        require(vert <= excess, ("vertical price", part))
        for j, d in enumerate(ds):
            cost = diag[j] * (1 if d == 1 else 4 * (d - 1))
            cost += sum(
                c * 2 * (ds[k] if j == last_index else ds[last_index])
                for (last_index, k), c in zip(pairs, cross)
                if j in (last_index, k)
            )
            require(cost <= es[j] * excess, ("component price", part, j, cost, excess))
        for v in range((contact + 1) // 2 + 1):
            for ms in product(*[range(d + 1) for d in ds]):
                if 2 * v + sum(e * m for e, m in zip(es, ms)) < contact:
                    continue
                val = vert * v + sum(
                    c * (m if d == 1 else m * (m - 1)) for c, m, d in zip(diag, ms, ds)
                )
                val += sum(c * ms[j] * ms[k] for (j, k), c in zip(pairs, cross))
                require(val >= 1, ("local dual", part, v, ms, val))
                states_checked += 1
    print(
        "multiplicity profiles", len(table), "local states", states_checked, flush=True
    )
    return states_checked


def verify(
    A,
    rows,
    population,
    plainrank,
    compact_rank,
    mixed,
    combined_mixed,
    direct_limit,
    *,
    offcore=False,
    weighted=False,
    dual=False,
    prime=None,
):
    require(
        not dual or (offcore and not weighted), "two-root profile with off-core checks"
    )
    require(not weighted or offcore, "weighted profile requires off-core checks")
    # A signed row can use the alternate argument only after *all* checks.
    require(
        (
            321890000
            if dual
            else 321904953
            if weighted
            else 321908206
            if offcore
            else 321942000
        )
        <= A
        <= 321974000,
        "joint agreement range",
    )
    active = OFFCORE_ROWS if offcore else JOINT_ROWS
    if dual:
        # The fourth degree enters the same affine and contact chamber.
        e6 = next(r for r in OFFCORE_ROWS if r[:2] == ("E6", 5))
        active = (*active, ("E6", 4, *e6[2:]))
    face_local_checks()
    adjacent_local_checks()
    joint_local_checks()
    require(checked_duals(DUALS, 8, 5) == 1208, "degree-eight states")
    require(checked_duals(ADJACENT_DUALS, 4, 4) == 62, "degree-four states")
    if offcore:
        offcore_controls(A, prime, rows, mixed, combined_mixed)
        q2_full_contact_checks(A, prime, rows, population, plainrank)
    joint_budget_checks(A, active, offcore, weighted, dual)
    if dual:
        two_root_controls(population)
        two_root_checks(rows, population, compact_rank, mixed, prime, A)
    total = 0
    certified = {}
    for name, dd, low, hs, g0, alpha, off, defprice, beta, bd, bcap, ccap in active:
        [(_, row, z, U)] = [r for r in rows if r[0] == name]
        w, aa, x, y, dl, dh, lo, hi, m, W, L, V, H, i, b = row
        require(
            (w, aa, z) == ((6, 2, None) if name == "Q2" else (6, 1, 3)),
            ("joint factor shape", name),
        )
        require(
            (z is None) == (U is None) and H - y >= max(V, m + b * i + W) and i > 0,
            ("joint height and rank chamber", name),
        )
        left = max(x, dd, direct_limit(dd, w, aa, z or 0) + 1)
        require(
            dl <= dd <= dh and hs[0] <= left <= y <= hs[1] <= 560 and hs[0] >= dd,
            ("signed height coverage", name, dd, hs, left, y),
        )
        require(
            b == g0 and low >= dd * D and bcap >= low - (2 if name == "Q2" else 3) * D,
            ("joint coefficient cap", name),
        )
        require(
            (g0, bd) == ((4, 4) if name == "E6" else (5, 8))
            and (ccap is None) == (name == "Q2")
            and dd - (2 if name == "Q2" else 3) <= bd,
            ("coefficient degree and contact", name),
        )
        require(
            ccap is None
            or (ccap >= low - 2 * D and 0 < defprice and (offcore or defprice <= off)),
            ("ordinary coefficient", name),
        )
        require(off > 0 and beta > 0 and alpha >= 0, "joint prices")
        if b == 5:
            require(low == max(lo, dd * D, 4 * D + 3), "non-adaptive lower endpoint")
        else:
            require(lo <= low <= hi and i % 3 == 0, "adaptive bend")
        # Recompute the existing tariff using the actual source, including
        # the optional combined-cap discount. Compare the new section
        # against that tariff, not against a stored upper bound on it.
        gg = (y, max(dh, w + 3), w)
        uu = (H, V, W)
        old = mixed(gg, uu, aa == 1, L if aa == 1 else None)
        if z is not None:
            old = min(old, combined_mixed(gg, uu, U, z))
        cost = (
            mixed((560, 10, 6), (558, 8, 0), False)
            if name == "Q2"
            else mixed((560, 11, 6), (558, 9, 0), True)
        )
        require(
            cost <= old and dd <= (10 if name == "Q2" else 11),
            ("coefficient fee", name, cost, old),
        )
        extra_on = 0
        if dual and name in ("E2d", "E3"):
            extra_on = 558 * ((4 * D + 2) * 9 - 2 * D) + 9 * (n - A + 1)
        certified[name, dd] = (hs, old, extra_on)
        use_weights = (weighted or dual) and name in ("E2d", "E3")
        if use_weights:
            require(ccap == 9 * D and g0 == 5 and alpha == 0, "weighted ordinary caps")
            if weighted:
                weighted_ordinary(A, prime, old)
        N, J = population(W, L, V, H, U)
        for h in hs:
            N1, J1 = population(
                W - w, L - aa, V - dd, H - h, None if U is None else U - 3
            )
            dim = N - N1
            den = (m + 4 * i) * dim
            require(
                dim > 0 and N1 - i * dim >= beta * den,
                ("joint weighted slope", name, h),
            )
            if use_weights:
                require(
                    N1 - i * dim >= WEIGHTED_SLOPE * den, ("weighted slope", name, h)
                )
            if b == 4:
                require(
                    N1 - F(4, 3) * i * dim < 0 and low == D + 3 * 321974000,
                    "joint adaptive left slope",
                )
            for g in range(b + ceil(F(m, i)) + 1):
                q = m + (b - g) * i
                if U is None:
                    loss = plainrank(q, W, L, H) - plainrank(
                        q - g, W - w, L - aa, H - h
                    )
                else:
                    loss = compact_rank(q, W, L, H, U) - compact_rank(
                        q - g, W - w, L - aa, H - h, U - 3
                    )
                val = (
                    dim * ((m + b * i) * 321974000 - i * (low + 321974000 - D))
                    + N1 * low
                    - D * (J - J1)
                    - n * loss
                )
                require(val >= alpha * den, ("joint baseline floor", name, h, g))
                if use_weights and g < len(WEIGHTED_FLOORS):
                    require(
                        val >= WEIGHTED_FLOORS[g] * den, ("weighted floor", name, h, g)
                    )
                if g not in (g0, g0 + 1):
                    require(
                        val >= (alpha + off) * den,
                        ("joint off-contact floor", name, h, g),
                    )
                if ccap is not None:
                    deficit = max(0, g0 - 1 - max(0, g - 1))
                    require(
                        val >= (alpha + defprice * deficit) * den,
                        ("joint deficit price", name, h, g),
                    )
                total += 1
            require(q <= 0 and loss == 0, ("joint zero tail", name))
    require(
        total == (434 if dual else 374 if offcore else 314),
        ("joint schedule count", total),
    )
    print("joint budget:", total, "endpoint/contact schedule checks", flush=True)

    require(
        set(certified)
        == {("E2d", 10), ("E3", 11), ("Q2", 10), ("E6", 6), ("E6", 7)}
        | ({("E6", 5)} if offcore else set())
        | ({("E6", 4)} if dual else set()),
        "coefficient domains",
    )
    return certified


# Margins in agreement units for contacts zero through four. The signed
# determinant supplies both the contact cost and the excess slope.
WEIGHTED_FLOORS = (13780000, 9117000, 5424000, 2686000, 886694)
WEIGHTED_SLOPE = F(123977, 100000000)


def weighted_ordinary(A, prime, fee):
    """Count the family off C with one multiplicity interpolant on all sites."""
    r = 10**6
    b = 4 * r
    height = 10**13
    L = (b + 1) * (height + 1) - b * (b + 1) // 2
    K = (height + 1) * b * (b + 1) // 2 - b * (b + 1) * (2 * b + 1) // 6
    plain = (height + 1) * comb(r + 1, 2)
    extra = (height + 1) * comb(4 * r + 1, 2) - plain
    v = F(3 * L * r - extra, n * WEIGHTED_SLOPE - WEIGHTED_FLOORS[-1])
    u = n * WEIGHTED_SLOPE * v
    require(0 < b <= height and min(u, v) > 0, "weighted source and multipliers")
    # An unmarked site costs the same as a marked one. Only a marked
    # site earns extra roots. Contacts >= 5 have zero cost and deficit here.
    for g, margin in enumerate((*WEIGHTED_FLOORS, 0)):
        for marked in (0, 1):
            deficit = max(0, 4 - max(0, g - 1))
            charge = (3 * L * r * marked - extra) if g < 5 else 0
            require(
                charge + v * margin >= u * marked * deficit,
                ("weighted local", g, marked),
            )

    def surplus(a):
        return (
            L * r * a
            - D * K
            - n * plain
            + u * (4 * a - 9 * D)
            - v * n * (321974000 - a)
        )

    require(surplus(A) > 0, ("weighted dimension", A))
    require(surplus(321904952) <= 0 < surplus(321904953), "fixed weight boundary")
    # On C use algebraic section descent directly. Off C, the same
    # theorem is applied to the common interpolant of scalar height J.
    X = 4 * r * A - 1
    C = (4 * D + 2) * b - 2 * D
    on = 558 * ((4 * D + 2) * 9 - 2 * D) + 9 * (n - A + 1)
    off = height * C + b * (n - A + 1)
    require(
        C * (A - D) >= n and X + b * D < prime and max(D, b) < prime, "weighted descent"
    )
    require(on + off <= fee, ("weighted family fee", on, off, fee))
    print(
        "weighted dimension surplus",
        surplus(A),
        "on/off/total",
        on,
        off,
        on + off,
        flush=True,
    )


def joint_budget_checks(A, active, offcore, weighted, dual):
    checks = 0
    for name, dd, low, hs, g0, alpha, off, defprice, beta, bd, bcap, ccap in active:
        if offcore and name == "Q2":
            continue  # Every order is charged in q2_full_contact_checks.
        tau = 321974000 - A - alpha
        # If tau<0, the uniform baseline floor alone contradicts failure.
        # Keeping zero here is a conservative certificate on that branch.
        tau = max(0, tau)
        table = ADJACENT_DUALS if bd == 4 else DUALS
        require(
            set(table) == {p for a in range(bd + 1) for p in partitions(a)},
            ("joint multiplicity coverage", name),
        )
        worst = (F(0), ())
        for part, raw in table.items():
            es = sorted(set(part))
            ds = [part.count(e) for e in es]
            z = len(es)
            pairs = [(j, k) for j in range(z) for k in range(j + 1, z)]
            co = list(map(F, raw))
            diag = co[:z]
            cross = co[z:-2]
            lam = co[-1]
            base = sum(
                c * (n - A + D if d == 1 else 2 * d * (d - 1) * D)
                for c, d in zip(diag, ds)
            )
            base += sum(c * 2 * ds[j] * ds[k] * D for (j, k), c in zip(pairs, cross))
            if offcore:
                base -= offcore_saving(A, es, ds, diag, pairs, cross, lam)
            base += lam * (bcap - sum(part) * D)
            # outside + lambda E <= tau max(n/off,lambda/beta).
            bound = base + tau * max(F(n, off), lam / beta)
            if dual and part == (5,) and name in ("E2d", "E3"):
                # A noncore site pays all its missing vertical orders.
                f = WEIGHTED_FLOORS[4]
                require(
                    3 * f <= min(WEIGHTED_FLOORS[:4]) and f <= n * beta,
                    "fifth-power prices",
                )
                require(
                    (diag, cross, lam, bcap) == ([1], [], F(1, 3), 8 * D),
                    "fifth-power partition",
                )
                require(
                    base == n - A + 2 * D - F(2, 3) * (A - 2 * D) * F(1023, 1024),
                    "fifth-power mixed moment",
                )
                bound = base + F(tau * n, 3 * f)
            require(bound < n, ("joint coefficient exclusion", name, part, bound, n))
            worst = max(worst, (bound, part))
            checks += 1
        print(
            "joint coefficient",
            name,
            "degree",
            dd,
            "profiles",
            len(table),
            "worst",
            worst,
            "gap",
            n - worst[0],
            flush=True,
        )
        if ccap is not None and not ((weighted or dual) and name in ("E2d", "E3")):
            penalty = tau * max(F(n, defprice), 1 / beta)
            slack = (g0 - 1) * A - ccap - penalty
            require(slack > 0, ("joint ordinary coefficient root count", name, slack))
            print(
                "joint ordinary coefficient",
                name,
                "degree",
                dd,
                "root slack",
                slack,
                flush=True,
            )
    require(
        checks == (182 if dual else 170 if offcore else 225),
        ("joint global profile count", checks),
    )


def offcore_saving(A, es, ds, diag, pairs, cross, lam):
    # Spend each group's unused excess credit on the stronger first moment.
    gain = F(0)
    for j, d in enumerate(ds):
        used = diag[j] * (1 if d == 1 else 4 * (d - 1))
        used += sum(
            2 * c * (ds[r] if j == lft else ds[lft])
            for (lft, r), c in zip(pairs, cross, strict=True)
            if j in (lft, r)
        )
        require(used <= es[j] * lam, ("excess credit", j))
        if d == 1 and diag[j]:
            theta = min(F(1), (es[j] * lam - used) / diag[j])
            require(
                0 <= theta <= 1 and used + theta * diag[j] <= es[j] * lam,
                ("mixed excess price", j),
            )
            gain += diag[j] * theta * (A - 2 * D) * F(1023, 1024)
    return gain


def offcore_controls(A, P, rows, mixed, combined_mixed):
    require(A > 2 * D and 321890000 <= A <= 321974000, "offcore range")
    for d in range(1, 9):
        for t in range(-2, 3 * d + 2):
            for height in (1, 3, 7, 1023):
                lower = F((2 * height + 1) * t - height * d, height + 1)
                if t <= d:
                    require(lower <= t, "offcore trivial branch")
                else:
                    raw = sum((height - j + 1) * (t - d * j) for j in (0, 1))
                    require(
                        raw == (2 * height + 1) * t - height * d,
                        "offcore source identity",
                    )
                    for m0 in {max(0, t - 1), t, max(t, 2 * t - d - 1), 2 * t}:
                        require(
                            (raw > m0 * (height + 1)) == (F(m0) < lower),
                            "offcore interpolation",
                        )
    c = (4 * D + 2) * 9 - 2 * D
    on = 558 * c + 9 * (n - A + 1)
    off = 1023 * (2 * D + 2) + (n - A + 1)
    require(c * (A - D) >= n and (2 * D + 2) * (A - D) >= n, "generic-family prices")
    require(on + off < 3000000000000, "full on/off population price")
    excess_cap = 1000 * (321974000 - A)
    require(
        0 <= excess_cap <= 84000000 and 18 * D + excess_cap < P and P > D and P > 9,
        "characteristic guard",
    )
    for name, row, z, U in rows:
        if name not in ("E2d", "E3", "E6", "Q2"):
            continue
        w, a, _, h, _, d, _, _, _, W, L, V, H, _, _ = row
        fee = mixed((h, max(d, w + 3), w), (H, V, W), a == 1, L if a == 1 else None)
        if (w, a) == (6, 1):
            fee = min(fee, combined_mixed((h, max(d, w + 3), w), (H, V, W), U, z))
        require(fee >= on + off, ("full offcore alternative paid", name))
    print("offcore population on/off/total", on, off, on + off, flush=True)


def e1_tail_schedule_controls(
    A, rows, population, compact_rank, direct_limit, mixed, combined_mixed, prefix, B
):
    # An additional branch theorem; the endpoint uses E1low/E1 instead.
    _, row, z, U = next(r for r in rows if r[0] == "E1")
    w, a, x, y, dl, dh, lo, hi, m, W, L, V, H, i, b = row
    lo = 9 * D
    alpha = 32800
    off = 897000
    baseA = 321974000
    tau = baseA - A - alpha
    require(tau >= 0, "tail bootstrap range")
    N, J = population(W, L, V, H, U)
    tests = 0
    for d in range(dl, dh + 1):
        left = max(x, d, direct_limit(d, w, a, z) + 1)
        for h in sorted({left, y}):
            NN, JJ = population(W - w, L - a, V - d, H - h, U - z)
            dim = N - NN
            den = (m + 4 * i) * dim
            require(
                dim > 0 and NN - i * dim >= F(den, 6000), "tail positive excess slope"
            )
            for g in range(b + ceil(F(m, i)) + 1):
                q = m + (b - g) * i
                loss = compact_rank(q, W, L, H, U) - compact_rank(
                    q - g, W - w, L - a, H - h, U - z
                )
                val = (
                    dim * ((m + 4 * i) * baseA + i * (D - lo))
                    + NN * lo
                    - D * (J - JJ)
                    - n * loss
                )
                require(val >= alpha * den, ("tail old baseline", d, h, g))
                if g not in (4, 5):
                    require(val >= (alpha + off) * den, ("tail outside price", d, h, g))
                tests += 1
            require(q <= 0 and loss == 0, "tail zero contact tail")
    outside = F(n * tau, off)
    slack = F(i, m + 4 * i) * (D - outside) - tau
    require(slack > 0, "tail bootstrap signed recovery")
    fee = min(
        mixed((560, 9, 6), (H, V, W), True, L),
        combined_mixed((560, 9, 6), (H, V, W), U, 3),
    )
    on = 558 * ((4 * D + 2) * 9 - 2 * D) + 9 * (n - A + 1)
    require(prefix((0, 0, 0)) + fee + on <= B, "tail on-C plus proper-cut fee")
    print(
        "tail branch:",
        tests,
        "schedule checks; normalized slack >=",
        slack,
        "on-C plus proper-cut fee",
        on + fee,
        flush=True,
    )


Q2_FULL_DUALS = {
    (): ("402653184/125", "335968956/125"),
    (1,): ("268435456/125", "269651456/125"),
    (1, 1): ("268435456/125", "201751228/125"),
    (2,): ("268435456/125", "201751228/125"),
    (1, 1, 1): ("234881024/125", "47061132/25"),
    (1, 2): ("201326592/125", "201751228/125"),
    (3,): ("134217728/125", "135433728/125"),
    (1, 1, 1, 1): ("201326592/125", "201751228/125"),
    (1, 1, 2): ("201326592/125", "201751228/125"),
    (1, 3): ("530540", "540268"),
    (2, 2): ("268435456/125", "201751228/125"),
    (4,): ("530540", "540268"),
    (1, 1, 1, 1, 1): ("33554432/25", "168196796/125"),
    (1, 1, 1, 2): ("33554432/25", "168196796/125"),
    (1, 1, 3): ("1061080", "1070808"),
    (1, 2, 2): ("33554432/25", "168196796/125"),
    (1, 4): ("2122160", "2131888"),
    (2, 3): ("134217728/125", "135433728/125"),
    (5,): ("1591620", "1601348"),
    (1, 1, 1, 1, 1, 1): ("134217728/125", "135433728/125"),
    (1, 1, 1, 1, 2): ("1061080", "1070808"),
    (1, 1, 1, 3): ("1061080", "1070808"),
    (1, 1, 2, 2): ("530540", "540268"),
    (1, 1, 4): ("1061080", "1070808"),
    (1, 2, 3): ("530540", "540268"),
    (1, 5): ("268435456/125", "269651456/125"),
    (2, 2, 2): ("795810", "805538"),
    (2, 4): ("530540", "540268"),
    (3, 3): ("134217728/125", "135433728/125"),
    (6,): ("1591620", "1601348"),
    (1, 1, 1, 1, 1, 1, 1): ("67108864/75", "67838464/75"),
    (1, 1, 1, 1, 1, 2): ("402653184/475", "407273984/475"),
    (1, 1, 1, 1, 3): ("530540", "540268"),
    (1, 1, 1, 2, 2): ("795810", "805538"),
    (1, 1, 1, 4): ("1061080", "1070808"),
    (1, 1, 2, 3): ("663175", "672903"),
    (1, 1, 5): ("1061080", "1070808"),
    (1, 2, 2, 2): ("100663296/125", "101879296/125"),
    (1, 2, 4): ("530540", "540268"),
    (1, 3, 3): ("530540", "540268"),
    (1, 6): ("268435456/125", "269651456/125"),
    (2, 2, 3): ("530540", "540268"),
    (2, 5): ("1061080", "1070808"),
    (3, 4): ("530540", "540268"),
    (7,): ("1591620", "1601348"),
    (1, 1, 1, 1, 1, 1, 1, 1): ("134217728/175", "135920128/175"),
    (1, 1, 1, 1, 1, 1, 2): ("201326592/275", "204001792/275"),
    (1, 1, 1, 1, 1, 3): ("268435456/425", "272569856/425"),
    (1, 1, 1, 1, 2, 2): ("268435456/375", "272083456/375"),
    (1, 1, 1, 1, 4): ("530540", "540268"),
    (1, 1, 1, 2, 3): ("67108864/125", "68324864/125"),
    (1, 1, 1, 5): ("134217728/125", "135433728/125"),
    (1, 1, 2, 2, 2): ("268435456/375", "272083456/375"),
    (1, 1, 2, 4): ("530540", "540268"),
    (1, 1, 3, 3): ("530540", "540268"),
    (1, 1, 6): ("1061080", "1070808"),
    (1, 2, 2, 3): ("530540", "540268"),
    (1, 2, 5): ("134217728/125", "135433728/125"),
    (1, 3, 4): ("530540", "540268"),
    (1, 7): ("268435456/125", "269651456/125"),
    (2, 2, 2, 2): ("795810", "805538"),
    (2, 2, 4): ("530540", "540268"),
    (2, 3, 3): ("67108864/125", "68324864/125"),
    (2, 6): ("1061080", "1070808"),
    (3, 5): ("134217728/125", "135433728/125"),
    (4, 4): ("530540", "540268"),
    (8,): ("1591620", "1601348"),
}


def q2_full_contact_checks(A, P, rows, population, plainrank):
    # Three chart coefficients give T^2*P(Tv), hence ordinary order >=g-2.
    # For T-exponent >=2 this implies 2a+s>=g. The a=0,1 cases
    # below complete the weighted contact bound at EVERY contact order.
    den = 1
    identities = 0
    for a in (0, 1):
        for ss in range(9):
            g = 2 * a + ss + 1
            d = certificate(chart_rows(ss + 2, g, last=2), (a, ss, 0, 0, 2))
            den = den * d // gcd(den, d)
            identities += 1
    require(
        identities == 18 and den == 20 and den < P,
        ("Q2 all-contact small-exponent identities", den),
    )
    # The additional three-coefficient identity is a symbolic ring equality.
    # (T^2*(p+T^3 e+T^6 h)+T*(-T^4 e-2T^7 h)+T^8 h)=T^2 p.
    symbolic = {}
    for var, power, c in [
        ("p", 2, 1),
        ("e", 5, 1),
        ("h", 8, 1),
        ("e", 5, -1),
        ("h", 8, -2),
        ("h", 8, 1),
    ]:
        symbolic[var, power] = symbolic.get((var, power), 0) + c
    require(
        {x: c for x, c in symbolic.items() if c} == {("p", 2): 1},
        "Q2 universal tail identity",
    )
    floors = (9297633, 6054617, 3524735, 1693348, 540268, 9728)
    _, row, z, U = next(r for r in rows if r[0] == "Q2")
    w, a, x, y, dl, dh, lo, hi, m, W, L, V, H, i, b = row
    require((w, a, z, lo) == (6, 2, None, 10 * D), "Q2 source shape")
    N, J = population(W, L, V, H)
    schedule = 0
    for h in (128, 560):
        NN, JJ = population(W - w, L - a, V - 10, H - h)
        dim = N - NN
        denom = (m + 4 * i) * dim
        require(
            dim > 0 and NN - i * dim >= F(denom, 1000), "Q2 full-price excess slope"
        )
        for g in range(b + ceil(F(m, i)) + 1):
            q = m + (b - g) * i
            loss = plainrank(q, W, L, H) - plainrank(q - g, W - w, L - a, H - h)
            val = (
                dim * ((m + 4 * i) * 321974000 + i * (D - lo))
                + NN * lo
                - D * (J - JJ)
                - n * loss
            )
            require(val >= floors[min(g, 5)] * denom, ("Q2 every-contact floor", h, g))
            schedule += 1
        require(q <= 0 and loss == 0, "Q2 full-price zero tail")
    require(set(Q2_FULL_DUALS) == set(DUALS), "Q2 full partition cover")
    worst = (F(10**30), ())
    states = 0
    for part, raw in DUALS.items():
        es = sorted(set(part))
        ds = [part.count(e) for e in es]
        z = len(es)
        pairs = [(j, k) for j in range(z) for k in range(j + 1, z)]
        co = list(map(F, raw))
        diag = co[:z]
        cross = co[z:-2]
        vert, lam = co[-2:]
        scale, intercept = map(F, Q2_FULL_DUALS[part])
        require(scale >= 0 and scale * lam <= F(n, 1000), "Q2 shared excess payment")
        # For v>=3, nu>=6, the contact floor is constant and the
        # nonnegative vertical charge is nondecreasing. The infinite
        # local-state tail is therefore covered by v=3.
        for vv in range(4):
            for ms in product(*[range(d + 1) for d in ds]):
                nu = 2 * vv + sum(e * t for e, t in zip(es, ms))
                price = vert * vv + sum(
                    c * (t if d == 1 else t * (t - 1)) for c, d, t in zip(diag, ds, ms)
                )
                price += sum(c * ms[j] * ms[k] for (j, k), c in zip(pairs, cross))
                require(
                    intercept <= floors[min(nu, 5)] + scale * price,
                    ("Q2 priced local state", part, vv, ms),
                )
                states += 1
        base = sum(
            c * (n - A + D if d == 1 else 2 * d * (d - 1) * D) for c, d in zip(diag, ds)
        )
        base -= offcore_saving(A, es, ds, diag, pairs, cross, lam)
        base += sum(c * 2 * ds[j] * ds[k] * D for (j, k), c in zip(pairs, cross))
        base += lam * (8 - sum(part)) * D
        slack = intercept - scale * base / n - (321974000 - A)
        require(slack > 0, ("Q2 full-contact contradiction", part, slack))
        worst = min(worst, (slack, part))
    require(states == 1736 and schedule == 70 and len(DUALS) == 67, "Q2 contact census")
    print(
        "Q2 all-contact:",
        identities,
        "identities, denominator",
        den,
        ";",
        schedule,
        "schedule checks;",
        states,
        "local states; 67 partitions; minimum normalized slack",
        worst,
        flush=True,
    )


TWO_ROOT_ROWS = (
    (
        "E3",
        11,
        220,
        11 * D,
        1000000,
        912499,
        240855,
        2382681,
        105000000000,
        443734,
        40131,
        3009,
    ),
    (
        "E2d",
        10,
        249,
        1448000000,
        1000000,
        911025,
        242472,
        2431403,
        130000000000,
        443966,
        40107,
        3008,
    ),
)


def root_floor(g):
    return max(0, g - 2, min(5, g - 1))


def two_root_controls(population):
    den = 1
    count = 0
    # The four-coefficient identity yields ord C >= g-2 universally.
    symbolic = {}
    for name, power, c in [
        ("C", 2, 1),
        ("B", 5, 1),
        ("E", 4, -1),
        ("H", 7, -2),
        ("E", 4, -1),
        ("H", 7, -2),
        ("B", 5, -1),
        ("H", 7, 2),
        ("E", 4, 2),
        ("H", 7, 2),
    ]:
        symbolic[name, power] = symbolic.get((name, power), 0) + c
    require(
        {x: c for x, c in symbolic.items() if c} == {("C", 2): 1},
        "integral C tail identity",
    )
    for g in range(2, 7):
        for aa in range(g - 1):
            for ss in range(g - 1 - aa):
                dd = certificate(chart_rows(ss + 2, g, ((1, 1, 1),)), (aa, ss, 0, 1, 1))
                den = den * dd // gcd(den, dd)
                count += 1
    require(count == 35 and den == 6, ("C finite identity census", count, den))
    # Independent direct global source counts on all these small supports.
    controls = 0
    for H in range(1, 8):
        for V in range(H + 1):
            for W in range(1, 6):
                L = W // 3
                U = (W + L) // 2
                rawN = rawJ = 0
                for c in range(H + 1):
                    for ss in range(V + 1):
                        for i in range(W + 1):
                            for j in range(W // 2 + 1):
                                for ell in range(L + 1):
                                    t = ss + i + j + ell
                                    if (
                                        c + t <= H
                                        and t <= V
                                        and i + 2 * j + 3 * ell <= W
                                        and j + 2 * ell <= U
                                    ):
                                        rawN += 1
                                        rawJ += t
                require(
                    population(W, L, V, H, U) == (rawN, rawJ),
                    "independent small population and moment",
                )
                controls += 1
    print(
        "PASS local C identities",
        count,
        "denominator",
        den,
        "independent source counts",
        controls,
    )


def two_root_checks(rows, population, compact_rank, mixed, P, agreements):
    # The separate, stronger branch result is checked at the same
    # parameters regardless of which larger marking the cascade uses.
    A = 321627000
    require(A <= agreements <= 321974000, "two-root marking")
    BUDGET = P // 2**128
    require(
        A == 321627000 and D == 134217727 and n == 1073741824, "production parameters"
    )
    counts = 0
    for name, d, hlo, delta0, m, W, L, V, H, U, i, coef in TWO_ROOT_ROWS:
        [(_, actual, z, cap)] = [r for r in rows if r[0] == name]
        require(
            (actual[0], actual[1], actual[3], actual[7], *actual[8:], z, cap)
            == (6, 1, 560, 15 * D, m, W, L, V, H, i, 5, 3, U),
            "two-root source/fee match",
        )
        require(
            actual[4] <= d <= actual[5] and max(actual[6], d * D) == delta0,
            "two-root degree coverage",
        )
        ordinary = i - coef
        require(
            0 < coef < i and H - 560 >= max(V, m + 5 * i + W),
            "slope and affine chamber",
        )
        N, J = population(W, L, V, H, U)
        minimum = None
        for h in (hlo, 560):
            NN, JJ = population(W - 6, L - 1, V - d, H - h, U - 3)
            dim = N - NN
            require(dim > 0 and NN >= i * dim, "weighted-degree monotonicity")
            for delta in (delta0, 15 * D):
                require(delta >= d * D, "true weighted lower bound")
                # Full infinite contact range: after first q<=0 both ranks vanish.
                for g in range(5 + ceil(F(m, i)) + 3):
                    phi = root_floor(g)
                    q = m + 5 * i - coef - ordinary * g - coef * phi
                    loss = compact_rank(q, W, L, H, U) - compact_rank(
                        q - g, W - 6, L - 1, H - h, U - 3
                    )
                    val = dim * (
                        (m + 5 * i - coef) * A
                        - ordinary * (delta + A - D)
                        - coef * (delta - 2 * D)
                    )
                    val += NN * delta - D * (J - JJ) - n * loss
                    require(val > 0, ("two-root determinant", name, h, delta, g, val))
                    item = (F(val, (m + 4 * i) * dim), h, g, delta)
                    minimum = item if minimum is None else min(minimum, item)
                    counts += 1
                require(q <= 0 and loss == 0, "infinite zero tail")
        expected = (
            F(
                7145028516356701848166666008602962124618,
                111348866038179228773371398370312745,
            )
            if name == "E3"
            else F(
                2221736160539680763314479563596660356486,
                34363461031789096998404821462355485,
            )
        )
        require(
            minimum[0] == expected * F(m + 4 * i - coef, m + 4 * i) - 63000
            and minimum[0] > 1000,
            ("literal minimum", name, minimum),
        )
        on = 558 * ((4 * D + 2) * 9 - 2 * D) + 9 * (n - A + 1)
        fee = mixed((560, max(d, 9), 6), (H, V, W), True, L)
        require(on + fee < BUDGET, ("on/off population charge", name, on, fee))
        require(24 * D < P and max(H, (m + 5 * i) * A) < P, "characteristic guards")
        print(
            name,
            "minimum normalized margin",
            minimum,
            "on",
            on,
            "proper fee",
            fee,
            "total",
            on + fee,
        )
    require(counts == 264, "two-root comparison census")
    print(
        "two-root ordinary coefficient:",
        counts,
        "signed endpoint/contact checks; factor branches through A=",
        A,
    )
