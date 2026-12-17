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
    A, rows, population, plainrank, compact_rank, mixed, combined_mixed, direct_limit
):
    # A signed row can use the alternate argument only after *all* checks.
    require(321942000 <= A <= 321974000, "joint agreement range")
    face_local_checks()
    adjacent_local_checks()
    joint_local_checks()
    require(checked_duals(DUALS, 8, 5) == 1208, "degree-eight states")
    require(checked_duals(ADJACENT_DUALS, 4, 4) == 62, "degree-four states")
    joint_budget_checks(A)
    total = 0
    certified = {}
    for name, dd, low, hs, g0, alpha, off, defprice, beta, bd, bcap, ccap in JOINT_ROWS:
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
            ccap is None or (ccap >= low - 2 * D and 0 < defprice <= off),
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
        certified[name, dd] = (hs, old)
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
    require(total == 314, ("joint schedule count", total))
    print("joint budget:", total, "endpoint/contact schedule checks", flush=True)

    require(
        set(certified) == {("E2d", 10), ("E3", 11), ("Q2", 10), ("E6", 6), ("E6", 7)},
        "coefficient domains",
    )
    return certified


def joint_budget_checks(A):
    checks = 0
    for name, dd, low, hs, g0, alpha, off, defprice, beta, bd, bcap, ccap in JOINT_ROWS:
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
            base += lam * (bcap - sum(part) * D)
            # outside + lambda E <= tau max(n/off,lambda/beta).
            bound = base + tau * max(F(n, off), lam / beta)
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
        if ccap is not None:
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
    require(checks == 225, ("joint global profile count", checks))
