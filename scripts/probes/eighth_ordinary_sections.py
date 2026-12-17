"""Exact coefficient tests supporting the eighth-rate Taylor continuation."""

from fractions import Fraction as F
from functools import cache
from itertools import product, combinations
from math import lcm
import eighth_contact_sections as charts
import probe_retained_cascade as c
from eighth_ordinary_prices import ROWS

n, D = c.n, c.D
require = c.require
# Minimum heights, actual degree ranges and signed slopes for the C or P branch.
# Last entry gives the unmarked slope for the weighted Q/R alternative.
PROFILES = {
    "E3": (220, 11, 11, 41569, 5890, 30000),
    "E2d": (249, 10, 10, 42590, 8600, 30000),
    "E3twelve": (220, 12, 12, 40131, 2500, 34000),
    "E3x": (190, 13, 13, 39850, 2300, 32000),
    "E6": (423, 2, 7, 16440, 1998, 16440),
    "Q1": (150, 2, 9, 1773, 201, None),
    "Q2": (128, 10, 10, 1803, 555, None),
    "Q2high": (115, 11, 12, 1720, 200, None),
}


def local():
    for last, deleted, jet, limit, expected in [
        (1, ((1, 1, 1),), (0, 1, 1), 5, (35, 6)),
        (2, (), (0, 0, 2), 6, (56, 60)),
    ]:
        den = 1
        count = 0
        for g in range(2, limit + 2):
            for a in range(g - 1):
                for s in range(g - 1 - a):
                    d = charts.certificate(
                        charts.chart_rows(s + 2, g, deleted=deleted, last=last),
                        (a, s, *jet),
                    )
                    den = lcm(den, d)
                    count += 1
        require((count, den) == expected, ("ordinary chart", jet, count, den))
        print("ordinary chart identities", jet, count, den, flush=True)
    count = 0
    den = 1
    for jet in [(1, 1, 1), (0, 3, 0)]:
        for a in range(6):
            for s in range(11):
                d = charts.certificate(
                    charts.chart_rows(s + 3, 2 * a + s + 1, last=1), (a, s, *jet)
                )
                den = lcm(den, d)
                count += 1
    require(count == 132 and den == 6, ("weighted identities", count, den))
    for i in range(7):
        for u in range(4):
            for ell in range(2):
                if i + 2 * u + 3 * ell <= 6:
                    require(
                        not (i * u * ell) or (i, u, ell) == (1, 1, 1), "Q coefficient"
                    )
                    require(u < 3 or (i, u, ell) == (0, 3, 0), "R coefficient")
    print("weighted chart identities", count, den, flush=True)


def core(A):
    m, M, b, H = 10000, 40000, 65000, 10**10
    L = (b + 1) * (H + 1) - b * (b + 1) // 2
    K = (H + 1) * b * (b + 1) // 2 - b * (b + 1) * (2 * b + 1) // 6

    def R(r):
        return (H + 1) * r * (r + 1) // 2

    cap = n - F(L * (M * A - (M - m) * D) - D * K - n * R(m), R(M) - R(m))
    debt = F((M - m) * L, R(M) - R(m))
    require(debt <= F(13, 5) and cap > 0 and M * A + b * D < c.P, "core inequality")
    require(H >= b and 27 * D < c.P and (2 * D + 2) * (A - D) >= n, "descent guards")
    off = H * ((4 * D + 2) * b - 2 * D) + b * (n - A + 1)
    v = 12 if A == 321600000 else 11
    on = 558 * ((4 * D + 2) * v - 2 * D) + v * (n - A + 1)
    return cap, on, off


@cache
def tabulate(name, row, z, U, hmin, d, i, j, A):
    w, a, x, y, dl, dh, lo, hi, m, W, L, V, H, old, b = row
    require((w, a, z) in ((6, 1, 3), (6, 2, None)), ("factor", name))
    require(
        i > j >= 0 and H - y >= max(V, m + b * i + W) and (m + b * i) * A < c.P,
        "signed chamber",
    )
    require(
        (U is None) == (z is None)
        and 2 <= d <= (14 if A == 321600000 else 13)
        and max(hmin, d) <= y <= 560,
        "degree chamber",
    )
    require(
        hi <= {321850000: 15, 321700000: 16, 321600000: 17}[A] * D
        and b in [4, 5]
        and (b == 5 or (i - j) % 3 == 0),
        "caps",
    )
    require(
        (m + b * i - j) * A > (i - j) * (hi + A - D) + j * (hi - 2 * D),
        "effective degree over the whole interval",
    )
    up = None if U is None else U - z
    lower = max(lo, d * D, 4 * D + 3)
    anchor = D + 3 * A if b == 4 else lower
    ends = {lower, hi}
    if lower <= anchor <= hi:
        ends.add(anchor)
    if j == 0:
        require(lower <= anchor <= hi and a == 1 and d >= 3, "weighted anchor")
    N, J = c.population(W, L, V, H, U)
    tabs = []
    bt = []
    checks = 0
    for h in (hmin, y):
        NN, JJ = c.population(W - w, L - a, V - d, H - h, up)
        B = N - NN
        scl = (m + (b - 1) * i) * B
        require(B > 0 and lower <= hi, "quotient dimension and interval")
        if j == 0:
            require(NN >= i * B and (b == 5 or 3 * NN <= 4 * i * B), "weighted slopes")
            bt.append(F(n * (NN - i * B), scl))
        vals = []
        for g in range(b + (m + j + i - 1) // i + 2):
            phi = max(0, g - 2, min(4 + a, g - 1))
            q = m + b * i - j - (i - j) * g - j * phi
            loss = c.rank(q, W, L, H, U) - c.rank(q - g, W - w, L - a, H - h, up)
            answers = []
            for delta in ends if j else (anchor,):
                eta = min(A - D, F(delta - 4 * D, 3)) if b == 4 else A - D
                M = (m + b * i - j) * A - (i - j) * (delta + eta) - j * (delta - 2 * D)
                require(M > 0, "positive effective degree")
                ans = (B * M + NN * delta - D * (J - JJ) - n * loss) // scl
                answers.append(ans)
                checks += 1
            vals.append(min(answers))
        require(q <= 0 and not loss and phi == g - 2, "infinite signed tail")
        tabs.append(vals)
    return tuple(min(v) for v in zip(*tabs)), min(bt) if bt else None, anchor, checks


def partition_checks(key, A, d, cap, margin, beta, delta):
    cases = {p for a in range(d - 2) for p in charts.partitions(a)}
    require(
        set(ROWS[key]) == {"".join(map(str, p)) for p in cases},
        ("complete census", key, d),
    )
    prices = {p: ROWS[key]["".join(map(str, p))] for p in cases}
    return check_prices(key, A, cap, margin, beta, delta - 3 * D, prices, 0)


def excess_choices(dims, es, ms, v, loss, prices):
    if v or loss == 0:
        yield loss, 0
        return
    possible = [j for j, (d, m) in enumerate(zip(dims, ms)) if 2 <= m < d]
    for bits in product((0, 1), repeat=len(possible)):
        active = [j for j, b in zip(possible, bits) if b]
        extra = sum(es[j] * (dims[j] - ms[j]) for j in active)
        extra_cost = 2 * sum(prices[j] for j in active)
        yield min(loss, extra), extra_cost


def check_prices(key, A, cap, margin, beta, budget, prices, loss):
    """Check every local state against one global price per moment."""
    worst = None
    states = 0
    for p in sorted(prices):
        es = sorted(set(p))
        ds = [p.count(e) for e in es]
        row = prices[p]
        lam, vert, *coeffs = row
        require(all(type(t) is int for t in row), "integer prices")
        require(
            0 <= vert <= lam <= beta and all(t >= 0 for t in coeffs),
            ("shared excess", key, p),
        )
        idx = 0
        charges = []
        debts = [F(0)] * len(ds)
        base = lam * (budget - sum(p) * D)
        disc = {}

        def add(fn, intercept, slope):
            nonlocal idx, base
            v = coeffs[idx]
            idx += 1
            charges.append((v, fn))
            base += v * intercept
            for j, x in slope:
                debts[j] += v * x

        for j, dj in enumerate(ds):
            if dj > 1:
                disc[j] = coeffs[idx]
                add(
                    lambda s, j=j: s[j] * (s[j] - 1),
                    2 * dj * (dj - 1) * D,
                    [(j, 4 * (dj - 1))],
                )
            if dj == 1:
                add(lambda s, j=j: s[j], n - A + D, [(j, 1)])
                add(lambda s, j=j: s[j], cap, [(j, F(13, 5))])
            if dj == 2:
                add(lambda s, j=j: int(s[j] > 0), n - A + 2 * D, [(j, 1)])
        for j, k in combinations(range(len(ds)), 2):
            add(
                lambda s, j=j, k=k: 2 * ((s[j] * s[k] + 1) // 2),
                2 * ds[j] * ds[k] * D,
                [(j, 2 * ds[k]), (k, 2 * ds[j])],
            )
        require(idx == len(coeffs), "price vector")
        for j, e in enumerate(es):
            require(debts[j] <= e * lam, ("moment debt", key, p, j, debts[j], e * lam))
        minimum = None
        for v in range((len(margin) + 1) // 2 + 1):
            for s in product(*(range(dj + 1) for dj in ds)):
                contact = 2 * v + sum(x * e for x, e in zip(s, es))
                charge = vert * v + sum(cost * fn(s) for cost, fn in charges)
                for extra, cost in excess_choices(ds, es, s, v, loss, disc):
                    local = min(margin[: contact + extra + 1]) + charge + cost
                    minimum = local if minimum is None else min(minimum, local)
                    states += 1
        gap = minimum - base / n
        require(gap > 0, ("weighted contradiction", key, p, gap))
        worst = min(worst, (gap, p)) if worst is not None else (gap, p)
    return len(prices), states, worst


def top_index():
    """Extract each of the six possible first nonzero coefficients."""
    from probe_mca_eighth_integral_rows import table, solve, monomials

    tests = [
        ((1, 1, 1), 0, 11),
        ((0, 3, 0), 0, 11),
        ((2, 2, 0), 1, 10),
        ((3, 0, 1), 1, 10),
        ((4, 1, 0), 1, 10),
        ((6, 0, 0), 2, 8),
    ]
    require(set(monomials(6, 1, 0)) == {t[0] for t in tests}, "top coefficient census")
    deleted = set()
    count = 0
    den = 1
    for target, loss, cap in tests:
        require(
            14 - sum(target) <= cap and loss == {11: 0, 10: 1, 8: 2}[cap],
            "degree and contact",
        )
        for a in range(7):
            # Specialization at T=0 allows no loss.
            limit = 6 - sum(target) + a + (loss if a else 0)
            _, rows = table(6, 1, a, limit)
            allowed = {
                r: {m: v for m, v in col.items() if m not in deleted}
                for r, col in rows.items()
            }
            d, _ = solve(allowed, target)
            den = lcm(den, d)
            count += 1
        deleted.add(target)
    require(count == 42 and 6 % den == 0, ("chart denominators", count, den))
    print("top coefficient identities", count, "denominator", den, flush=True)


def verify_top14(rows, A, core, on, off):
    from eighth_top_prices import TOP14

    top_index()
    name, row, z, U = next(r for r in rows if r[0] == "E3x14")
    w, a, x, y, dl, dh, lo, hi, m, W, L, V, H, i, b = row
    require((w, a, z, dl, dh, lo, b) == (6, 1, 3, 14, 14, 14 * D, 5), "degree-14 row")
    margin, beta, anchor, count = tabulate(name, row, z, U, 185, 14, i, 0, A)
    require(
        anchor == 14 * D and hi <= 17 * D and set(TOP14) == {8, 10, 11}, "degree bounds"
    )
    total = states = 0
    for cap, loss in ((11, 0), (10, 1), (8, 2)):
        cases = {p for a in range(cap + 1) for p in charts.partitions(a)}
        require(set(TOP14[cap]) == cases, "all multiplicity partitions")
        sizes, s, poorest = check_prices(
            cap, A, core, margin, beta, cap * D, TOP14[cap], loss
        )
        print(
            "top coefficient group",
            cap,
            "loss",
            loss,
            "partitions",
            sizes,
            "states",
            s,
            "margin",
            int(poorest[0]),
            poorest[1],
            flush=True,
        )
        total += sizes
        states += s
    fee = min(
        c.mixed((y, dh, w), (H, V, W), True, L),
        c.combined_mixed((y, dh, w), (H, V, W), U, z),
    )
    require(off <= fee and on + fee + c.prefix((0, 0, 0)) <= c.B, "degree-14 fee")
    require((count, total, states) == (74, 401, 72695), "degree-14 census")
    print(
        "degree-14 ranks",
        count,
        "partitions",
        total,
        "states",
        states,
        "proper plus on",
        fee + on,
        flush=True,
    )
    return {(name, 14): ((185, y), fee, on)}


def verify(rows, A):
    require(A in (321850000, 321700000, 321600000), "certified eighth-rate parameters")
    expected = {
        321850000: (21, 4304, 374, 56377),
        321700000: (22, 4452, 374, 56377),
        321600000: (23, 4596, 374, 56377),
    }[A]
    local()
    cap, on, off = core(A)
    cert = {}
    ranks = parts = states = 0
    used = set()
    for name, row, z, U in rows:
        if name not in PROFILES:
            continue
        hmin, dlo, dhi, i, j, i0 = PROFILES[name]
        if name == "Q2high" and A == 321700000:
            dhi = 13
        if A == 321600000:
            if name == "Q2high":
                hmin, dhi, i, j = 95, 14, 1710, 285
            if name == "E3x":
                i, j = 40100, 2500
        w, a, x, y, dl, dh, lo, hi, m, W, L, V, H, old, b = row
        require(dl <= dlo <= dhi <= dh and (a == 2) == (i0 is None), "target shape")
        gg = (y, max(dh, w + 3), w)
        uu = (H, V, W)
        fee = c.mixed(gg, uu, a == 1, L if a == 1 else None)
        if a == 1:
            fee = min(fee, c.combined_mixed(gg, uu, U, z))
        require(
            off <= fee and on + fee + c.prefix((0, 0, 0)) <= c.B,
            ("charge", name, fee, on, off),
        )
        for d in range(dlo, dhi + 1):
            require(
                d - 2 <= (12 if A == 321600000 else 11) and (a == 2 or d - 3 <= 10),
                "coefficient cap",
            )
            margins, _, _, count = tabulate(name, row, z, U, hmin, d, i, j, A)
            require(min(margins) > 0, ("ordinary", name, d, min(margins)))
            ranks += count
            if i0 and d >= 3:
                key = name if name != "E6" else f"E6_{d}"
                used.add(key)
                table, beta, delta, count = tabulate(name, row, z, U, hmin, d, i0, 0, A)
                ranks += count
                size, checks, worst = partition_checks(
                    key, A, d, cap, table, beta, delta
                )
                parts += size
                states += checks
                print(
                    "weighted",
                    key,
                    size,
                    checks,
                    "margin",
                    int(worst[0]),
                    worst[1],
                    flush=True,
                )
            print(
                "ordinary",
                name,
                d,
                "minimum",
                min(margins),
                "fee plus on",
                fee + on,
                flush=True,
            )
            cert[name, d] = ((hmin, y), fee, on)
    require(used == set(ROWS), "all price tables used")
    require(
        (len(cert), ranks, parts, states) == expected,
        "coefficient census",
    )
    print(
        "certified coefficient alternatives",
        len(cert),
        "rank checks",
        ranks,
        "partitions",
        parts,
        "states",
        states,
        flush=True,
    )
    if A == 321600000:
        cert.update(verify_top14(rows, A, cap, on, off))
    return cert
