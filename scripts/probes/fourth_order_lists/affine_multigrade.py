"""Exact signed-quotient engine for multiple actual gradings and contact schedules.

The only executable dependency is the checked-in exact cone counter. New
certificates supply explicit finite supports; no external code or report data
are used by the verifier. See multigrade-contact.md for the proof boundary.
"""

from fractions import Fraction
from functools import cache
from itertools import product
from math import ceil, comb, prod

if __package__:
    from . import flag_count_722349 as fc
else:
    import flag_count_722349 as fc

N, D = 2**30, 2**29 - 1
P_BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = P_BLS // 2**128
REMAINING = 146759943553630590310599705471681762236
b0, i, j, s, r, ell = (fc.LinearForm(e + (0,)) for e in fc.IDENTITY)
x = i + j + s + r
t = b0 + x
p = i + 2 * j + 3 * s + 4 * r


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


@cache
def moments(W, V, c, tilts, k):
    box = [(0, V), (0, W), (0, W), (0, W), (0, c), (1, max(V, W, 1))]
    cuts = [t - V, p - W] + [al * t + be * x - h for al, be, h in tilts]
    return tuple(fc.count(box, cuts + [ell - z], k) for z in (1, t, p))


@cache
def rank(order, W, V, c, tilts, k):
    return fc.rank(order, W, V, c, tilts, k)[2]


def support_guard(W, V, c, tilts):
    require(0 <= 4 * c <= W <= V < D + 1 - 2600, "support caps")
    require(all(al >= 0 and be > 0 and h >= al * V for al, be, h in tilts), "grade cap")


def raw(A, d, q, grades, spec, k=101):
    """spec=(W,V,c,b,rho,((alpha,beta,cap),...))."""
    W, V, c, b, rho, tilts = spec
    w = 11
    G = d + w
    require(
        722000000 <= A <= N and 6 * A >= N and 10 * (A - D - 1) >= N, "marking range"
    )
    require(
        d >= w + 1 and q in (1, 2) and len(grades) == len(tilts), "residual parameters"
    )
    require(
        all(
            al * d <= grade <= al * d + be * w
            for (al, be, h), grade in zip(tilts, grades)
        ),
        "actual grade range",
    )
    mt = tuple((al, be, h - grade) for (al, be, h), grade in zip(tilts, grades))
    support_guard(W, V, c, tilts)
    support_guard(W - w, V - d, c - q, mt)
    require(rho >= 0 and b > (rho + 1) * G, "positive orders")
    Z, T, U = moments(W, V, c, tilts, k)
    Y, tt, uu = moments(W - w, V - d, c - q, mt, k)
    z = Z - Y
    sigma = Y - rho * z
    require(z > 0 and sigma >= 0, "positive quotient dimension and nonnegative excess")
    orders = tuple(b - rho * g for g in range(G + 1))
    require(
        all(m > g for g, m in enumerate(orders)) and max(orders) * N + 5 < BUDGET,
        "local orders",
    )
    costs = tuple(
        rank(m, W, V, c, tilts, k) - rank(m - g, W - w, V - d, c - q, mt, k)
        for g, m in enumerate(orders)
    )
    delta = d * D - w
    B = delta + A - D + 4
    left = (A * b - rho * B) * z - D * (T - tt) + U - uu + delta * Y
    charge = ceil(
        Fraction(8, 3) * (D + 81) ** 3 * Fraction(fc.phi288(d, 12, d, 11, V, W), 288)
    )
    require(charge < REMAINING < BUDGET < P_BLS, "population and characteristic")
    return {
        "degree": d,
        "q": q,
        "grades": grades,
        "spec": spec,
        "Z": Z,
        "T": T,
        "U": U,
        "Y": Y,
        "Tprime": tt,
        "Uprime": uu,
        "z": z,
        "left": left,
        "sigma": sigma,
        "costs": costs,
        "base_slope": (b - rho) * z,
        "charge": charge,
    }


def priced(A, row):
    costs = row["costs"]
    cap = row["sigma"]
    M = max(costs)
    # All breakpoints of the upper envelope are included, even if the cost
    # table is not concave. Admissibility is checked against every contact.
    prices = {Fraction(0), Fraction(cap)}
    for g in range(len(costs)):
        for h in range(g + 1, len(costs)):
            lam = Fraction(costs[h] - costs[g], h - g)
            if 0 <= lam <= cap:
                prices.add(lam)
    delta = row["degree"] * D - 11
    B = delta + A - D + 4
    out = []
    for lam in sorted(prices):
        Mt = max(C - lam * g for g, C in enumerate(costs))
        surplus = row["left"] - ((N - A) * M + A * Mt + lam * B)
        slope = row["base_slope"] + M - Mt - lam
        require(slope > 0, "marking slope")
        endpoint = A - surplus // slope + (surplus % slope == 0)
        out.append(
            {
                "price": lam,
                "M": M,
                "Mt": Mt,
                "surplus": surplus,
                "slope": slope,
                "endpoint": endpoint,
                "contacts": tuple(g for g, C in enumerate(costs) if C - lam * g == Mt),
            }
        )
    ans = min(out, key=lambda v: (v["endpoint"], v["price"]))
    require(ans["surplus"] > 0, "strict comparison at reference marking")
    return ans


def checked(A, d, q, grades, spec):
    row = raw(A, d, q, grades, spec, 101)
    require(row == raw(A, d, q, grades, spec, 100003), "two exact cone specializations")
    return {**row, "priced": priced(A, row)}


def direct(order, W, V, c, tilts):
    Z = T = U = R = 0
    for bb, ii, jj, ss, rr in product(
        range(V + 1), range(W + 1), range(W // 2 + 1), range(W // 3 + 1), range(c + 1)
    ):
        xx = ii + jj + ss + rr
        tt = bb + xx
        pp = ii + 2 * jj + 3 * ss + 4 * rr
        if tt > V or pp > W or any(al * tt + be * xx > h for al, be, h in tilts):
            continue
        Z += 1
        T += tt
        U += pp
        gain = 0
        for delta in range(1, 4 * bb + 1):
            u = max((delta + 3) // 4, (delta - (c - rr) + 2) // 3)
            v = max(0, (delta - ii - u + 2) // 3, (delta - ii - u - (c - rr) + 1) // 2)
            g = max(0, delta - ii - jj - (W - pp))
            if (
                u <= bb
                and all(al * tt + be * (xx + u) <= h for al, be, h in tilts)
                and g <= min(ss, c - rr)
                and u + v + g <= W - pp
            ):
                gain = delta
        R += max(0, order - bb - gain)
    return Z, T, U, R


def matrix_rank(order, W, V, c, tilts, prime):
    exps = [
        e
        for e in product(range(V + 1), repeat=5)
        if sum(e) <= V
        and sum(j * e[j] for j in range(5)) <= W
        and e[4] <= c
        and all(al * sum(e) + be * sum(e[1:]) <= h for al, be, h in tilts)
    ]
    basis = {}
    result = 0
    for e in exps:
        terms = {}
        for ks in product(*(range(v + 1) for v in e[1:])):
            power = e[0] + sum(ks)
            out = (
                e[0] + e[1] - ks[0],
                ks[0] + e[2] - ks[1],
                ks[1] + e[3] - ks[2],
                ks[2] + e[4] - ks[3],
                ks[3],
            )
            coefficient = prod(comb(v, k) for v, k in zip(e[1:], ks)) % prime
            if coefficient:
                terms[(out, power)] = coefficient
        for level in range(order):
            col = {
                (out, p + level): v
                for (out, p), v in terms.items()
                if p + level < order
            }
            while col:
                pivot = min(col)
                if pivot not in basis:
                    inv = pow(col[pivot], -1, prime)
                    basis[pivot] = {key: v * inv % prime for key, v in col.items()}
                    result += 1
                    break
                scale = col[pivot]
                for key, v in basis[pivot].items():
                    nv = (col.get(key, 0) - scale * v) % prime
                    if nv:
                        col[key] = nv
                    elif key in col:
                        del col[key]
    return result


def controls():
    direct_count = matrix_count = 0
    for V, W, c, order in product((2, 3), (3, 5), (0, 1), (2, 4)):
        for h, H in product((V, V + 1, 2 * V), (3 * V, 3 * V + 1, 5 * V)):
            tilts = ((1, 1, h), (3, 2, H))
            expected = direct(order, W, V, c, tilts)
            for k in (101, 100003):
                require(
                    (*moments(W, V, c, tilts, k), rank(order, W, V, c, tilts, k))
                    == expected,
                    "direct multigrade control",
                )
            direct_count += 1
            for prime in (2, 3, 101):
                require(
                    matrix_rank(order, W, V, c, tilts, prime) == expected[3],
                    "independent multigrade matrix",
                )
                matrix_count += 1
    # Both cuts are genuinely active: (t,x)=(7,6) violates only t+x<=12,
    # while (10,2) violates only 3t+2x<=33, with weight at most seven.
    for order in (4, 8):
        W, V, c, tilts = 7, 10, 1, ((1, 1, 12), (3, 2, 33))
        expected = direct(order, W, V, c, tilts)
        for k in (101, 100003):
            require(
                (*moments(W, V, c, tilts, k), rank(order, W, V, c, tilts, k))
                == expected,
                "two active cuts direct",
            )
        direct_count += 1
        for prime in (2, 3, 101):
            require(
                matrix_rank(order, W, V, c, tilts, prime) == expected[3],
                "two active cuts matrix",
            )
            matrix_count += 1
    require((direct_count, matrix_count) == (146, 438), "control coverage")
    return {"direct": direct_count, "matrices": matrix_count}


def json_default(v):
    if isinstance(v, Fraction):
        return {"numerator": v.numerator, "denominator": v.denominator}
    raise TypeError(type(v).__name__)
