"""Exact arithmetic for the branch and mask arguments in contact-observable.md.

Run with python3 -B -m scripts.probes.fourth_order_lists.contact_observable.
No claim of unconditional determinant nonvanishing or of a list endpoint.
"""

import argparse
import json
from fractions import Fraction as F
from math import ceil, comb, factorial, prod
from pathlib import Path

from . import affine_degree_schedule as af
from . import separant_ladder as ladder
from .contact_histogram import D, HITS, N, REGULAR, RETUNED, TILTED, dual, require


def rising(x, n):
    return prod((x + i for i in range(n)), start=F(1))


def determinant(a, p=None):
    """Elimination over Q or a supplied prime field, independent of the formulas."""
    def reduce(x):
        return x % p if p else F(x)

    def field(x):
        if p:
            return x.numerator * pow(x.denominator, -1, p) % p
        return F(x)

    a = [[field(x) for x in row] for row in a]
    d = 1
    for i in range(len(a)):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            d = -d
        d = reduce(d * a[i][i])
        inv = pow(a[i][i], -1, p) if p else 1 / a[i][i]
        for row in a[i + 1:]:
            t = reduce(row[i] * inv)
            for k in range(i, len(a)):
                row[k] = reduce(row[k] - t * a[i][k])
    return d


def product_det(m, b):
    a = F(1, 2)
    return prod((factorial(i) * rising(a, i) * rising(b - a, i)
                 / rising(b, m + i - 1) for i in range(m)), start=F(1))


def moments():
    tests = 0
    for h in range(6):
        b, a = h + 1, F(1, 2)
        v = [F(1)]
        for i in range(66):
            v.append(v[-1] * (a + i) / (b + i))
        for m in (1, 2, 3, 4, 7, 8, 13, 21, 33):
            d = product_det(m, b)
            scale = (b - a) * (b - a + 1) / (b * (b + 1))
            first = scale ** (m - 1) * product_det(m - 1, b + 2)
            if h == 0:
                require(all(x == F(comb(2*i, i), 4**i) for i, x in enumerate(v)),
                        "arcsine moments")
                require(d == F(1, 2**((m-1)*(2*m-1))) and first == (2*m-1)*d,
                        "unshifted closed formulas")
            if h == 1:
                require(d == F(1, 4**(m*(m-1))) and first == m*(4*m*m-1)*d/3,
                        "shift-one formulas")
            for p in (None, 97, 65537, af.P_BLS):
                require(p is None or p > 2*h+2*m+3, "finite characteristic")
                for t in (0, 1, -2):
                    check = determinant([[v[i+j] + t for j in range(m)]
                                         for i in range(m)], p)
                    value = d + t * first
                    if p:
                        value = value.numerator * pow(value.denominator, -1, p) % p
                    require(check == value, ("moment determinant", h, m, p, t))
                    tests += 1
    return tests


def examples():
    # H = z² − Y₃ − X. In t²=τ solve d(S²)/dτ = 4 + 8 S, S/t = 2 + ...
    s = [F(0), F(2)]
    for k in range(3, 6):
        s.append((16*s[k-2]/k - sum(s[i]*s[k-i] for i in range(2, k-1)))/4)
    inv = [F(1, 2)]
    for i in range(1, 4):
        inv.append(-sum(s[j+1]*inv[i-j] for j in range(1, i+1))/2)
    for c in (18, F(4, 3)):
        # Coefficients of t² (2/S²+(4−c)/S).
        g = [2*sum(inv[j]*inv[i-j] for j in range(i+1)) +
             ((4-c)*inv[i-1] if i else 0) for i in range(4)]
        require(g[0] == F(1, 2) and g[1] == 4*(F(1, 6)-F(c, 8)), "branch residue")
        if c == F(4, 3):
            require(g[1] == 0 and g[3] != 0, "first surviving fractional term")
            shifted = str(g[3])
    # H = z² − Y₂, with Y₃(0)=1/12. Then d²(S²)/dτ² = 24 S.
    # Coefficient of τ^(5/2) in S² and of τ^(1/2) in D log S.
    a = 24 / (F(5, 2)*F(3, 2))
    require(3*a/4 == F(24, 5), "v=0 simple branch")
    # H=z²-X, H=z²-X³ and H=z²-Y₃ all give geometric Taylor sequences.
    for c, x in ((F(1, 2), 7), (F(3, 2), 7), (F(4-18, 4), 2)):
        v = [c*(-1)**i / x**(i+1) for i in range(12)]
        require(all(v[i]*v[i+2] == v[i+1]**2 for i in range(10)), "rank one")
    # Repeated jet divisor H=z²-Y₃³. On the normalization Y₃=w² and z=w³,
    # the Taylor series for w satisfies w'=2w². F_c=(6-3c/2)w.
    v = [F(3)]
    for i in range(12):
        v.append(2*sum(v[j]*v[i-j] for j in range(i+1))/(i+1))
    require(all(v[i]*v[i+2] == v[i+1]**2 for i in range(11)), "triple divisor")
    # Orders (16,1) and (16,2) have different sums and the same first coordinate.
    # An individual logarithmic derivative can remove both predicted residues.
    points = [(16, 1), (16, 2)]
    require(len({i+j for i, j in points}) == 2 and all(i == 16 for i, _ in points),
            "factor residues")
    return shifted


def divisor_constraints(marked, heights, budget):
    """Exact defect split for a histogram refined by all separant orders.

    Each key consists of the order of H and a tuple of factor orders.
    The budget is the weighted cap Δ-D+4 on the whole separant.
    """
    require(all(n >= 0 and g >= 0 and min(h) >= 0 and len(h) == len(heights)
                for (g, h), n in marked.items()), "divisor profile")
    u = budget - sum((g-1)*n for (g, _), n in marked.items())
    defects = [1 + sum(h) - g for g, h in marked]
    unpaid = [b - sum(h[i]*n for (_, h), n in marked.items())
              for i, b in enumerate(heights)]
    gap = budget - sum(heights)
    require(gap + sum(unpaid) + sum(a*n for a, n in zip(defects, marked.values())) == u,
            "exact allowance split")
    return u, min(gap, *defects, *unpaid) >= 0


def divisor_controls():
    # The retuned predecessor is feasible even with one separant factor.
    A = RETUNED - 1
    B = 24*D - 7
    low = 18*A - B
    require(low == 116394121, "predecessor population")
    single = {(18, (17,)): low, (19, (18,)): A-low}
    require(divisor_constraints(single, [B], B) == (0, True), "one factor")
    # The aggregate still fits after splitting, but the first factor is overdrawn.
    split = {(18, (16, 1)): low, (19, (16, 2)): A-low}
    require(divisor_constraints(split, [16*A-1, B-16*A+1], B) == (0, False),
            "individual divisor obstruction")
    require(divisor_constraints(split, [16*A, B-16*A], B) == (0, True),
            "exact individual budgets")


def window_checks():
    # Q=1 permits a numerator of degree u-1. Include an empty locator,
    # a missed prediction, an unpredicted high contact and a pole of Q.
    checks = 0
    for u in (1, 2, 4):
        for qdeg in (0, u):
            for marks in (set(), {1, 2}, {2, 3, 4}, {1, 2, 3, 4}):
                g = {1: 18, 2: 19, 3: 20, 4: 17}
                for masked in (False, True):
                    predicted = {a for a in g if g[a] < 19 and masked}
                    residues = {a: (g[a]-19)*(int(a in marks)-int(a in predicted)) for a in g}
                    L = u + sum(t != 0 for t in residues.values())
                    size = 4*L+2
                    # Q=(1+X)^qdeg, Q3=X^(u−1).
                    b = [F(qdeg*(-1)**i) for i in range(size)]
                    for i in range(u-1, size):
                        j = i-u+1
                        b[i] += 18*(-1)**j*(comb(qdeg+j-1, j) if qdeg else int(j == 0))
                    for i in range(size):
                        b[i] -= sum(F(t, a**(i+1)) for a, t in residues.items())
                    den = [F(comb(qdeg, i)) for i in range(qdeg+1)]
                    for a, t in residues.items():
                        if t:
                            den = [x-a*y for x, y in zip([0]+den, den+[0])]
                    require(len(den) <= L+1 and den[0] != 0, "denominator")
                    require(all(sum(d*b[i-j] for j, d in enumerate(den)) == 0
                                for i in range(L, size)), "padded recurrence")
                    checks += 1
    return checks


def masked_rank_control(L):
    """H=z²−X has contact zero everywhere. Subtract −19 at each site."""
    require(N+1 < L < 2*L, "masked rational degree vs production window")
    for sites in ((1, 3, 4), (0, 1, 3, 4)):
        # Expand at X=7. Count the pole at zero twice if it is a grid site.
        poles = [(0, F(1, 2))] + [(x, F(19)) for x in sites]
        bound = len(sites)+1
        m = 2*(bound+1)
        seq = [sum(r * F((-1)**i, (7-x)**(i+1)) for x, r in poles)
               for i in range(2*m-1)]
        den = [1]
        for x, _ in poles:
            den = [(7-x)*a+b for a, b in zip(den+[0], [0]+den, strict=True)]
        require(len(den) == bound+1 and den[0] != 0, "masked denominator")
        require(all(sum(c*seq[i-j] for j, c in enumerate(den)) == 0
                    for i in range(bound, len(seq))), "masked degree recurrence")
        def minor(r):
            return determinant([[seq[i+j] for j in range(r)] for i in range(r)])
        rank = len(set(sites) | {0})
        require(minor(rank) != 0 and minor(rank+1) == minor(m) == 0, "masked rank")
    return dict(equation="z^2-X", rank_bound=N+1, matrix_size=2*L, small_grids=2)


def counts():
    k = D+1
    q, w, d, grade = 2, 11, 25, 32
    W, V, c, h, b, rho = af.schedule(d, q, grade)
    rows = [af.comparison(HITS, d, q, grade, h, p, rho, b, (W, V, c))
            for p in (101, 100003)]
    require(rows[0] == rows[1], "independent cone specializations")
    row = dual(rows[0], HITS, d, rho, b)
    hp = row["histogram"]
    C = hp["price"]
    require(hp["scale"] == 1 and hp["offset"] == 19*C and C > 0, "price")
    require(row["worst_contacts"] == [19], "mode")
    loss = [(max(row["debits"]) - t)//N for t in row["debits"]]
    Z = rho * row["z"]
    require(all(x >= C*max(0, 19-i) for i, x in enumerate(loss)), "mask losses")
    E = ladder.ladder(d, w, q)
    companion = ceil(F(8, 3)*(k+80)**3*F(af.fc.phi288(d, w+1, d, w, V, W), 288))
    require(E == F(130832, 3) and companion < REGULAR, "degree and cofactor")

    def charge(level):
        return companion + ceil(E*(k+4)**3*level)

    maxL = int((REGULAR-1-companion)//(4*E*(k+4)**3))
    require(charge(4*maxL) < REGULAR <= charge(4*(maxL+1)), "strict reserve")
    S = row["surplus"]
    slope = row["denominator"]
    first = HITS - (S+C*(maxL+1)-1)//slope
    # Strict u<U in the controls, rounded up to even U in the four-block test.
    available = int((REGULAR-1-companion)//(E*(k+4)**3))
    scalar_U, block_U = (available-2)//8, 2*((available-4)//15)
    require(charge(8*scalar_U+2) < REGULAR <= charge(8*(scalar_U+1)+2), "scalar fee")
    require(charge(15*block_U//2+4) < REGULAR <= charge(15*(block_U+2)//2+4), "block fee")
    scalar_first = HITS - (S+(Z+C)*scalar_U-1)//slope
    block_first = HITS - (S+(Z+C)*block_U-1)//slope
    report = dict(price=C, unused=Z, E=str(E), cofactor=companion, maxL=maxL,
                  first_conditional_marking=first, scalar_first=scalar_first,
                  block_first=block_first, cases=[])
    for A in (HITS, HITS-1, first, first-1, TILTED, scalar_first, scalar_first-1,
              block_first, block_first-1, 722000000):
        margin = S + (A-HITS)*slope
        L = max(0, -margin//C)
        # Original controls require u<U, with U even in the four-block proof.
        U = max(1, -margin//(Z+C) + 1)
        Ueven = U + U % 2
        L = min(L, N + U - 1)
        require(16*max(Ueven, L)+200 < af.P_BLS, "Taylor range")
        require(margin+(Z+C)*U > 0 and (margin+C*(L+1) > 0 or L >= N+U-1),
                "complementary cut")
        case = dict(hits=A, margin=margin, L=L, U=U, even_U=Ueven,
                    masked=charge(4*L), shifted=charge(4*L+2) if L else companion,
                    scalar=charge(8*U+2), four_block=charge(15*Ueven//2+4))
        require((case["masked"] < REGULAR) == (A >= first), "masked cutoff")
        require((case["scalar"] < REGULAR) == (A >= scalar_first), "scalar cutoff")
        require((case["four_block"] < REGULAR) == (A >= block_first), "block cutoff")
        if A in (HITS-1, 722000000):
            # A family of marginal counts, not an assertion of realizable lists.
            gap = 19*A - (25*D-11 + A-D+4)
            u = 30 if A == HITS-1 else 10**7
            lo = gap + u
            require(0 < lo < A < N and lo+F((A-lo)**2, N-lo) < D, "occupancy")
            require(margin+(Z+C)*u < 0 and charge(4*(lo+u)) >= REGULAR, "obstruction")
            case["unmasked_example"] = dict(low=lo, u=u, unmasked=charge(4*(lo+u)))
        if A == 722000000:
            case["masked_rank_control"] = masked_rank_control(L)
            missed = 10**7
            low = lo + missed
            require(F(lo**2, low) + F((A-lo)**2, N-low) <= D, "mixed occupancy")
            require(margin + (Z+C)*u + C*missed < 0, "missed low sites")
            require(min(charge(4*(u+missed)), charge(8*u), charge(15*u//2)) >= REGULAR,
                    "all three schedules fail on the relaxed data")
            case["masked_example"] = dict(low=low, missed=missed, u=u,
                                           masked=charge(4*(u+missed)))
        report["cases"].append(case)
    require(first == 722296671, "masked support endpoint")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    require(__debug__, "Inherited cone and ladder checks need assertions")
    divisor_controls()
    result = dict(determinants=moments(), shifted_term=examples(),
                  window_checks=window_checks(), counts=counts())
    print(json.dumps(result, indent=2))
    if args.report:
        args.report.write_text(json.dumps(result, indent=2)+"\n")


if __name__ == "__main__":
    main()
