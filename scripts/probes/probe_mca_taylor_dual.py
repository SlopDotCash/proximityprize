#!/usr/bin/env python3
"""Eighth-rate Taylor direct costs and mixed fourth and fifth powers.

Use a fresh process. See mca-taylor-dual.md for the vertical-order
argument, the uniform cutoffs, and the applicability to assigned factors.
"""

from fractions import Fraction as F
from functools import cache
from itertools import combinations

import eighth_contact_sections as sections
import probe_mca_taylor_base_loci as taylor
import probe_retained_cascade as c

A = 321877181
ANCHOR = 321974000
REFERENCE = 321890000
D, N = c.D, c.n
LIMIT = 100000000


def configure():
    c.PROFILE = "dual"
    c.A = A
    c.PRIMARY_M = 66
    c.ENTRIES = ((3739, 158, 64), (1170, 57, 16), (560, 32, 10))
    c.AUX = c.AUXILIARIES = ((5487, 290, 119), (42750, 2877, 1200), (423500, 5275, 2112))
    c.TALL_START = 15*D
    old_uniform = c.uniform_profiles
    ordinary = c.complete_direct

    def uniform():
        result = []
        for name, m, w, h, last, combined, corners in old_uniform():
            if name == "TallLinear":
                h = 250000000
                corners = [(3, 3, 7, 9), (2, 2, 6, 15)]
            if name == "Short":
                h = 121500
            result.append((name, m, w, h, last, combined, corners))
        return result

    @cache
    def improved(h, d, w, a, z):
        total = ordinary(h, d, w, a, z)
        pre = c.prefix((h, d, w))
        return min(total, pre+taylor.proposed(c.k, A, h, d, w, a, total-pre))

    c.uniform_profiles = uniform
    c.complete_direct = improved
    rows = []
    for name, row, z, u in c.signed_profiles():
        if name == "Q1":
            row = (*row[:-2], 1773, row[-1])
        if name in ("J7", "K7"):
            row = (*row[:5], 8, row[6], 9*D, *row[8:])
        rows.append((name, row, z, u))
    shape = (346, 9, 6, 1, 3)
    c.require(improved(*shape) <= c.B < ordinary(*shape), "E1 direct switch")
    print("E1 degree nine direct switch", ordinary(*shape), improved(*shape))
    return rows


def moment_gap(a, row, part, raw):
    """The original off-core moment table on an actual multiplicity partition."""
    _, _, _, _, _, alpha, outside, _, beta, _, cap, _ = row
    es = sorted(set(part))
    ds = [part.count(e) for e in es]
    pairs = list(combinations(range(len(es)), 2))
    co = list(map(F, raw))
    diag, cross, lam = co[:len(es)], co[len(es):-2], co[-1]
    base = sum(x*(N-a+D if d == 1 else 2*d*(d-1)*D)
               for x, d in zip(diag, ds, strict=True))
    base += sum(x*2*ds[j]*ds[k]*D for (j, k), x in zip(pairs, cross, strict=True))
    base -= sections.offcore_saving(a, es, ds, diag, pairs, cross, lam)
    base += lam*(cap-sum(part)*D)
    tau = max(0, ANCHOR-a-alpha)
    return N-base-tau*max(F(N, outside), lam/beta)


def fifth_power(row, part):
    name, _, _, _, g0, alpha, _, _, beta, _, cap, _ = row
    c.require(name in ("E3", "E2d") and (g0, alpha, cap) == (5, 0, 8*D), "fifth case")
    extra = int(part == (1, 5))
    c.require(part == ((1, 5) if extra else (5,)), "fifth partition")
    floors = sections.WEIGHTED_FLOORS
    price = floors[4]
    need = 3-extra
    c.require(0 < price <= N*beta and len(floors) == 5, "excess price")
    # Outside H5's core, the other primitive factor adds at most one.
    # A larger vertical order already exceeds the required price.
    for g, charge in enumerate((*floors, 0)):
        for v in range(need+1):
            if g >= 4 and 2*v+extra < g:
                continue
            c.require(v*price+charge >= need*price, ("vertical order", part, g, v))
    # Use the second off-core bound twice, and the first once for (5).
    lower = (1-extra)*(A-D)+2*(2*A-3*D-F(A-2*D, 1024))
    c.require(1-extra+2 == need and 1-extra+4 <= 5, "core coefficients")
    c.require(lower-need*D == (5-extra-F(1, 512))*(A-2*D), "cancel the degree cap")
    gap = price*(lower-need*D)-N*(ANCHOR-A)
    c.require(gap > 0, ("fifth-power contradiction", name, part, gap))
    print(name, part, "vertical price gap", gap)


def fourth_power(row, part):
    name, _, _, _, g0, alpha, _, _, beta, _, cap, _ = row
    c.require(name in ("E3", "E2d") and (g0, alpha, cap) == (5, 0, 8*D), "fourth case")
    c.require(part.count(4) == 1 and sum(part) == 7, "residual primitive cubic")
    price = 1073741
    c.require(0 < price <= min(N*beta, *sections.WEIGHTED_FLOORS[:4]), "fourth price")
    # At g>=4 off the fourth-power core, 4 <= 2*v+3 forces v>=1.
    # m+4*u-D >= (2-1/1024)*(A-2*D)+2*u.
    lower = 2*A-3*D-F(A-2*D, 1024)
    c.require(lower-D == (2-F(1, 1024))*(A-2*D), "fourth power cancellation")
    gap = price*(lower-D)-N*(ANCHOR-A)
    c.require(gap > 0, ("fourth-power contradiction", name, part, gap))
    print(name, part, "vertical price gap", gap)


def partitions():
    e6 = next(r for r in sections.OFFCORE_ROWS if r[:2] == ("E6", 5))
    active = (*sections.OFFCORE_ROWS, ("E6", 4, *e6[2:]))
    checks = 0
    for row in active:
        name, degree, _, _, g0, alpha, _, defprice, beta, bd, _, ccap = row
        if name == "Q2":
            continue
        c.require(beta >= F(1, 1000), "coefficient excess slope")
        table = sections.ADJACENT_DUALS if bd == 4 else sections.DUALS
        c.require(set(table) == {p for d in range(bd+1) for p in sections.partitions(d)},
                  "full multiplicity range")
        gaps = []
        for part, raw in table.items():
            checks += 1
            gap = moment_gap(A, row, part, raw)
            if name in ("E3", "E2d") and part in ((5,), (1, 5)):
                fifth_power(row, part)
                if part == (1, 5):
                    c.require(gap < 0, "former (1,5) test must fail")
                    print(name, "former (1,5) gap", gap)
                continue
            if name in ("E3", "E2d") and 4 in part and sum(part) == 7:
                fourth_power(row, part)
                if part == (1, 1, 1, 4):
                    prev = moment_gap(321877579, row, part, raw)
                    c.require(prev < 0 < moment_gap(321877580, row, part, raw),
                              "former fourth-power partition boundary")
                    print(name, "former (1,1,1,4) at 321877579", prev)
                continue
            c.require(gap > 0, ("ordinary partition", name, degree, part, gap))
            gaps.append((gap, part))
        print(name, degree, "least ordinary partition gap", min(gaps))
        if name == "E6":
            penalty = (ANCHOR-A-alpha)*max(F(N, defprice), 1/beta)
            slack = (g0-1)*A-ccap-penalty
            c.require(slack > 0, "E6 ordinary coefficient")
            print("E6 degree", degree, "root slack", slack)
    c.require(checks == 182, "partition census")
    print("new partition comparisons", checks)


def coefficients(rows):
    c.require(c.MARKINGS["dual"] == REFERENCE and (N, D) == (sections.n, sections.D),
              "dual parameters")
    # All local identities and both contact schedules are independent
    # of A. Use the reference check, then recompute the global terms.
    cert = sections.verify(REFERENCE, rows, c.population, c.plainrank, c.compact_rank,
                           c.mixed, c.combined_mixed, c.direct_limit, offcore=True,
                           weighted=False, dual=True, prime=c.P)
    partitions()
    sections.q2_full_contact_checks(A, c.P, rows, c.population, c.plainrank)
    sections.two_root_checks(rows, c.population, c.compact_rank, c.mixed, c.P, A)
    c.require(A > 2*D and 1000*(ANCHOR-A) <= LIMIT, "excess cap")
    c.require(18*D+LIMIT < c.P and (2*D+2)*(A-D) >= N, "descent guards")
    on = 558*((4*D+2)*9-2*D)+9*(N-A+1)
    off = 1023*(2*D+2)+(N-A+1)
    c.require(on+off < 3000000000000, "coefficient fees")
    print("new on/off split", on, off, on+off)
    for key, (interval, fee, prior) in cert.items():
        c.require(on+off <= fee, ("split paid", key))
        if key[0] in ("E3", "E2d"):
            c.require(prior > 0, "two-root proper section needs the additional on charge")
            cert[key] = interval, fee, on
            print("two-root proper plus on", key, fee+on)
        else:
            c.require(prior == 0, "unchanged section")
    return cert


def e1_boundary(rows):
    row, z, u = next((r, z, u) for name, r, z, u in rows if name == "E1")
    w, a, _, _, _, _, lo, _, m, W, L, V, H, i, b = row
    h, d, g = 347, 9, 5
    c.require(c.direct_limit(d, w, a, z) == h-1 and b == g, "E1 boundary case")
    source, j = c.population(W, L, V, H, u)
    shifted, k = c.population(W-w, L-a, V-d, H-h, u-z)
    dim = source-shifted
    loss = c.compact_rank(m, W, L, H, u)-c.compact_rank(m-g, W-w, L-a, H-h, u-z)
    margin = dim*((m+4*i)*A-i*(lo-D))+shifted*lo-D*(j-k)-N*loss
    c.require(0 < margin < (m+4*i)*dim, "E1 threshold")
    print("E1 last surplus", F(margin, m*dim), "one step below", F(margin-(m+4*i)*dim, m*dim))


def main():
    taylor.controls()
    rows = configure()
    cert = coefficients(rows)
    e1_boundary(rows)
    caps, uniform = c.check_uniform()
    fees = []
    checks = 0
    for name, row, z, u in rows:
        count, fee = c.check_signed(name, row, z, u, cert)
        checks += count
        fees.append(fee)
    counts, peak = c.check_coverage(caps, rows, fees)
    c.require(sum(counts) == 183828 and uniform == 16, "shape and source census")
    c.require(peak[0] <= c.B, "global budget")
    print("uniform", uniform, "signed or coefficient checks", checks)
    print("PASS agreements", A, "safe errors", N-A, "first failure at least", N-A+1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
