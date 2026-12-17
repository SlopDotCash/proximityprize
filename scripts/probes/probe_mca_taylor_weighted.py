#!/usr/bin/env python3
"""Combine Taylor height intervals with weighted contacts at eighth rate.

The two height endpoints have different baseline and contact prices. Apply
the weighted-site argument after clearing its variable denominator. See
mca-taylor-base-loci.md. Use a fresh process for each cascade profile.
"""

from fractions import Fraction as F
from functools import cache
from math import comb

import eighth_contact_sections as sections
import probe_mca_taylor_base_loci as taylor
import probe_mca_taylor_offcore as offcore
import probe_retained_cascade as c

A = 321904828
REFERENCE = 321904953
GAMMA = F(123977, 10**8)
FLOORS = (13778000, 9116000, 5423000, 2685000)


def configure():
    c.PROFILE = "weighted"
    c.A = A
    c.PRIMARY_M = 66
    c.ENTRIES = ((3620, 158, 64), (1170, 57, 16), (560, 32, 10))
    c.AUX = c.AUXILIARIES = ((5354, 290, 119), (42750, 2878, 1200), (381850, 5276, 2112))
    c.TALL_START = 15*c.D
    ordinary = c.complete_direct

    @cache
    def improved(h, d, w, a, z):
        total = ordinary(h, d, w, a, z)
        pre = c.prefix((h, d, w))
        return min(total, pre + taylor.proposed(c.k, A, h, d, w, a, total-pre))

    c.complete_direct = improved
    shape = (264, 11, 6, 1, 3)
    c.require(improved(*shape) <= c.B < ordinary(*shape), "E3 direct switch")
    print("E3 height 264, previous and Taylor bills", ordinary(*shape), improved(*shape))


def weighted_endpoint(alpha, price, on, fee):
    n, D = c.n, c.D
    r, height = 10**6, 10**13
    b = 4*r
    layers = (b+1)*(height+1)-b*(b+1)//2
    moment = (height+1)*b*(b+1)//2-b*(b+1)*(2*b+1)//6
    single = (height+1)*comb(r+1, 2)
    extra = (height+1)*comb(b+1, 2)-single
    # Scale by the positive denominator of v. Each comparison is now
    # affine in (alpha, price), so both endpoints suffice for all heights.
    gap = n*GAMMA-price
    gain = 3*layers*r-extra
    c.require(gap > 0 and gain > 0 and b <= height, "positive multipliers")
    for g, cost in enumerate((*FLOORS, price, 0)):
        for hit in (0, 1):
            deficit = max(0, 4-max(0, g-1))
            change = 3*layers*r*hit-extra if g < 5 else 0
            c.require(gap*change + gain*cost >= gain*n*GAMMA*hit*deficit,
                      ("weighted local inequality", g, hit))

    def surplus(a):
        base = layers*r*a-D*moment-n*single
        return gap*base + gain*n*(GAMMA*(4*a-9*D)-(offcore.ANCHOR-a-alpha))

    c.require(surplus(A) > 0, "weighted dimension")
    if (alpha, price) == offcore.ROOTS["E3", 11][1]:
        c.require(surplus(A-1) <= 0, "one-step control")
    coeff = (4*D+2)*b-2*D
    off = height*coeff+b*(n-A+1)
    c.require(coeff*(A-D) >= n and b*(A+D)-1 < c.P, "weighted descent")
    c.require(on+off <= fee, "weighted family fee")
    print("scaled surplus", alpha, price, surplus(A), "on/off/total", on, off, on+off)


def coefficients(rows):
    c.require((c.n, c.D) == (sections.n, sections.D), "coefficient parameters")
    c.require(c.MARKINGS["weighted"] == REFERENCE and sections.WEIGHTED_SLOPE == GAMMA,
              "weighted reference")
    # This replays the six contact schedules at the common anchor and
    # checks all reference coefficient arguments. Repeat the global tests
    # at the new A, changing only the last ordinary E3/E2d argument.
    cert = sections.verify(REFERENCE, rows, c.population, c.plainrank, c.compact_rank,
                           c.mixed, c.combined_mixed, c.direct_limit,
                           offcore=True, weighted=True, prime=c.P)
    sections.q2_full_contact_checks(A, c.P, rows, c.population, c.plainrank)
    sections.joint_budget_checks(A, sections.OFFCORE_ROWS, offcore=True, weighted=True, dual=False)
    c.require(A > 2*c.D and c.P > 18*c.D+70000000, "site and characteristic guards")
    c.require((offcore.ANCHOR-A)*1000 <= 70000000, "coefficient excess")
    on = 558*((4*c.D+2)*9-2*c.D)+9*(c.n-A+1)
    off = 1023*(2*c.D+2)+(c.n-A+1)
    c.require((2*c.D+2)*(A-c.D) >= c.n and on+off < 3000000000000, "family prices")
    print("updated unweighted split", on, off, on+off)
    for key, (_, fee, extra) in cert.items():
        c.require(extra == 0, ("unexpected two-root fee", key))
        c.require(on+off <= fee, ("actual coefficient tariff", key))
    count = 0
    for key, (first, left, right) in offcore.ROOTS.items():
        name, d = key
        [row] = [r for r in sections.OFFCORE_ROWS if r[:2] == key]
        _, _, low, hs, g0, _, _, _, _, _, _, ccap = row
        c.require(first == c.direct_limit(d, 6, 1, 3)+1, ("Taylor boundary", name))
        c.require(hs[0] <= first <= hs[1] == 560, "residual interval")
        c.require((g0, ccap) == (5, 9*c.D), "ordinary coefficient cap")
        fee = cert[key][1]
        cert[key] = ((first, 560), *cert[key][1:])
        for h, (alpha, price) in ((first, left), (560, right)):
            # Contacts 0..3 use the anchor's weighted floors after a
            # uniform subtraction. The endpoint replay gives the stronger
            # fourth column and the baseline through the full zero tail.
            for g, floor in enumerate(FLOORS):
                c.require(sections.WEIGHTED_FLOORS[g] >= alpha+floor, "low floor")
            count += offcore.endpoint_prices(rows, key, low, h, alpha, price, GAMMA)
            weighted_endpoint(alpha, price, on, fee)
    c.require(count == 124, ("revised contact checks", count))
    print("updated endpoint/contact checks", count)
    return cert


def main():
    taylor.controls()
    configure()
    rows = c.signed_profiles()
    cert = coefficients(rows)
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
    print("PASS agreements", A, "safe errors", c.n-A, "first failure at least", c.n-A+1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
