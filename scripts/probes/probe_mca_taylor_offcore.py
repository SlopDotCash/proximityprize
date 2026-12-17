#!/usr/bin/env python3
"""Taylor direct prices and height-dependent root costs at eighth rate.

Run once per interpreter. Reuse the exact off-core contact and lattice
verifiers, with independent checks for every agreement-dependent change.
See mca-taylor-base-loci.md for the interpolation between height endpoints.
"""

from fractions import Fraction as F
from functools import cache
from math import ceil

import eighth_contact_sections as sections
import probe_mca_taylor_base_loci as taylor
import probe_retained_cascade as c

A = 321908073
ANCHOR = 321974000
REFERENCE = 321908206
# Row, jet degree -> (first residual height, (alpha, deficit price) at
# that height, (alpha, deficit price) at 560). The off-contact price is
# 858000 in each of these two rows.
ROOTS = {
    ("E3", 11): (265, (F(115, 2), 887723), (418, 886276)),
    ("E2d", 10): (300, (500, 886800), (500, 886800)),
}


def configure():
    c.PROFILE = "offcore"
    c.A = A
    c.PRIMARY_M = 66
    c.ENTRIES = ((3607, 158, 64), (1170, 57, 16), (560, 32, 10))
    c.AUX = c.AUXILIARIES = ((5338, 290, 119), (42750, 2878, 1200), (377560, 5276, 2112))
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


def endpoint_prices(rows, key, low, h, alpha, price, beta):
    name, d = key
    [(_, row, z, U)] = [r for r in rows if r[0] == name]
    w, a, _, y, dl, dh, lo, hi, m, W, L, V, H, i, b = row
    c.require((w, a, z, b, y) == (6, 1, 3, 5, 560), "root geometry")
    c.require(dl <= d <= dh and low == max(lo, d*c.D, 4*c.D+3) <= hi, "root range")
    c.require(H-y >= max(V, m+b*i+W) and i > 0, "affine chamber")
    N, J = c.population(W, L, V, H, U)
    P, K = c.population(W-w, L-a, V-d, H-h, U-z)
    dim = N-P
    den = (m+4*i)*dim
    c.require(dim > 0 and P-i*dim >= beta*den, "positive excess slope")
    c.require(0 < price <= c.n*beta and 0 <= alpha < ANCHOR-A, "shared excess")
    count = 0
    for g in range(b+ceil(F(m, i))+1):
        q = m+(b-g)*i
        loss = c.compact_rank(q, W, L, H, U)-c.compact_rank(q-g, W-w, L-a, H-h, U-z)
        val = dim*((m+4*i)*ANCHOR+i*(c.D-low))+P*low-c.D*(J-K)-c.n*loss
        deficit = max(0, 4-max(0, g-1))
        # Separate consequences of the same determinant margin.
        c.require(val >= (alpha+price*deficit)*den, (key, h, g, "deficit"))
        if g not in (5, 6):
            c.require(val >= (alpha+858000)*den, (key, h, g, "outside"))
        count += 1
    c.require(q <= 0 and loss == 0, "complete contact tail")
    return count


def coefficients(rows):
    # Replay the old verifier at its certified reference. The schedule
    # comparisons use ANCHOR and are unchanged. Recheck every global
    # comparison and every agreement-dependent fee at A below.
    c.require((c.n, c.D) == (sections.n, sections.D), "coefficient parameters")
    c.require(c.MARKINGS["offcore"] == REFERENCE, "off-core reference")
    cert = sections.verify(REFERENCE, rows, c.population, c.plainrank, c.compact_rank,
                           c.mixed, c.combined_mixed, c.direct_limit, offcore=True, prime=c.P)
    c.require(A > 2*c.D and c.P > 18*c.D+66000000, "characteristic and site guards")
    c.require((ANCHOR-A)*1000 <= 66000000, "coefficient excess cap")
    on = 558*((4*c.D+2)*9-2*c.D)+9*(c.n-A+1)
    off = 1023*(2*c.D+2)+(c.n-A+1)
    c.require((2*c.D+2)*(A-c.D) >= c.n, "generic-family prices")
    c.require(on+off < 3000000000000, "on/off bill")
    for key, (_, fee, extra) in cert.items():
        c.require(extra == 0, ("unexpected two-root fee", key))
        c.require(on+off <= fee, ("actual coefficient tariff", key))
    print("updated on/off/total", on, off, on+off)
    sections.q2_full_contact_checks(A, c.P, rows, c.population, c.plainrank)
    count = 0
    for right in (False, True):
        table = []
        for row in sections.OFFCORE_ROWS:
            name, d, low, hs, g0, alpha, outside, price, beta, bd, bcap, ccap = row
            key = name, d
            if key in ROOTS:
                first, left_cost, right_cost = ROOTS[key]
                c.require(first == c.direct_limit(d, 6, 1, 3)+1, ("Taylor boundary", key))
                c.require(hs[0] <= first <= hs[1] == 560, "residual interval")
                c.require((g0, ccap) == (5, 9*c.D), "ordinary coefficient cap")
                hs = (first, 560)
                cert[key] = (hs, *cert[key][1:])
                alpha, price = right_cost if right else left_cost
                outside = 858000
                h = 560 if right else first
                count += endpoint_prices(rows, key, low, h, alpha, price, beta)
            table.append((name, d, low, hs, g0, alpha, outside, price, beta, bd, bcap, ccap))
        sections.joint_budget_checks(A, table, offcore=True, weighted=False, dual=False)
    c.require(count == 124, ("revised contact checks", count))
    print("updated endpoint/contact checks", count)
    # A one-step failure of this particular ordinary root argument.
    alpha, price = ROOTS["E3", 11][1]
    for a, want in ((A, 494684559), (A-1, -582608157)):
        c.require(price*(4*a-9*c.D)-c.n*(ANCHOR-a-alpha) == want, "root boundary")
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
