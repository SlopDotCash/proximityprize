#!/usr/bin/env python3
"""Updated large-prime MCA profiles. See mca-taylor-base-loci.md.

Use one configuration per process. This driver imports the exact lattice and
coverage engines used by the preceding profiles, retaining their checks.
"""

import argparse
from functools import cache

import eighth_contact_sections as sections
import probe_mca_taylor_base_loci as taylor
import probe_retained_cascade as eighth
import probe_sixteenth_combined_endgame as endgame


def sixteenth(reprice):
    c = endgame.c
    endgame.configure(213588320)
    endgame.routing_controls()
    for j, (name, m, w, h, lower, u, corners) in enumerate(c.UNIFORM):
        if name == "ten":
            h = 16000000000
        if name == "short6":
            corners = [(675, 2, 6, 4)]
        if name == "short8d":
            corners = [(x+5, *row) for x, *row in corners]
        c.UNIFORM[j] = (name, m, w, h, lower, u, corners)
    # The new height changes the upper triple in the qualified price list.
    # Match just the replacement Ten source, exclusively an index-ten
    # singleton linear in the last jet. All remaining prices are unchanged.
    ordinary = c.mixed
    sources = {name: (h, (m*c.A-1)//c.D, w)
               for name, m, w, h, lower, u, corners in c.UNIFORM}
    ten = sources["ten"]
    c.require(list(sources.values()).count(ten) == 1 and ten != c.g2, "Ten collision")

    def charge(k, A, g, u):
        if g == c.g2 and u == ten:
            c.require((k+1)*(g[0]-1) >= c.n-A+1, "Ten persistence")
            return c.plain_price(k, g, u)
        return ordinary(k, A, g, u)

    c.mixed = charge
    c.controls()
    endgame.linear.controls()
    fees = endgame.linear.verify_sections(c.A)
    if not reprice:
        endgame.install_terminal_prices(fees)
    else:
        # The four linear dense/complement splits are now optional.
        # The preceding ordinary charge exceeds the entire budget here.
        shape = (c.k, c.A, 539, 18, 9, 1)
        c.require(taylor.proposed(*shape, 0) < c.B < c.single(*shape),
                  "last degree one without the four extra sections")
    c.signed_intervals()
    caps = c.check_uniform()
    c.require(caps == sources, "actual source triples")
    rows = {row[0]: row for row in c.UNIFORM}
    c.require(all(x >= y for x, y in zip(caps["early"], caps["early_height"], strict=True)),
              "early envelope")
    c.require(rows["early_height"][-1]+rows["early"][-1] == c.trans(2200, 85, 24),
              "early transition")
    c.require(rows["early_height"][-1][0][0] > c.g2[0], "early height vs terminal")
    c.finish(caps, direct_bound=taylor.proposed if reprice else None, ten_alone=True)
    for v in c.COUNT_CASES:
        c.require(c.count(*v) == c.alternative_population(*v), ("strip count", v))
    print("independent counts", len(c.POPULATION_CASES), len(c.COUNT_CASES))


def e1_control(c, rows, ordinary, improved):
    """A former E1 boundary fails at the new agreement count."""
    h, d, g = 343, 8, 5
    [(_, row, z, U)] = [r for r in rows if r[0] == "E1"]
    w, a, _, _, dl, dh, lo, hi, m, W, L, V, H, i, b = row
    delta = 9*c.D
    c.require(dl <= d <= dh and lo <= delta <= hi and b == 5, "E1 interval")
    c.require(improved(h, d, w, a, z) <= c.B < ordinary(h, d, w, a, z), "E1 switch")
    N, J = c.population(W, L, V, H, U)
    Np, Jp = c.population(W-w, L-a, V-d, H-h, U-z)
    q = m+i*(b-g)
    loss = c.compact_rank(q, W, L, H, U)-c.compact_rank(q-g, W-w, L-a, H-h, U-z)
    val = ((N-Np)*((m+b*i)*c.A-i*(delta+c.A-c.D))+Np*delta-c.D*(J-Jp)-c.n*loss)
    c.require(val == -888708429831950707325312030101600, ("E1 failure", val))
    print("E1 former direct boundary fails", val)


def one_eighth():
    c = eighth
    c.PROFILE = "joint"
    c.A = 321941105
    c.AUX = c.AUXILIARIES = ((5205, 290, 119), (42750, 2878, 1200), (342000, 5277, 2112))
    c.TALL_START = 15*c.D
    original = c.uniform_profiles

    def profiles():
        heights = {"EarlyDI": 5205, "Peel": 342000, "TallLinear": 65000000}
        return [(name, m, w, heights.get(name, h), lower, u, corners)
                for name, m, w, h, lower, u, corners in original()]

    c.uniform_profiles = profiles
    ordinary = c.complete_direct

    @cache
    def improved(h, d, w, a, z):
        total = ordinary(h, d, w, a, z)
        pre = c.prefix((h, d, w))
        return min(total, pre + taylor.proposed(c.k, c.A, h, d, w, a, total-pre))

    c.complete_direct = improved
    rows = [(name, (*row[:12], 110000000000, *row[13:]) if name == "E1" else row, z, u)
            for name, row, z, u in c.signed_profiles()]
    e1_control(c, rows, ordinary, improved)
    c.require((c.n, c.D) == (sections.n, sections.D), "coefficient parameters")
    # The pointwise schedule is at the fixed 321974000 anchor. Replay
    # the earlier source plus dual proof, then re-evaluate every global
    # budget inequality at the new agreement count.
    cert = sections.verify(c.MARKINGS["joint"], rows, c.population, c.plainrank,
                           c.compact_rank, c.mixed, c.combined_mixed, c.direct_limit)
    sections.joint_budget_checks(c.A, sections.JOINT_ROWS, offcore=False, weighted=False, dual=False)
    caps, uniform_count = c.check_uniform()
    fees = []
    checks = 0
    for name, row, z, u in rows:
        count, fee = c.check_signed(name, row, z, u, cert)
        checks += count
        fees.append(fee)
    counts, peak = c.check_coverage(caps, rows, fees)
    c.require(sum(counts) == 183828 and uniform_count == 16, "shape and source census")
    print("E1 direct height limit", c.direct_limit(9, 6, 1, 3))
    print("uniform", uniform_count, "signed or coefficient checks", checks)
    print("PASS agreements", c.A, "safe errors", c.n-c.A, "first failure at least", c.n-c.A+1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--only", choices=["eighth", "sixteenth", "both"], default="both")
    parser.add_argument("--prior-sections", action="store_true",
                        help="Sixteenth control with prior terminal prices and all four sections")
    args = parser.parse_args()
    if not __debug__:
        parser.error('assertions must be enabled')
    taylor.controls()
    if args.only != "sixteenth":
        one_eighth()
    if args.only != "eighth":
        sixteenth(not args.prior_sections)
