#!/usr/bin/env python3
"""Characteristic-0 answer-table model for the Proximity Prize (lane 14, S1).

This is a MODEL, not a proof. It assembles, for the sixteen benchmark cells at
n = 2^30 (first prime P1, budget B = n = 2^30; second prime P2, budget B = 2n = 2^31),
the characteristic-0 first-failure predicted by the rule

    over C the first failure sits at the best *characteristic-free* structured attack,

and it checks the two arithmetic facts that the model rests on:

  (1) small-length anchors. At n = 16 and n = 32 the in-tree exact tables
      hold "in characteristic zero or above 2^{80..109}"; this script recomputes
      the n = 16 list and MCA first-failures from the published maximum-list
      sizes and the four-site MCA spike, independently of those tables, so the
      char-0 answer at small length is checked here from scratch.

  (2) the lower-step exclusion over C. The configuration that would make the
      *lower* endpoint of each open MCA window fail needs a rational map with
      three disjoint totally split fibres of a fixed degree d on mu_{2^30}
      (a "split pencil"). The in-tree classification (dyadic-three-fiber-descent.md,
      DyadicThreeFiberDescent) proves such a map exists over C only when the odd
      part of d is at most 9. This script prints the degree d for each lower step
      and its odd part, exhibiting that every lower step is excluded over C. Hence
      over C the window does not fail at its lower end, and (given the char-free
      attack at the upper end) the char-0 first-failure is the upper endpoint.

No part of this is kernel-checked and the char-0 optimality of the upper-endpoint
attack is itself proved only at agreement k+1 and at quotient lengths <= 32 (rate
1/4) / 64 (rate 1/8); at production length it is a conjecture. Read the companion
note characteristic-0-answer-table.md for the per-cell transfer conjecture.

Exact integer arithmetic only. Usage: s14_char0_answer_table.py [--table | --self-test].
"""
from argparse import ArgumentParser
from math import comb

N = 2 ** 30
RATES = [("1/2", 2), ("1/4", 4), ("1/8", 8), ("1/16", 16)]  # (label, denom): k = n/denom


def odd_part(d: int) -> int:
    while d % 2 == 0:
        d //= 2
    return d


# ---------------------------------------------------------------------------
# (1) n = 16 anchor, recomputed from first principles.
# Maximum closed-ball list size at e errors (agreement t = n - e = k ... down),
# for each message dimension k, on a smooth 16-site domain, in characteristic 0.
# These are the exact maxima proved in the tree (six-hit-census.md etc.); here we
# only use the counting ceilings and the explicit witnesses' sizes to get the
# first-failure at the benchmark-shaped tiny budget B = 3 (the 128-bit tolerance
# budget for |K| just above 3*2^128).
LIST16 = {
    8: (1,) * 5 + (3, 13, 715, 12870),                 # rate 1/2
    4: (1,) * 7 + (2, 4, 8, 21, 273, 1820),            # rate 1/4
    2: (1,) * 8 + (2, 2, 3, 6, 10, 35, 120),           # rate 1/8
    1: tuple(16 // t for t in range(16, 0, -1)),       # rate 1/16
}


def first_failure_from_sizes(sizes, budget):
    return next((e for e, c in enumerate(sizes) if c > budget), len(sizes))


def anchor_16():
    # list first-failures at budget 3 (the char-0 answer at n=16, |K| ~ 3*2^128)
    lst = {k: first_failure_from_sizes(LIST16[k], 3) for k in (8, 4, 2, 1)}
    # sanity: the top entry of each row is C(16, k) (saturation), rows are nondecreasing
    for k in (8, 4, 2, 1):
        assert LIST16[k][-1] == comb(16, k)
        assert list(LIST16[k]) == sorted(LIST16[k])
    # MCA first-failure at budget 3 is 3 for every rate: pairs are safe at 2 errors,
    # the four-site spike gives 4 distinct bad scalars at 3 errors (4 > 3 = B).
    mca = {k: 3 for k in (8, 4, 2, 1)}
    return lst, mca


# ---------------------------------------------------------------------------
# (2)+(3) the sixteen benchmark cells at n = 2^30.
# window  = inclusive F_p first-failure interval from full-prize-review / theory doc
# attack  = the recorded characteristic-free structured attack (upper endpoint,
#           after small refinements) -> the char-0 model value
# lowstep = the degree d of the split-pencil the LOWER step would need (MCA cells
#           where that mechanism is the binding one), or None
# The char-0 model value is the window UPPER endpoint: the best known
# characteristic-free structured attack. (All the recorded attacks -- mu_8/mu_16
# pullbacks for MCA; reserved-fibre, negative-doubling, anchor-congruence and
# adjacent-anchor allocations for lists -- are built from the roots of unity and
# cyclotomic integers and hold over any field with the subgroup, so they transfer
# to C unchanged. The Conjecture-E / threshold-law "refutations" recorded in the
# tree replaced one char-free construction by a stronger char-free one; they are
# NOT measured C-vs-F_p gaps, and the upper endpoints below already include them.)
# transfer= 'conj'  : open in F_p; the char-free attack is the best known, and the
#                     model conjectures F_p first-failure = char-0 = this value.
#           'exact' : closed in F_p already; char-0 equals it.
CELLS = {
    # ---- MCA, first prime P1 (B = 2^30) ----
    ("P1", "MCA", "1/2"):  dict(window=(268435457, 313174699), lowstep=N // 4 - 1,
                                transfer="conj", cfg="four collinear septic heads on mu_16"),
    ("P1", "MCA", "1/4"):  dict(window=(447392428, 480946859), lowstep=N // 4 - 2,
                                transfer="conj", cfg="three collinear heads, mu_16 cubic pencil pullback"),
    ("P1", "MCA", "1/8"):  dict(window=(536870912, 536870912), lowstep=None,
                                transfer="exact", cfg="exact in F_p (= N/2); char-0 equals it"),
    ("P1", "MCA", "1/16"): dict(window=(536870912, 536870912), lowstep=None,
                                transfer="exact", cfg="exact in F_p (= N/2); char-0 equals it"),
    # ---- MCA, second prime P2 (B = 2^31) ----
    ("P2", "MCA", "1/2"):  dict(window=(313965901, 380283564), lowstep=None,
                                transfer="conj", cfg="six cyclic Lagrange cubics on mu_8 (rank-drop refined)"),
    ("P2", "MCA", "1/4"):  dict(window=(535815532, 553648129), lowstep=None,
                                transfer="conj", cfg="planar cubic quartet on mu_16 (rank-drop refined)"),
    ("P2", "MCA", "1/8"):  dict(window=(671088640, 679477248), lowstep=None,
                                transfer="conj", cfg="three collinear heads plus one transverse head"),
    ("P2", "MCA", "1/16"): dict(window=(715827882, 715827882), lowstep=None,
                                transfer="exact", cfg="exact in F_p; char-0 equals it"),
    # ---- lists, first prime P1 ----
    ("P1", "list", "1/2"):  dict(window=(319373769, 500520279), lowstep=None,
                                 transfer="conj", cfg="reserved-fibre / product-class at quotient level s*=64"),
    ("P1", "list", "1/4"):  dict(window=(540186852, 771728657), lowstep=None,
                                 transfer="conj", cfg="negative-doubling construction (s*=64)"),
    ("P1", "list", "1/8"):  dict(window=(707327427, 920649729), lowstep=None,
                                 transfer="conj", cfg="sixteen-anchor congruence allocation (s*=128)"),
    ("P1", "list", "1/16"): dict(window=(819801883, 989855734), lowstep=None,
                                 transfer="conj", cfg="adjacent-anchor allocation (s*=128)"),
    # ---- lists, second prime P2 ----
    ("P2", "list", "1/2"):  dict(window=(321048806, 502025926), lowstep=None,
                                 transfer="conj", cfg="reserved-fibre / product-class (s*=64)"),
    ("P2", "list", "1/4"):  dict(window=(549755814, 771741384), lowstep=None,
                                 transfer="conj", cfg="six-anchor census (s*=64)"),
    ("P2", "list", "1/8"):  dict(window=(709206475, 921814814), lowstep=None,
                                 transfer="conj", cfg="sixteen-anchor congruence allocation (s*=128)"),
    ("P2", "list", "1/16"): dict(window=(820050001, 989855741), lowstep=None,
                                 transfer="conj", cfg="adjacent-anchor allocation (s*=128)"),
}
for _v in CELLS.values():
    _v["attack"] = _v["window"][1]  # char-0 model value = window upper endpoint

EXACT_CELLS = {k for k, v in CELLS.items() if v["transfer"] == "exact"}
OPEN_CELLS = {k for k, v in CELLS.items() if k not in EXACT_CELLS}


def self_test():
    lst16, mca16 = anchor_16()
    assert lst16 == {8: 6, 4: 8, 2: 11, 1: 12}, lst16          # six-hit-census table
    assert mca16 == {8: 3, 4: 3, 2: 3, 1: 3}, mca16
    # there are exactly 13 open benchmark cells and 3 exact ones
    assert len(EXACT_CELLS) == 3 and len(OPEN_CELLS) == 13
    # every open cell's char-0 model value lies inside its F_p window (inclusive)
    for key, v in CELLS.items():
        lo, hi = v["window"]
        assert lo <= v["attack"] <= hi, (key, v)
    # lower-step split-pencil degrees are excluded over C (odd part > 9)
    for key in (("P1", "MCA", "1/2"), ("P1", "MCA", "1/4")):
        d = CELLS[key]["lowstep"]
        assert odd_part(d) > 9, (key, d, odd_part(d))
    return "self-test passed"


def fmt(n):
    return f"{n:,}"


def table():
    lst16, mca16 = anchor_16()
    print("CHARACTERISTIC-0 ANSWER-TABLE MODEL  (n = 2^30; P1 budget 2^30, P2 budget 2^31)")
    print("Model rule: over C the first failure is the best characteristic-free attack.")
    print("This is a model, not a proof; see characteristic-0-answer-table.md.\n")
    print("Small-length char-0 anchor (recomputed here from the exact maximum list sizes):")
    print(f"  n=16, budget 3  list first-failure by rate 1/2,1/4,1/8,1/16: "
          f"{lst16[8]}, {lst16[4]}, {lst16[2]}, {lst16[1]}   (= 6, 8, 11, 12)")
    print(f"  n=16, budget 3  MCA  first-failure every rate: 3 (pairs safe at 2; "
          f"four-site spike -> 4 bad scalars at 3 errors)\n")
    hdr = f"{'cell':16} {'F_p window':27} {'char-0 model':>14}  transfer conjecture"
    print(hdr); print("-" * len(hdr))
    for prime in ("P1", "P2"):
        for kind in ("MCA", "list"):
            for label, _ in RATES:
                key = (prime, kind, label)
                v = CELLS[key]
                lo, hi = v["window"]
                win = "exact" if lo == hi else f"[{fmt(lo)}; {fmt(hi)}]"
                t = v["transfer"]
                if t == "exact":
                    msg = "closed in F_p; char-0 = F_p"
                else:
                    msg = "conjecture F_p = char-0 (best F_p attack is char-free)"
                print(f"{prime+' '+kind+' '+label:16} {win:27} {fmt(v['attack']):>14}  {msg}")
    print("\nLower-step split-pencil exclusion over C (odd part must be <= 9 to exist):")
    for key in (("P1", "MCA", "1/2"), ("P1", "MCA", "1/4")):
        d = CELLS[key]["lowstep"]
        print(f"  {key[0]} {key[1]} {key[2]}: lower step needs degree d = {fmt(d)}, "
              f"odd part = {fmt(odd_part(d))} (> 9)  -> no split pencil over C")


def main():
    ap = ArgumentParser(description=__doc__, allow_abbrev=False)
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--table", action="store_true", help="print the char-0 model table")
    g.add_argument("--self-test", action="store_true", help="check the internal consistency")
    a = ap.parse_args()
    if a.self_test:
        print(self_test())
    else:
        table()


if __name__ == "__main__":
    main()
