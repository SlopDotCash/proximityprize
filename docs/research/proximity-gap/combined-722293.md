# Half-rate joint list safety at 722,293,000 agreements

For `n=2^30`, `k=2^29`, every prime `p>=P_BLS`, every injective
prime-field evaluation grid, and every positive finite interleaving width,
a received word has at most `floor(p/2^128)` messages with at least
**722,293,000 joint agreements**. Thus **351,448,824 errors are safe**,
and the first list failure requires at least **351,448,825 errors**, improving
[the marked-contact bound](marked-contact-half.md) by **3,513** and
[the earlier full replay](combined-722298.md) by **4,983**. The exact
first failure remains open.

The argument uses the inherited written geometry and a complete exact
replay. No new end-to-end Lean production theorem is claimed. The
independent [degree-28 result](multigrade-contact.md) removes both
actual-degree-28 triples already at 722 million hits, but the complete
assembly here uses 722,293,000.

## What changes

The old limiting actual-degree-25 comparison used the grade t+x. The
[new weighted schedule](degree25-weighted.md) uses `mu=max_H(3t+2x)`
and a separate cap for each of three grade ranges. The local interpolation
orders depend affinely on free-chart contact. One marked hit set prices
the global rank cost, with the price bounded by the coefficient of height
excess. Every excess e>=0 is covered. One proper section excludes either
last degree at **722,281,590**. Its component replay uses 722,283,000, where the
margin is 1,410 agreements.

A second change repairs the [weight-eight reserved coefficient comparison](reserved-eight.md)
with a new fixed support and three verified price pairs. The low-weight moment
schedules now require at most 39 sections; their full population
charge is recomputed using that count.

The other components are replayed at their stated markings. In particular,
reusing a result only at 722,297,983 would not justify the new bound:
the low-weight and degree-22–24 comparisons are recomputed at the new A.

## Complete accounting

Mark each list member at any 722 million of its own joint-agreement sites;
the overflowing list size is unchanged. These marked subsets need not
coincide. [Residual synthesis](residual-synthesis.md) supplies
one primitive irreducible fourth-order equation with at least

    R=146759943553630590310599705471681762236

regular trajectories, each retaining its original available hits. The
packed equalities are joint in every column; distinctness is preserved.
The independent Taylor tails, evaluated separant, and characteristic
hypotheses are inherited from that reduction.

| Cases | Count | Marking used |
|---|---:|---:|
| Six relaxed initial degree cuts | 172 | 722283000 |
| Affine boundary cases at weights 8–11 | 14 | 722283000 |
| Weight 12, actual degrees 25–27 | 6 | 722283000 |
| Weights 13–15, actual degree 22 | 8 | 722000000 |
| Remaining weights 8–10 | 48 | 722293000 |
| Weight 11, actual degrees 22–24 | 6 | 722293000 |
| Weight 11, actual degree 25 | 2 | 722281590 |
| Weight 11, actual degrees 26–28 | 6 | 722293000 |
| Weight 12, actual degrees 22–24 | 6 | 722000000 |

The driver checks exact set equality with the inherited 268-case inventory.
The first four rows leave exactly 68 cases. Seven duplicate low-weight
boundary checks receive no extra charge. Within each case all required
sections and coefficient exceptions are counted; alternative cases for
one equation are not added together. The maximum charge is 135716351763242027709850028243660800000,
and the maximum in the last 68 cases is 14368263360837352194445894093650299784, both strictly below R.
All preliminary low-weight cuts are also replayed at the new marking.

## Reproduction and limitations

Run from the repository root.

    python3 -B -m scripts.probes.fourth_order_lists.combined_722293 --jobs 2 --report /tmp/combined-722293.json

This complete run exits zero. Each component runs in a fresh process to
isolate marking-dependent caches. The driver permits at most two workers.
Use normal Python here because inherited components require enabled assertions.
The new degree-25 and degree-28 verifiers independently pass under `-O`
using explicit errors. The report contains the full partition, selected
charges and component evidence.

The separate [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/MixedGradeContact.lean) check proves only the elementary
mixed-grade inequalities and fifteen-pair cover, with permitted axioms.
The complete list bound remains a written proof with exact computational
comparisons. It gives no nonjoint MCA bound. A stronger complete assembly at
722,283,000 fails the fixed weight-eight schedule at grade 50. The
normalized margin there is −6,006,622. This obstructs only that schedule.
The exact operational threshold and the original prize remain open.
