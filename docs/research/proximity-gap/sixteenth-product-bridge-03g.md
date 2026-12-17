# Product contact and degree bridges at rate one sixteenth

At length 2^30 and rate 1/16, **213,571,000 agreements suffice for
MCA safety** at tolerance 2^-128 under the production hypotheses below.
Thus **860,170,824 errors are safe**, and the first failure is at least
**860,170,825**. This adds **17,320 safe errors** to the
[213,588,320 agreement result](mca-taylor-base-loci.md) and 19,000
to the [combined endgame](sixteenth-combined-endgame.md). The exact
threshold is open.

Both Python modes give the same label count and budget.

    total  = 150831107810736103671916902633102620539
    budget = 154095187621958656428822154526901524485
    spare  =   3264079811222552756905251893798903946.

The largest case is actual (h,d,w,last)=(569,27,6,2). All 801,151
shapes are covered. Of these, 259,369 use a terminal factor price. The checker
recomputes 149 signed intervals with 3,338 height/contact comparisons,
the old and new linear sections, the quadratic tails and all eighteen
ordinary sources. The final independent pass verifies 604 populations
and moments and 183,717 strip/graph counts.

This is a continuation of the [combined endgame](sixteenth-combined-endgame.md),
using [assigned-factor product contact](product-contact-budget-03g.md),
[complete degree-tail sections](degree-ladder-sections-03g.md), the
[Ten bridge](ten-degree-bridge-03g.md), and the earlier
[retained-cap one-section price](retained-multisections-03f.md).

## Exact scope

Take n=2^30, exclusive message degree k=2^26, D=67108863 and tolerance
2^-128. The field is prime of size at least

    P = 52435875175126190479447740508185965837690552500527637822603658699938581184513.

The evaluation grid is any injective n-tuple, and the interleaving width
is any positive finite integer. No subgroup assumption is required.
Scalar projection uses B+1<P witnesses, where B=floor(P/2^128).
The original full nonjoint supports remain in every persistence argument.
Marked agreement sets are used only for interpolation. The primary,
lower-order, singular and leading-coefficient-zero payments are retained.
This is a written geometric proof with exact arithmetic and selected
Lean lemmas.
It gives neither an exact first failure nor a new list threshold.

## Adaptive contact applies to regular products

Let G be the current primitive squarefree product of strict assigned
factors. At a regular witness assigned to f, every other factor evaluates
to a nonzero polynomial. Otherwise G's evaluated last-jet separant would
vanish. The other factors' marked chart orders therefore sum to at most
their weighted evaluation degrees. Adding these to the assigned factor's
adaptive contact bound proves

    sum_marks nu(G) <= delta + min(A-D,(delta-4D)/3),

where delta is G's total weighted degree. This argument applies to reducible products as well. Singular
witnesses stay in the old exceptional bill. The stronger row-capacity
version in the companion note is not needed for this full certificate.

Consequently a uniform source with excess eta is valid throughout

    tD <= delta <= 4D+3eta,

and the closed integer endpoint used by the inherited checker is
4D+3eta+2. The marked order is integral, so its excess is at most
floor((delta-4D)/3). Here D is divisible by three, so the low windows end at
8D+2, 9D+2 and 10D+2 for eta=4D/3,5D/3,2D. They overlap. Above the
last such window use the ordinary gamma=A-D allowance. All division
strips are recomputed. An adaptive allowance does not make a failed
surplus comparison valid by itself.

The Ten source is restricted to actual last degree one. Its thirty
actual (d,z) classes cover the remaining 10D..13D gap, and the auxiliary
fits in the same five-cap ordinary source envelope. Thus one pays the
existing Ten source, with its retained last cap, once. No transverse
second cut is asserted. The explicit ordinary sources cover 8D..9D,
9D..10D and the tail from 13D. Larger actual degrees already lie in the
tail, and the support inequalities exhaust every smaller (d,z) class.

## Literal changes to the inherited profile

The new driver calls `probe_sixteenth_combined_endgame.configure(213571000)`
and changes only its in-memory profile. No inherited source file is edited.
V is always recomputed as floor((mA-1)/D) for an ordinary source.

| Part | New data |
|---|---|
| Primary | H=5700, entry g0=(5700,254,94) |
| Early | H=10800 |
| Ten | ordinary degree starts 8,9,13 with excesses 5D/3,2D,gamma. The separate bridge supplies 10..13 |
| Base | each old gamma corner starting at 8D becomes starts 8,9,10 with excesses 5D/3,2D,gamma. The quadratic index-six cutoff moves 28D to 29D |
| Nine2 | quadratic index-nine tail starts 16D |
| Quadratic | index-eight tail starts 21D and the index-seven tail starts 25D |
| Short8 | all height corners increase by 6 |
| Short8d | all height corners increase by 8 |
| Short6d | all height corners increase by 5 |
| Short8, Short7, Short6, Early-height | each low 4D corner becomes starts 4,8,9,10 with excesses 4D/3,5D/3,2D,gamma |

The short7, short6 and early-height height caps are otherwise unchanged.
Every old unmentioned row remains. All eighteen ordinary sources and
all their division strips are verified at the new A.

The signed quadratic changes are these (body tuples are
w,hmin,hmax,q0,W,L,H,i,z, and U is the combined cap).

* Extend body 22 to actual degree 15 with V=121150 on [15D,16D].
* Copy body 25 with hmin=20 instead of 457, leaving hmax=646.
  Use actual d=20, V=1731865 and [20D,24D]. The body is
  `(7,20,646,691743,670784,144595,14300000000,21214,4)`,
  with U=286220 and rebate 1499.
* Add `(8,3,1350,58783,52456,11512,10000000000,1863,4)`,
  with U=23278, rebate 140, actual d=12, V=160700 and [12D,21D].

The checker retains the valid intervals of every old row, checks the
new intervals, and recomputes all required closed-interval unions.
It does not infer coverage from sampled degrees.

## Actual-class sections and their prices

For source C=(H,V,W,L,U), let N,J be its exact population and jet moment,
and N',J' the corresponding values at C-(h,d,w,a,z). Put E=N-N'.
Every new no-rebate row checks the single determinant comparison

    E*((q0-i)*A+iD-i*delta)+N'*delta-D*(J-J')-n*R(g) > 0,
    R(g)=rank(q0-i*g;C without V)
             -rank(q0-i*g-g;C-(h,d,w,a,z) without V).

All contacts through the first zero tail are tested. Source chambers
make the expression affine in height, so the two height endpoints
suffice. A finite delta interval checks both endpoints. For a complete
tail the anchor and the nonnegative coefficient N'-iE suffice. The intermediate marking term can have either sign. Only actual caps enter the shifted population.

Besides the four original linear sections, use the four rows in
`probe_degree_ladder_sections_03g.py` at the new A. The (w,d,z)=(8,23,4)
row extends from hmax=524 in the component test to hmax=540 here.
The full driver recomputes both height endpoints.
The other hmax values remain 539,645,664. The resulting fees are

    (9,18,4): 1831653868285477538474413883771564424
    (8,23,4): 1792300198775477922378551862369228006
    (7,27,4): 1434914733517324724593203055919471619
    (6,42,3): 1368445027194864176620201585865092476.

A fifth linear row uses actual (w,d,z,a)=(8,20,4,1), h=20..1350,
delta in [20D,25D], and

    C=(16000000000,611088,226836,51436,102740),
    q0=241280, i=7068.

Its retained one-section fee is
12131048625629179300329893840527424328. Its minimum unnormalized
comparison is 9078929024803885913513940449278540, strictly positive.
The ordinary index-eight source begins at 25D, so no tail extrapolation
is required.

For each linear row, the actual dense combined-degree fee is maximized
with the complementary sparse quartic price. For (w,d)=(9,18), also
include the inherited z=5 fee, whose finite interval joins the index-nine
tail at 19D. The new z=4 fee alone would not cover that class. The index-six
row leaves z=2, checked in all six lattice residues by the independent
controls. These maxima, and only then the minimum with older valid
prices, enter the full label ledger.

Two further quadratic section families use

    C=(2000000000,154154,59797,12529,25012), q0=60320.

* Actual (w,d,z,a)=(6,28,4,2), h=28..1350, slope i=1593.
  The complete tail starts at 28D. It pays the newly exposed Base range.
* Actual (w,z,a)=(7,4,2), d=3..24, h=d..1350, slope i=1650.
  The complete tail starts at 24D. Both index-six and index-seven
  quadratic combined degrees must equal four, by 2a<=z and 2z<=w+a.

The second family's fee at each d is the ordinary proper quadratic
section price at upper factor `(1350,max(d,10),7)`. Apply it only to
ranges whose lower degrees have already been removed. These have d<=19 and
h>=457, or d=21..23 and h>=360, or d=24. Heights above 646 are already
removed by Short7. Lower heights with an uncovered range below 24D
retain their old direct fee.

For d=20 and h<=646, the copied body-25 source covers 20D..24D at fee
14874538540874590146010155992605161375. The new 24D-tail fee is no
larger, as checked exactly, so this one upper fee covers both choices.
The inherited graph alternative is used only for its valid h=430..456. This range join
is necessary after moving the ordinary quadratic cutoff to 25D.

All plain quadratic prices are restricted to last degree at most two.
The only actual last-degree-three products have index nine or ten and
are routed to Base. The Ten retained-cap price applies only to the
last-degree-one branch. The driver saves its last cap before changing
source variables.

## Reproduction and formal scope

    python3 -B scripts/probes/probe_sixteenth_product_bridge_03g.py
    python3 -O -B scripts/probes/probe_sixteenth_product_bridge_03g.py
    python3 -B scripts/probes/probe_product_bridge_controls_03g.py
    python3 -O -B scripts/probes/probe_product_bridge_controls_03g.py
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SixteenthProductBridge03g.lean

The full driver imports the existing lattice and endgame kernels and the
new component drivers. It reads no saved search output. It recomputes
both N and J independently by layer summation and Brion formulas, and
independently checks every strip/graph count after the full replay.
All comparisons use integers or Fractions and explicit errors, including
under Python optimization.

The separate controls include 120 raw populations, 45 local counts,
three matrix ranks, 36 graph coefficients, 576 determining-grid cubic
identities, 48 complementary raw populations, 84 inherited quartic
residue tests and six new index-six tests, 351 support monomials,
16 retained-cap populations and 30 multisection lattice coefficients.
Negative controls reject the truncated contact tail and the invalid
quadratic formula for a cubic last jet.

The Lean file proves degree-window joins, actual quadratic class
exhaustion, cubic routing, alternative-price logic, exact Ten-envelope
containment, exact budget arithmetic and radius arithmetic. The companion ProductContactBudget03g,
DegreeLadderSections03g and TenDegreeBridge03g files check the new contact
and determinant algebra. The global geometric reduction, production
local-rank formulas and complete operational theorem remain written.
All printed axiom sets are restricted to the standard Lean axioms.

The smaller agreement A=213500000 is supported by the Ten component.
The remaining cases at that value and the exact operational threshold
are open.
