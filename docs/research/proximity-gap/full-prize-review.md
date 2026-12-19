# Proximity Prize thresholds and proof status

Lean proves an exact finite algebraic formula for **both operational thresholds** on every supplied smooth Reed–Solomon code at the four prize rates. The formulas use ranks of linear systems on the evaluation points to find the first failing integer error count. They can be prohibitively expensive to evaluate. Several production inputs have explicit numerical answers, while others still have only certified numerical bounds. [Universal theorem](../../../ArkLib/Research/ProximityGap/RankReview.lean) · [Numerical integration assessment](integration-assessment-2026-11-21.md)

The [human-review manuscript](support-rank-thresholds.tex) proves the two rank criteria, works through four-rate examples at lengths 32, 128 and $2^{30}$, and compares the boundaries with Johnson. It also describes the exact rate-$1/16$ result at the second designated prime and the half-rate ceiling at the first. Build the PDF with `tectonic docs/research/proximity-gap/support-rank-thresholds.tex` from the repository root.

The sponsor gives the field and smooth evaluation domain as inputs. The two designated length-$2^{30}$ primes below are repository benchmarks. The finite formula covers them, while their concrete threshold values measure how much the proof says about cryptographic parameters without running the full search.

### A large-field interval for all four list rates

For dyadic $n\ge 2^{130}$, $k=n/d$ with $d\in\{2,4,8,16\}$,
prime $p\equiv 1\pmod n$ and $P=\binom n{k+1}/n$, the list
first failure is exactly $n-k-1$ whenever
$P\,2^{-2^{-24}n^{1/5}}\le\lfloor p/2^{128}\rfloor<P$.
This holds for all cosets and positive widths. The
[written argument](dyadic-boxes.md) improves the exponent from
$1/6$ to $1/5$. Lean proves the [finite-set inequality](../../../ArkLib/Research/ProximityGap/Frontier/DyadicBoxPolarization.lean)
that replaces the lifting of short relation matrices. These
parameters lie outside the named length-$2^{30}$ cases.

A [sixth moment of character sums](dyadic-sixth-moment.md) increases
the asymptotic saving in the exponent to order
$n^{3/14}/(\log n)^{9/14}$ in the same exact interval result.
The explicit finite version gives safety at $k+2$ agreements
with at most $P\,2^{-s/8}$ words when $s\ge2^{32}$ and
$2^{52}s^{14/3}\lceil\log_2s\rceil^3\le\min(n,\log_2 p)$.
The character estimates and final count are written.

With [Chen, Gupta and Li's large-value estimate](https://arxiv.org/pdf/2507.08296v2),
the [weighted character argument](dyadic-character-values.md)
extends the saving to $c_\beta n^\beta$ in the exponent for
every fixed $0<\beta<5/23$ and sufficiently large $n$. This
uses an external theorem. Lean checks the exponent comparisons.

### Two simultaneous threshold intervals at length 128

The [shared-circuit count](shared-circuit-price.md) charges every
circuit in each selected witness. This improves the universal
detecting-circuit bound at more than $k+1$ hits. For every smooth
128-site coset and every positive width, the two field intervals in
the note give all four list and MCA cutoffs. At
$17237\cdot2^{227}+1$ and $8943\cdot2^{233}+1$, respectively, the
half-rate list first failures are 63 and 64 errors and the half-rate
MCA first failures are 62 and 63. In both cases the other three list
first failures are 97, 113 and 121 errors. The other MCA rates are
safe through radius one. The [concrete fields and domains](../../../ArkLib/Research/ProximityGap/Frontier/SharedCircuitPrimes.lean)
have separate primality and order certificates.

### Exact small-budget results

At length 32 and rate $1/16$, [five and eight affine messages](pp26-smallnext.md)
give exact list cutoffs for budgets four through seven. On every smooth
coset and at every positive width, Lean proves first failure at 24 errors
for budget four and 25 errors for budgets five through seven. It also
proves that the maximum list at eight agreements is exactly five.
By [counting marked words through each site](pp26-smalllines.md),
Lean also proves first failure at 29 errors for budgets 80–154 and
30 errors for budgets 160–495. Local rounding adds seven budgets
to ordinary pair packing. In extension fields of characteristic
$p\equiv31\bmod64$, a written argument covers budgets 157–159
at 30 errors as well.

At length 32 and rate $1/8$, [five cubics](pp26-small.md) first fit
in a ball at **21 errors** in characteristic zero or above $2^{104}$.
The budget-four result holds at every positive width. A written
transfer and an exhaustive computation give the upper list bound
at 20 errors. The lower example uses integral cyclotomic identities.

At dimension two, [successive pair deletion](affine-pair-deletion.md)
determines the exact smooth MCA threshold through budget 47 at length
16 and through budget 135 at length 32. At the latter length the
maximum at 20 errors is 53 when the field size exceeds 4,950. A
three-family construction attains it on the subgroup.
At 24 errors the [maximum is 107](affine-core-prices.md). This
uses a written counting proof and a finite integer verifier.
For budgets 631 through 1,127, [four directions at infinity](affine-direction-prices.md)
give first MCA failure at 28 errors. For budgets 1,367 through 4,959,
[meeting sites](plane-eight-overlaps.md), [disjoint owners](plane-eight-disjoint.md),
[overlap charges](plane-seven-overlaps.md), [exact site counts](plane-exact-sites.md),
[Pasch incidences](plane-pasch-flags.md), [site charges](plane-site-debits.md), [odd-plane pairing](odd-plane-pencils.md) and
[charges along three-site lines](affine-line-pencils.md) with an
[exact field-size sieve](hesse-budget-sieve.md) and
[three-line rigidity](affine-four-hit-rigidity.md)
give first MCA failure at 29 errors. First list failure occurs at 31
errors on both intervals on every smooth 32-site coset.
Lean proves the complete statements for [budgets 635 through 1,127
on smooth cosets](affine-mixed-envelope-07i.md), [1,413 through 4,959 on
injective grids in odd characteristic](affine-odd-kernel.md), and
[1,419 through 4,959 on arbitrary injective grids](affine-full-plane-kernel.md).
A smooth 32-site coset automatically has odd characteristic. Budgets
631 through 634 and 1,367 through 1,412 still use the written geometry.
In that upper interval a [line of four or more sites](plane-long-matchings.md)
already lowers the plane cap to 1,361. The remaining configurations
have at most three sites on a line.
The [sixteen-site dimension-two theorem](sixteen-affine-kernel.md) gives
first failures 12 for MCA and 14 for lists at budgets 74 through 115
on smooth cosets. These proofs include every positive width.

On sixteen sites in characteristic zero or above $2^{80}$, the
[six-hit census](six-hit-census.md) gives exactly 21 cubics at ten
errors, completing the quarter-rate list table at tolerance $2^{-128}$.
Over those finite fields, budgets 8 through 20 first fail at ten
errors and budgets 21 through 272 at eleven. Lean verifies the lower
witness, which also works in small characteristic. The upper bound
uses an exhaustive calculation.

The [sixteen-site calculator](../../../scripts/probes/probe_sixteen_list_thresholds.py)
combines the four exact list tables for prime fields at the prize
tolerance. Use the integer budget $B=\lfloor q/2^{128}\rfloor$.

At half rate for $n=4h$ with $h=3l+2$ and $l\ge4$, a [single zero of the syndrome section](apolar-degree-one.md) rules out an extra bad scalar at $h-1$ errors. This gives the exact first failure $\min(B,h)$ through budget $2h+1$ on any injective domain. The written argument covers every odd exponent $n=2^{2s+1}$ from $2^7$ onward. At $2^{30}$ the analogous section has no zero in the outstanding predecessor case.

The [length-16 rate-sixteenth cutoff](sixteen-mca-constants.md) is determined for every field budget. At 13 errors the maximum is 45 for large fields of size congruent to two modulo three and 46 for the other large fields. This is a written proof with a packing and projective-incidence verifier. For $0\le B\le9$ the [four-rate formula](sixteen-mca-cubics.md#extending-the-budget-range) gives first failure at $\min(B,\lceil(n-k)/2\rceil)$ on every smooth domain of length at least 16, including the [last case at length 32](mca-quartic-triangles.md).

### MCA progress at length $2^{30}$

For every prime $P_{\rm BLS}\le p<2^{256}$, every smooth domain of that length and positive width, the following **written** bounds apply at tolerance $2^{-128}$. Endpoints are inclusive bounds on the first failure. They use [two independent Taylor equations](mca-fixed-scalar-tangents.md), the [extra derivative on the graph](mca-prolonged-jets.md) with [componentwise cuts](mca-component-descent.md), [interpolation modulo the remaining factors](mca-quotient.md), [third-order interpolation](mca-third-quotient.md) with [exact local ranks](mca-third-flags.md), [two auxiliary sizes](mca-two-stage.md) with [adjusted scalar heights](mca-multiplicity-transfer.md), [higher variations and a Hilbert function estimate](mca-higher-variation.md), [site-dependent interpolation orders](mca-adaptive-contact.md), [degrees of auxiliary intersections](mca-hilbert-cuts.md), [three rounds of division at half rate](mca-clipped-volume.md) with [the same degree on both sides](mca-shared-clip.md), [the quadratic separant and smaller cuts](mca-separant.md), [capped third derivatives](mca-capped-rank.md), [two orders on the same graph](mca-mixed-orders.md) and [a common component count](mca-graph-components.md) with [smaller equations for exceptional surfaces](mca-small-surfaces.md), [one determinant for a quotient and its tangent conditions](mca-signed-minor.md) with [a degree split](mca-quarter-minor.md) and [a filtration of the cleared jet equations](mca-fourth-filtration.md) with [separate slopes at quarter rate](mca-quarter-slopes.md), [two interval caps](mca-quarter-intervals.md) and [a larger cut after eliminating the third derivative](mca-quarter-cleared.md), followed by [a joint bound on the second and third jets](mca-quarter-mixed.md), different height bounds at [one eighth](mca-eighth-minor.md) and [one sixteenth](mca-sixteenth-minor.md), [an extra bound on the two highest jet exponents at eighth rate](mca-interval-minor.md) and [the same bound from the first interpolation at rate 1/16](mca-sixteenth-interval.md), the [padded quotient construction](padded-deep-mca.md), and the [extra quarter-rate agreement](quarter-padded-anchor.md). The accompanying programs check the arithmetic. The new endpoints as a collection have no end-to-end Lean verification.

| Rate | First failure at least | At most | At most for $p<2^{255}$ |
|---|---:|---:|---:|
| 1/2 | 346,091,825 | 520,093,677 | 520,093,638 |
| 1/4 | 588,218,623 | 792,723,457 | 792,723,456 |
| 1/8 | 752,141,825 | 926,941,185 | 926,941,185 |
| 1/16 | 860,170,825 | 1,000,341,505 | 1,000,341,505 |

At rate one sixteenth, [contact on products and a split by actual degree](sixteenth-product-bridge-03g.md)
add **17,320 safe errors**. The calculation covers 801,151 shapes on
every injective grid. Five Lean files verify supporting algebra including
the determinant, section prices and integer budget. The global bound uses
written geometry and exact arithmetic.

At half rate [a second polar count](mca-polar-deletion.md) adds another
**40,000** safe errors. The [terminal estimates](mca-deletion-terminal.md)
cover 414 triples and use a corrected derivative for the doubled
coefficient at index five. Lean checks the order saving, the tangent
estimate and the local chart identities. The full result is written.

At half rate [compressing the product of factors above their limits](mca-polar-compression.md)
adds **200,000** safe errors. The [regular estimates](mca-polar-terminal.md)
use [a derivative correction at two slopes](mca-polar-resultants.md).
The [rank replay](../../../scripts/probes/probe_mca_polar_compression.py)
checks six rank sums and the distribution of the remaining budget.
The [terminal replay](../../../scripts/probes/probe_mca_polar_terminal.py)
checks 414 triples, including ten separate cases. Lean proves the
finite allocation implication, the general mean bound, the index-five
block identities and the local valuation improvement under the chart
hypotheses. The geometry and the full safety implication remain written.

At half rate [polar intersections](mca-polar-orders.md) control the
orders of every fixed divisor of an auxiliary space, including
factors outside the primary. [Two marked order bounds](mca-two-mark-bounds.md)
and evaluation at the mean of four roots give another **230,000**
safe errors. The [rank replay](../../../scripts/probes/probe_mca_polar_orders.py)
checks four rank sums and 23 exclusions. The [terminal replay](../../../scripts/probes/probe_mca_two_mark_bounds.py)
covers 627 triples in 566,306 comparisons. Lean checks the weighted
moment and rank implication, the two-mark summation and both
quartic credits from local split charts. The geometry and assembly
remain written.
A second use of the two-mark tree [mixes the local credit with a global
degree bound](mca-mixed-credit.md). It reaches 345,881,824 safe errors
in 574,262 comparisons, below the compression bound. Lean checks
the averaging and determinant steps of this alternative.

At half rate [sharing one moving intersection](mca-clipped-rank.md)
and [nesting squarefree discriminants](mca-nested-discriminants.md)
add 765,000 safe errors over partial restoration, or 761,595 over
the degree-sixteen calculation. The [rank replay](../../../scripts/probes/probe_mca_clipped_rank.py)
reduces an excess of labels to a regular factor of index at most ten.
The [terminal replay](../../../scripts/probes/probe_mca_nested_discriminants.py)
rules out the required load in 474,380 comparisons.
Lean proves the [rank sum](../../../ArkLib/Research/ProximityGap/Frontier/McaRankBands.lean),
[share accounting](../../../ArkLib/Research/ProximityGap/Frontier/McaClippedMass.lean)
and [local discriminant bound](../../../ArkLib/Research/ProximityGap/Frontier/McaRootPackets.lean)
under their stated inputs. The geometric estimates and global
assembly remain written.

[Simultaneous Taylor conditions](mca-taylor-base-loci.md) and revised
profiles add **1,680** safe errors at sixteenth rate. Separating
the index-ten case already gives the gain with the earlier sections.
The Taylor charge removes the need for four extra splits there. At
eighth rate the [revised height comparison](mca-taylor-base-loci.md#eighth-with-off-core-coefficients)
adds **133** safe errors to the [off-core schedule](off-core-eighth.md)
or **125** to the [weighted schedule](mca-taylor-base-loci.md#eighth-with-weighted-contacts).
The latter reaches 751,836,996. These are separate comparisons.
Starting from the [two-root estimate](dual-contact-eighth.md), a
[Taylor price and a bound on the remaining primitive factor](mca-taylor-dual.md)
give **12,819** additional safe errors, reaching **751,864,643**.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaTaylorBaseLoci.lean)
verifies the mixed fourth- and fifth-power exclusions given the
geometric inputs. Exact replays cover 183,828 and 801,151 shapes at
eighth and sixteenth rates respectively. The geometric argument is written.
At eighth rate, [ordinary and weighted coefficient orders](mca-eighth-ordinary.md)
add **27,181** further errors and reach **751,891,824**. The new
estimates cover 374 multiplicity partitions of the coefficient.
[Splitting the early estimate by weighted degree](mca-eighth-split.md)
adds another **150,000** and reaches **752,041,824**. Below $8D$
the assigned product has only one factor, so the tighter bound on its
order applies during each division in the comparison.
[The six possible leading coefficients](mca-eighth-top.md) and a
two-unit gain in the discriminant estimate add **100,000** safe
errors, reaching **752,141,824**. The replay covers 183,828 shapes.
Lean proves the coefficient recovery and order implications for the
normalized blocks.

At half rate [two signed comparisons in degree sixteen](mca-degree-sixteen.md)
add 3,405 safe errors to partial restoration. The larger primary
height, one auxiliary index change and both signed sources are priced
in [the replay](../../../scripts/probes/probe_mca_degree_sixteen.py).
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaDegreeSixteen.lean)
checks the numerical implications and the limiting comparison.
The population, rank and geometric inputs remain external.

The earlier half-rate proof by [counting both orders at an intersection](mca-partial-restoration.md)
adds another 75,000 safe errors. Twenty divisions can be made with
no extra tightening in the highest-degree cases. Restoring four
derivative powers then suffices. Lean checks the [product of orders
at an actual message](../../../ArkLib/Research/ProximityGap/Frontier/McaPartialRestoration.lean)
and [budget implication](../../../ArkLib/Research/ProximityGap/Frontier/McaPartialBudget.lean).
The [exact replay](../../../scripts/probes/probe_mca_partial_restoration.py)
covers 2,279 allocations. The global geometric argument remains written.

[Reserving the terminal index](mca-taylor-reservation.md) is an
independent refinement of full Taylor restoration. It reduces the
weight cutoff before interpolation and charges each terminal index once.
The [Lean certificate](../../../ArkLib/Research/ProximityGap/Frontier/McaTaylorReservation.lean)
checks the dimension inequalities, the two terminal slots and the
tolerance implication. The degree-sixteen extension of partial
restoration gives the stronger endpoint.

At half rate [varying the scalar together with the four jets](mca-full-variations.md)
adds 212,631 safe errors. A derivative restores all but one order per
division even at singular points. The resulting multiplicity reduces
the cost of a proper intersection. The [replay](../../../scripts/probes/probe_mca_full_variations.py)
checks 41,820 local comparisons and 1,269 allocations.
Lean derives [full order and restoration](../../../ArkLib/Research/ProximityGap/Frontier/McaJetContact.lean)
from marked agreements, degree bounds and chart divisibility. It also checks the
[numerical implications](../../../ArkLib/Research/ProximityGap/Frontier/McaFullVariationBudget.lean).
The reduction from MCA to these inputs remains written.

At half rate [using the whole primary interpolation space](mca-moving-primary.md)
adds 20,308 safe errors. Small evaluation rank allows a common divisor
outside the grid. Large rank gives a lower bound on the moving part
of an intersection. Lean checks the [rank alternative](../../../ArkLib/Research/ProximityGap/Frontier/McaColumnShortening.lean)
and [numerical estimates](../../../ArkLib/Research/ProximityGap/Frontier/McaMovingPrimary.lean).
The geometric proof and its use for MCA remain written.

At rate $1/8$, [combining two root counts](dual-contact-eighth.md)
and charging each missing vertical order on a fifth-power coefficient
add **14,953** safe errors. Lean checks the summation and the
fifth-power contradiction. The complete argument includes written
geometry and a replay of all 183,828 shapes.

At rate $1/8$, [weighting low-contact sites](weighted-contact-eighth.md)
adds another **3,253** safe errors. Each witness must hit enough of those
sites to force a single interpolation equation. Lean checks the weighted
inequality for arbitrary contact maps. The full bound uses written geometry
and an exact replay of 183,828 shapes.

At rate $1/8$, [interpolating on the complement of a common core](off-core-eighth.md)
and charging each contact order add **33,794** safe errors. The proof counts
algebraic coefficient sections even when the separant vanishes on a witness.
The verifier covers 183,828 shapes. Lean checks the cleared derivatives,
contact identities and final arithmetic. The curve geometry remains written.

At rate $1/8$, [sharing the determinant bound](joint-contact-budget.md)
between exceptional sites and excess degree adds 32,000 safe errors.
Five failed pointwise tests are covered by coefficient sections.
The complete calculation checks 183,828 shapes. Lean proves four
of the inequalities used in the written argument.

At rate $1/16$, [retaining the last degree](sixteenth-combined-endgame.md)
and [splitting four linear classes](linear-combined-sections.md)
add another 10,000 safe errors on arbitrary injective grids.
The proof uses four new proper sections, each with a complementary
direct count, and verifies all 801,151 shapes.

At rate $1/16$, [larger finite interpolation spaces and separate
height and degree tests](sixteenth-scaled-windows.md) add another
30,000 safe errors to the graded result. Both choices fit the same
upper bounds on the amount charged for removing earlier factors.

At rate $1/16$, [narrower contact windows](sixteenth-contact-windows.md)
and [two simultaneous degree caps](joint-linear-terminal.md) add 66,000
safe errors to the [two-contact bound](quadratic-contact-rebates.md).
This holds on all injective grids. Lean checks the terminal comparisons
and budget subtraction. The geometry remains written and the finite
case split uses an exact integer and rational replay.

At quarter rate, [grouping factors by their exact multiplicity](quarter-multiplicity.md)
adds **12,993** safe errors on every injective grid. The only remaining
shape contains a squared quartic. Two intersections then force a
coefficient to vanish, while the Taylor equations force it to be
nonzero. Lean checks the [shape classification](../../../ArkLib/Research/ProximityGap/Frontier/QuarterMultiplicityGroups.lean)
and [numerical implications](../../../ArkLib/Research/ProximityGap/Frontier/QuarterMultiplicityContact.lean).
The geometry remains written. The [arithmetic verifier](../../../scripts/probes/probe_quarter_multiplicity.py)
checks 112 local implications and 64,360 terminal triples.

At quarter rate, [a mixed resultant](quarter-sylvester.md) adds
**37,007** safe errors on every injective grid. A local cancellation
between the fourth power and the mixed second derivative forces the
resultant to vanish. Clearing the leading coefficient then gives a
linear relation at enough marked sites. Lean checks the
[local cancellations and determinant orders](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSylvesterOrders.lean)
and [aggregate inequalities](../../../ArkLib/Research/ProximityGap/Frontier/QuarterCoupledContact.lean).
The [arithmetic replay](../../../scripts/probes/probe_quarter_sylvester.py)
covers 64,360 triples. The geometric argument and assembly remain written.

At quarter rate, [retaining high-order contacts](quarter-high-tail.md)
adds **20,000** safe errors. The discriminant estimate uses every site
of order at least six. A separate charge pays for restricting the
local order reduction to orders six and seven. The independent replay
checks all 64,360 terminal triples. Lean checks the forcing inequalities,
the graph charge and the budget.

The [enlarged joint-degree-two comparison](quarter-joint-two-extension.md)
adds another **11,800** safe errors at quarter rate. The full written
argument checks all 64,360 allocations, including 58 endpoint comparisons
for the larger source. The local inequalities and the final budget
comparison are in Lean.

At rate $1/4$, the [order-eight contact argument](quarter-eighth-contact.md)
adds **3,400** safe errors to the filtration estimate. When the fourth-jet
coefficient is nonzero, its leading coefficient controls the sites of
contact at least eight. A weaker comparison covers the zero case.
The root count and final inequalities have Lean proofs. The geometry
and terminal traversal remain a written argument with exact checks.

At rate $1/4$, [using the filtration from degree five](quarter-filtration-extension.md)
and separate value caps for the two contact comparisons adds 1,800
safe errors beyond the degree-nine estimate. Lean checks the forcing
inequality and the numerical excesses. The geometry and its application
to all 64,360 profiles remain written.

At rate $1/4$, [a degree-nine band](quarter-ninth-band.md) adds
12,650 safe errors by moving the index-five cutoff and extending the
index-four argument to height 215. Lean verifies the implications
of both order comparisons. The full result uses written geometry.

At rate $1/4$, [weighted contact and a local order reduction](quarter-contact-discriminant.md)
add 15,911 safe errors. Two discriminant bounds force a rational graph
through many sites. Witnesses outside that graph can hit few of them.
Lean proves the integer contact estimates. Factor selection, the local
valuation argument and geometric cuts remain written.

At rate $1/4$, [reserving the final factor](quarter-mca-reserved.md)
through three rounds and [applying the fourth-power argument](quarter-fourth-reserved.md)
adds 57 more safe errors. Lean proves the optimal price under the three
nested allowances. The geometric application remains written.

At rate $1/4$, [two slopes and the fourth power of the first jet](pp26-fourth.md)
add 4,382 safe errors on every injective grid. Failure of both slope
tests forces a low-degree rational description or a smaller support.
Lean checks the alignment and witness identities. The complete argument
uses written geometry and an exact arithmetic replay.

At rate $1/16$, [two contact bounds on quadratic equations](quadratic-contact-rebates.md)
add 15,673 safe errors. A [proper section on the separant graph](separant-graph-sections.md)
reduces the cost of the degree-thirteen case. The written proof and exact
replay include the leading coefficient's zero locus. Lean checks the algebra
of the two contact bounds.

At rate $1/16$, [interval bounds retaining the last factor](pp26-clips.md)
add 48,327 safe errors. The proof charges each signed section to the
degree and index at entry. Exact interval checks cover the narrow join
at degree thirteen. Lean verifies the accounting inequalities.

At rate $1/8$, [projecting the first round of derivative products](projected-eighth.md)
adds 1,000 more safe errors on every injective grid. The proof charges
each removal before taking the maximum of the three unit prices.
Lean checks the chamber and budget arithmetic. The geometry is written.

At rate $1/8$, [retaining the exponent caps through both quotient
differences](retained-cascade.md) and adapting the auxiliary height
to the factor add 25,000 safe errors on every injective grid.
The written argument uses a parity correction in the lattice count.
Lean verifies the exponent and height algebra and the budget arithmetic.

At rate $1/8$, [derivatives of sparse separants](pp26-cascade.md)
give a direct count in the low-index cases. Combining that count with
the tighter caps throughout interpolation and division adds 199,888
safe errors for every injective grid. Lean checks parts of the proof.
The full argument uses written geometry and an exact arithmetic certificate.

At rate $1/8$, [partial summation over three rounds](pp26-eighth.md)
uses the degree of the final factor to reduce earlier charges. It adds
35,112 safe errors. At rate $1/16$, [an extra degree constraint on a
quadratic graph](pp26-sixteenth.md) and a reservation for the final
factor add 24,000. Both proofs cover all injective grids. Lean verifies
parts of the accounting and the graph constraints. The geometric
arguments and their application to the production bounds remain written.

At half rate [two products of derivatives](mca-derivative-products.md)
add 201,061 safe errors on every injective grid. Keeping two products
of the fourth derivative with partials of the active equation bounds
its surviving powers. A volume calculation includes the cost of both
defining equations. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaDerivativeProducts.lean)
checks the numerical implication given the rank, volume and counting
inputs. The proof of those inputs remains written.

The preceding half-rate [mixed graph argument](mca-mixed-graph.md)
adds 156,000 safe errors. Keeping the fourth derivative in the same
degree bounds as the lower jets reduces the cost at the largest index.
The last factor is treated by retaining entire Newton edges and
counting the labels lost when removing factors of a coefficient.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaMixedGraph.lean)
checks the resulting numerical bounds from rank and mixed-volume inputs.
The geometry and the use of those inputs for MCA remain written.

At half rate [reserving three units of derivative index](mca-reserved-degree.md)
adds 450,000 safe errors on all injective grids. The proof uses
different auxiliary sections for three separate degree tests and
a fourth weight interval for fifth powers of the first derivative.
Lean checks the budget comparison and the net dimensions with the
calculated ranks as inputs. The geometric argument remains written.

The [shared degree charge](mca-shared-price.md) adds 1,250,500 safe
errors beyond the revised local spaces at half rate on every injective grid. The large factors and
the following interpolation round spend disjoint parts of the primary
degree. For the remaining equation a discriminant estimate controls
the variance of the root counts. The production implication uses
written geometry and exact rank calculations.

[Bounding the opposite signatures](bounded-opposite-palette.md) extends
the [paired-target](quarter-paired-targets.md) quarter-rate ceiling of
**792,723,456** to field orders from $2^{254}$ up to but excluding
$68780724271634431287498827087055125251718281701899335370446535927681171587072$.
[Allocating multiple hits](quarter-multihit-staircase.md) gives
**792,723,455** from $2^{254}$ up to but excluding
$34139637968562887330542428132017158847831967947978157083548567206281900720128$.
The first interval includes the BLS scalar field. Both results use
the supplied smooth domain and every positive interleaving width.
At half rate,
[159 field intervals](mca-pole-intervals.md) refine the two uniform
ceilings for intermediate field orders. An alternative proof using
[balanced discriminant weights](mca-balanced-discriminant.md)
gives a weaker first-failure floor of 342,376,625.

The [revised local spaces](mca-universal-chart.md#improving-the-first-failure-floor)
add 19,500 safe errors to the two-chart bound at half rate. The proof changes the
cutoffs and the monomial spaces for two interpolation rounds and
the index-four argument. The arithmetic is executable. The geometric
argument remains a written proof.

The [two-chart comparison](mca-local-charts.md) adds 111,600 safe
errors at half rate. The same determinant permits different local
Taylor relations at different grid sites. Lean verifies selected
coefficient and summation arguments. The production result uses
written geometry and two numerical calculations.

The [discriminant of the separant](mca-separant-discriminant.md)
adds 84,351 safe errors at half rate on arbitrary injective grids. The
argument separates repeated factors at marked sites from distinct factors
on the whole grid. Lean checks the determinant cost and numerical
implications assuming the geometric bounds.

[Dividing the replacement by the surviving factor](mca-paired-removal.md)
adds another safe error, including the cost of common zeros.
The [fourth cap on the graph](mca-four-caps.md) adds one more safe
error by accounting separately for the case with one remaining factor.
The [reciprocal jet calculation](mca-infinity-determinant.md) adds six
safe errors by sharing one local chart and charging the fourth derivative
through a separate grading. The preceding
[half-rate degree calculation](mca-pooled-degrees.md) increases the
first-failure floor by 4,041 using the second derivative multiplied by
the separant and a single allowance across successive factor removals.
The result holds on arbitrary injective grids at this length. Lean
checks selected algebra and counting implications.

The [half-rate pole construction](mca-pole.md) places the common zeros
above one and assigns extra agreements above minus one.
At the BLS scalar prime, moving the zeros to an ordinary fibre lets
[both pole derivatives supply labels](mca-pole-derivative.md). This gives **520,091,245**. For $2^{254}\le p<2^{256}$ with $2^{30}\mid p-1$,
the same note gives **520,092,661** outside a set of fewer than $2^{123}$
exceptional primes. [Using both anchors in the norm count](mca-dual-prime.md)
improves this to **520,092,587** outside fewer than $2^{120}$ primes.
At quarter rate the [one-site interval](quarter-interval.md) extends
the ceiling **792,723,456** up to a strict cutoff near
$1.08116\cdot2^{255}$. These are written bounds with integer verifiers.

For the BLS12-381 scalar field, [reading a list through two derivatives](mca-derivative-pole.md) and [moving the padding to an eighth root](mca-phase-collisions.md#moving-the-padding-changes-the-answer) give the stronger half-rate ceiling **520,091,245**. The [transfer theorem](../../../ArkLib/Research/ProximityGap/Frontier/McaProjectedList.lean) and [counting inequalities](../../../ArkLib/Research/ProximityGap/Frontier/McaPhaseCollisions.lean) are kernel-checked. The [mask counts](../../../scripts/probes/probe_mca_phase_collisions.py) and [BLS separation certificate](../../../scripts/probes/probe_mca_derivative_pole.py) use external verifiers. The same construction gives **520,092,596** outside fewer than $2^{117}$ exceptional primes in the stated range. The table retains the uniform bound.

With a [common denominator of bounded degree](mca-common-denominator.md), the first failure is exactly $n-k-d+1$ on the intervals specified there. [Repeated sums](mca-repeated-sums.md) give a partial converse. [Three regions](mca-three-regions.md) and [a moving direction](mca-moving-direction.md) obstruct extending it to arbitrary pairs. In the linear budget regime [reversing the cubic correspondence](mca-missing-triples.md) gives additional necessary conditions at the unresolved half-rate predecessor.

At $65497\cdot2^{240}+1$ and $118897\cdot2^{238}+1$ the
[transferred derivative exclusions](mca-derivative-fields.md)
give **520,092,586** and **520,091,249** respectively, with no
exceptional-prime proviso. These are written, field-specific results.

At the half-rate BLS ceiling of 520,091,245 errors,
[one family of marked agreements](mca-characteristic.md)
already forces both rows to be global codewords in any different
characteristic, even with new labels. A [second construction](mca-exact-supports.md)
forces the same conclusion with exactly 553,650,579 hits for each of
the B+1 designated polynomials. With a suitable choice of translations,
[arbitrary replacements within the quotient family](mca-quotient-choice.md)
still force global target rows. The [sharp small-family test](mca-forced-lift.md)
also applies throughout the unresolved half-rate interval. These
are obstructions to preserving specified supports. The numerical
threshold bounds are unchanged.

At the BLS scalar prime, [counting components on a surface](mca-surface-rows.md)
gives a separate restriction at all four rates. Any equation through one
scalar witness per label in a budget violation at $A\ge k$ agreements must
have total degree at least **5,551,489,667,142,660,844** over the function
field. This uses [constant covers](mca-constant-cover.md) and the
[weighted hit determinant](mca-signed-hits.md). At 553,650,580 agreements
and half rate, the value-degree cap of 100 excludes equations through
total degree $15\cdot10^{34}$, improving the earlier
[scalar derivative bound](mca-scalar-curvature.md). Forcing such an equation
at that agreement count remains open.

### Specific domain bounds

The [17 December comparison](bounds-2026-12-17.md) shows the remaining
intervals at all four rates and the gains over finite Johnson and the
first-order limit of Dao, Kominers and Thaler. It separates written
arguments from end-to-end Lean bounds.

The [resultant list proof](resultant-list-floors.md), its
[stabilized quarter-rate extension](mixed-resultant-quarter.md),
[repeated elimination](recursive-resultants.md#production-certificates),
[unrestricted source counts](unrestricted-resultant-floors.md),
[pinned Taylor cuts](pinned-list-floors.md),
[weighted list certificates](weighted-list-profiles.md),
[tapered list profiles](graded-list-layers.md) and the
[nested-support MCA theorem](../../../ArkLib/Research/ProximityGap/Frontier/Cubic18Production.lean),
together with the failure witnesses below, bound both operational answers on **each**
smooth domain of length $2^{30}$,
at every positive width and tolerance $2^{-128}$ for primes
$P_{\rm BLS}\le p<2^{256}$. The entries are inclusive bounds on the
first failing error count. For a lower bound $a$ and upper bound $b$, the
unresolved tests are $a$ through $b-1$.

| Rate | MCA lower bound | MCA upper bound | List lower bound | List upper bound |
|---|---:|---:|---:|---:|
| 1/2 | 339,863,061 | 520,093,677 | 347,782,882 | 524,287,996 |
| 1/4 | 582,921,401 | 792,723,457 | 594,662,866 | 794,820,609 |
| 1/8 | 744,940,682 | 926,941,185 | 757,021,939 | 931,135,489 |
| 1/16 | 852,453,929 | 1,000,341,505 | 863,267,039 | 1,002,438,657 |

The MCA proof charges the cubic term once across all top separant stages.
[Three parent coordinates and nested supports](mca-cubic-parents.md)
give **339,863,060**, **582,921,400**, **744,940,681** and **852,453,928**
safe errors. These improve the [previous certificates](../../../ArkLib/Research/ProximityGap/Frontier/_S16L30OneCubicProduction.lean)
by 565,329, 762,062, 507,355 and 379,673 respectively.
`Cubic18.all_width` needs only an injective grid and a prime
$p\ge P_{\rm BLS}$. The theorem `Cubic18.production` also assumes a
smooth grid and $p<2^{256}$. It bounds the first failure returned by
`RankReview.mcaAnswer` on both sides, including the half-rate ceiling
of 520,093,677 from [adjacent poles](../../../ArkLib/Research/ProximityGap/Frontier/McaPoleProduction.lean).

For comparison, [degree-dependent supports](grade-dependent-half-mca.md)
give a first-failure lower bound of 334,706,660 at half rate.
[Rebalanced classes](rebalanced-class-mca.md) give 576,700,577 and
848,180,801 at quarter and sixteenth rates. The
[shifted cubic proof](shifted-cubic-mca.md) gives 739,433,444 at eighth
rate. The table improves these four lower bounds by **5,156,401**,
**6,220,824**, **5,507,238** and **4,273,128** in rate order.

The list lower bounds exceed the earlier [adaptive half-rate](staircase-half-adaptive.md)
and [coupled lower-rate](lower-rate-exchange.md) estimates even in the
upper part of the field band. The pinned agreement argument shortens the
Taylor prefix of each cut by the number of shared sites. At all four rates,
elimination continues on singular solutions to an ordinary root count.
For $p<2^{255}$ the half-rate list ceiling becomes **524,287,975** and
the MCA ceiling becomes **520,093,643**. At the BLS scalar prime the
half-rate ceilings drop further to **520,093,634** for MCA and
**524,287,964** for list decoding.

The [positive-jet cover](positive-jet-covers.md) counts rows and columns
at each displacement. The [quadratic rank bound](quadratic-taylor-parent.md)
identifies constraints that share a common polynomial factor. Applying it
to [the production matrices](taylor-parent-mca.md) improves the first three
rates. A [cubic identity](cubic-parent-mca.md) also improves the sixteenth
rate. The two steps together add **226,215**, **264,736**, **100,914** and
**194,135** safe errors to the positive-jet bounds in rate order.
[Changing the supports](shaped-cubic-mca.md) adds another **458**,
**8,825** and **15,785** at quarter, eighth and sixteenth rate.
[Decreasing the scalar degree budget](shifted-cubic-mca.md) by one
per top-jet derivative adds **3,724**, **3,850**, **3,398** and **3,132**
safe errors across the four rates.
The [padded transfer](padded-deep-mca.md) supplies the MCA failures, with
[parent-dependent prices](mca-pole-adjacency.md) in the
[half-rate proof](../../../ArkLib/Research/ProximityGap/Frontier/McaPoleProduction.lean).
The list proof combines [a decreasing degree cap](staircase-lists.md),
[triangular contact in order-three interpolation](triangular-three.md)
with [both orientations and optimized scores](oriented-stronger.md), the [cubic construction](../../../ArkLib/Research/ProximityGap/Frontier/CubicPrizeFailure.lean)
and the earlier lower-rate witnesses.

At each of the four rates, [full maximum list sizes](../../../ArkLib/Research/ProximityGap/Frontier/McaProjectionProduction.lean)
agree at all positive widths through **435,659,284**, **690,868,655**,
**839,422,201** and **927,300,165** errors respectively. This holds for
every injective grid of length $2^{30}$ over [any finite field](field-size-projection.md)
of characteristic at least the dimension and order above
$\lfloor P_{\rm BLS}/2^{128}\rfloor$, including both named primes.
At half rate, the [graded third-order proof](third-graded-bridge.md)
extends the comparison to **440,709,899** errors for all primes at
least the BLS scalar prime. Its line charge gives 77 bits through
344,548,885 errors. The written 128-bit result at that radius needs
additional geometry.
These radii concern equality across widths. The value of the common maximum
can still exceed the list budget.

[Width independence on smooth domains](smooth-width-all-rates.md) also
holds at every length and all four rates when $q\le 2^{340\cdot2^{120}}$.
Lean proves that the first failing list count is the same for any two
positive widths. The numerical value still depends on the scalar problem.

The [single-deletion theorem](puncture-transfer.md) also connects the two
safety tests. At any integer error count $r$ with $k+r<n$, for $2^{128}\le q\le2^{229}$
and $n\le2^{30}$, full-domain MCA safety implies list safety with
the original budget on the same grid or any single deletion. In the BLS
range a quantified extra allowance remains. The implication alone gives
neither exact threshold.

The [projection criterion](mca-projected-supports.md) eliminates guessed challenge values from the exact MCA test throughout this field range. [Lean verifies the equivalence](../../../ArkLib/Research/ProximityGap/Frontier/ProjectedMcaSupports.lean) with the scalar tolerance. It still leaves a large search over error vectors and supports.

For **every** smooth prize domain with $B=\lfloor q/2^{128}\rfloor\le4$, the first failing count equals $B$ at every prize rate and positive width. The missing length-16 half-rate case follows from a [written cubic-pencil classification](sixteen-mca-cubics.md) with an exhaustive modular verifier. Only characteristics 17 and 31 admit five hits at three errors there, and neither admits budget four.

At length 16 and quarter rate, the first MCA failure is **eight errors**
for every budget **16 through 28** and every positive width, including
extension fields. The [seven-error census](sixteen-mca-seven.md) and
[three smaller characteristics](sixteen-cubic-triangle.md) bound the
preceding count by 16. Completing [two outside decoders](sixteen-cubic-double-extra.md)
gives 29 bad labels at eight errors. Lean checks the field-size window,
hole completion and local MCA events. The finite censuses and specialization
use exact external computations. A [coupled Gram bound](sixteen-cubic-coupled-gram.md)
gave the cap 71. On smooth grids in characteristic zero or with
$p^b>2^{160}$, [matching prices](sixteen-cubic-matching-prices.md)
and [joint matching charges](sixteen-cubic-joint-matchings.md)
gave 68 and 67 respectively. [Shortening at pairs and triples](cubic-anchor-shortening.md)
then gave 66 uniformly and 65 under the matching guard.
[Closing common pairs](cubic-pair-closure.md) and
[excluding the resulting design](cubic-design.md) give **59**
on every injective sixteen-site grid. Under the smooth-grid guard,
[the seven-cubic classification](sixteen-cubic-seven-rigidity.md)
gives 58 when no selected support has a six-site or larger core.
This leaves **29 ≤ M₈ ≤ 59** on smooth grids in
characteristic zero or above 113. The local bound of 15 through one
pair is [attained](saturated-cubic-pair.md). At budgets **59–279**
the first failure is nine or ten. For **266–279** it is exactly ten when
$p^b>2^{160}$ with $b=|⟨p,-1⟩ \bmod 16|$, by the
[nine-error bound](sixteen-cubic-all-directions.md). The upper bounds
are written proofs with exact arithmetic checks and Lean lemmas for
the numerical and packing arguments. Budget 29 remains open.

[The complete table through budget fifteen](mca-budget-fifteen.md#all-intermediate-budgets) now covers every smooth dyadic domain of length at least 16, all four rates and every positive width. At length 16 and half rate, [the eleven-scalar exclusion](mca-eleven.md) gives exactly ten bad scalars at four errors for $10\le B\le14$. Thus the first failing count is five for $10\le B\le15$. This combines a written proof and an exhaustive cyclotomic computation. Lean verifies the [second-moment step](../../../ArkLib/Research/ProximityGap/Frontier/McaElevenIncidence.lean).

The [secant bound](mca-secant-list.md) controls the number of bad labels by the larger of $e+1$ and the joint list size at doubled radius. Lean checks the bound directly on the MCA bad set. Two smooth examples show that the affine exception is necessary and that reducing the radius by even one site can fail. At length 32, [connected supports](mca-double-cover.md) force [two triangles sharing one edge](mca-quartic-triangles.md). In the final integer check 64 pairs survive disjointness and none retain the two required common sites. Thus at $k=16,B=8$ the maximum at seven errors is eight and the first failing count is eight. This is a written proof with an exhaustive integer verifier.

A [39-support reconstruction](mca-small-sample.md) gives a new written reduction at the half-rate predecessor for $n=2^{30}$. If a line has at least 268,435,457 bad scalars, **some** sample of at most 39 error sets determines the syndrome line with no field labels. The finite-field probe passed 1,728 reconstructions. Searching all such samples remains impractical.

At 268,435,455 errors in the half-rate code, [unlabeled reconstruction](mca-apolar-reconstruction.md) shows that any 89,478,488 of the error sets of a family exceeding 268,435,456 labels determine its syndrome line. With one marked syndrome given, 19 further supports suffice. When all supports are known, intersecting the spans of their pairwise unions recovers the line. The written result applies to arbitrary grids, and the control recovers all 18 hits on the 64-site example. Existence at production length on a smooth domain remains open.

For each fixed agreement fraction above $\sqrt{65/2}-5$,
[the colon ideal proof](mca-colon-ideal.md) gives a written
half-rate bound linear in the length, on arbitrary injective
prime-field grids in every positive width. Its nine explicit rows
at length $2^{30}$ include first failure at least **321,174,971**
for $p\ge2^{202}$ at tolerance $2^{-128}$. The bound uses both
the denominator's zeros and the first-order contact at hits.
Lean checks the local ideal identity and numerical implications.

For varying lengths, [intersecting local images](mca-block-intersection.md)
gives a written half-rate bound $M<2^{28}n$ at $\lceil0.70177n\rceil$
agreements on every injective prime-field grid and every positive
width. At length $2^{30}$ it gives safety through **320,222,024** errors
for $p\ge2^{170}$. This extends the [residual intersection](mca-residual-quotient.md)
and [extra local multiples](mca-packet-projection.md) results. The $n$
and $2n$ budgets remain open.

The earlier [weighted interpolation](linear-mca-occupancy.md) and a [quarter-rate reduction to a fixed rational list](quarter-linear-mca-occupancy.md) give written bounds linear in length at explicit agreement fractions below $\sqrt{R}$ under the characteristic and length hypotheses there. They do not imply a linear bound all the way to capacity.

The [first-prime half-rate reconstruction](half-quartet-exceptional-ratios.md) and [second-prime eighth-rate restrictions](eighth-planar-progress.md) limit the possible equality cases at the lower ends of the named intervals. Their arithmetic tests and the Lean uniqueness theorem do not decide existence. The named intervals below are unchanged.

### Earlier joint Lean bracket and named benchmark fields

In the sponsor's stated range one Lean theorem now bounds **both challenges at all four rates**. For every prime $p$ with $P_{\mathrm{BLS}}\le p<2^{256}$ (the BLS12-381 scalar field and above), every smooth domain of order $2^{30}$ in $\mathbb F_p$ and every positive width, the first failing list counts lie in [344,324,637; 524,288,001], [590,526,858; 796,917,761], [753,349,118; 931,135,489] and [859,955,370; 1,002,438,657] in descending rate order, and the first failing MCA counts in [332,922,881; 524,288,001], [570,425,345; 796,917,761], [734,003,201; 931,135,489] and [843,055,105; 1,002,438,657]. For $p<2^{255}$ both rate-1/2 ceilings drop to 524,287,992. Every lower end lies beyond the Johnson count; the windows are 0.13 to 0.19 of the length wide. The list floors come from order-three hidden-derivative interpolation on capped partition supports with a tiered separant charge (order four provably does not fit the budget), the MCA floors from first- and second-order certificates, and the ceilings from reserved-fibre, signed one-anchor and two-anchor constructions; an explicit order-$2^{30}$ subgroup of the BLS12-381 field instantiates every hypothesis. [Bracket theorem](../../../ArkLib/Research/ProximityGap/Frontier/SponsorRegimeBracketV4.lean) · [List floors](fourth-order-list-bounds.md) · [Rate-1/2 ceiling](sponsor-regime-ceilings.md) · [Order-three list bounds](third-order-list-bounds.md) · [Half-rate ceiling](anchored-half-rate-sponsor-list.md)

At the two designated benchmark fields, the first prime has exact MCA first failures of **536,870,912** at rates $1/8$ and $1/16$. The second prime has an exact MCA first failure of **715,827,882** at rate $1/16$. The other **five MCA** and **eight list** integers remain open. Determining one requires either evaluating its rank criterion or proving safety through some $e-1$ and exhibiting failure at $e$. For example, the first prime's quarter-rate case already has an exact polynomial test for its first unresolved count. At both first-prime half- and quarter-rate candidates, a source Möbius map cannot carry one required fiber to the second and then to the third. Existence without this symmetry remains open. [Named numerical results](integration-assessment-2026-11-21.md) · [Quarter-rate equivalence](quarter-successor-split-pencil.md) · [Three-fiber obstruction](quarter-successor-mobius-progressions.md) · [Distance from successive rotations](successor-fiber-rotation-distance.md) · [Exact distance from the half-rate septic witness](half-septic-deformation-distance.md) · [Reconstructing split fibers and testing their union](split-pencil-square-completions.md)

The table gives **first failing integer error counts** at length $2^{30}$ and tolerance $2^{-128}$. An interval includes both endpoints. A single number means safety at the previous count and a failure witness at that number. The two fields have bad-label or list budgets $2^{30}$ and $2^{31}$, respectively.

| Rate | First prime MCA | Second prime MCA | First prime list | Second prime list |
|---|---:|---:|---:|---:|
| $1/2$ | 268,435,457–313,174,699 | 314,070,001–369,098,752 | 324,049,862–494,925,579 | 324,049,862–494,927,053 |
| $1/4$ | 447,392,428–480,946,859 | 536,080,001–553,648,128 | 555,064,643–763,363,329 | 555,064,644–771,741,023 |
| $1/8$ | **536,870,912** | 671,088,640–679,477,248 | 714,302,916–918,552,532 | 714,302,916–918,552,563 |
| $1/16$ | **536,870,912** | **715,827,882** | 823,352,014–989,855,731 | 823,352,015–989,855,740 |

At P2, [charging the losses of tangents on the head line](mca-covered-hits.md)
adds 40,000 safe half-rate MCA errors and 50,000 safe quarter-rate
MCA errors. The two largest integer bills are 2,147,480,933 and
2,147,483,288. Lean checks the new counting lemmas. The surface
arguments and complete numerical allocations are written and executable.

[Branch costs](contact-branches.md) and [component counts](contact-components.md)
improve all eight written list lower bounds over the
[first contact profiles](short-contact-profiles.md). The
[half-rate comparison](contact-half-limit.md) reaches the same count at
both budgets. At the two lower rates the [reduced discriminant](contact-discriminant.md)
controls components with a repeated factor. [Restricting which sites a
component can hit](contact-support.md) gains 31 and 4 more safe errors
at budget $n$. Together these changes add
535,918, 408, 503,204 and 997,296 safe errors at P1, and 535,918, 409,
503,204 and 997,297 at P2. Lean checks branch inequalities from explicit
inputs. The geometric arguments remain written, with executable integer
and interval checks.

At half rate, [the two-fibre allocation](two-fibre-limit.md) cannot
raise either construction's gain by one more site using the same formal
labels. On the first prime, a [six-column test](shifted-pair-extraction.md)
recovers the missing site for any supplied pair exceeding the MCA budget
at 268,435,457 errors. [Erasure recovery](shifted-pair-erasure.md)
handles up to 89,478,483 missing sites. If a realized pattern is supplied,
the [fixed checks](shifted-check-distance.md) have distance 268,435,455
modulo the common translation and exceptional rescaling. The [cubic relation](shifted-coset-cubic.md)
and [nearby private sets](shifted-marked-list.md) exclude structured
error sets. Existence on the production subgroup is open.

At rate $1/16$, [eight pairs of adjacent anchors](adjacent-anchors.md)
give 1,089,949,296 messages at 989,855,731 errors for the first prime and
2,209,948,679 messages at 989,855,740 errors for the second. Each row
uses a single centre. Two counts of each union agree. Lean verifies
the field identities and the lift from an integer census. The enumeration
is external to the kernel. The gains are [optimal within the specified
finite dictionary](adjacent-anchor-limits.md). The global safety
endpoints remain separate.

At quarter rate on the second prime the [variance calculation](mca-quarter-variance.md)
certifies safety through 536,020,000 errors by a written argument and
integer replay. [Integer head occupancy](integer-head-occupancy.md) adds
10,000 more. [Retaining height and strict weight](strict-weight-head-moments.md)
adds 5,000, then [coupling quotient degree and order](coupled-quotient-moments.md)
adds 8,000 for a written first-failure floor of **536,043,001**.
The [formal received-line proof](received-line-quarter-safety.md) reaches
**531,217,287** safe errors on every injective grid. The
[cofactor selection proof](received-line-cofactor-quarter.md) adds **404,586**
more for a total of **531,621,873**. [Sharing the companion degree](received-line-shared-quarter.md)
adds **218,419** to reach **531,840,292**. [Separating the cases through
nine heads](received-line-nine-head-quarter.md) adds **23,708** and reaches
**531,864,000** safe errors. Accounting for [missing contacts on repeated
cofactors](received-line-compatibility-reserve.md) adds another **1,250**.
[Integer occupancy on repeated factors](received-line-integer-occupancy-reserve.md)
adds another **69,750**, reaching **531,935,000** safe errors in Lean.
The gap to the written safety endpoint is **4,108,000** errors.

At the second prime [multiple ordinary orders](mca-half-layers.md),
[two slope equations](mca-mixed-slopes.md), [interpolation modulo
one factor](mca-factor-quotient.md) and [the negative curve test](mca-nef-alternative.md)
raise the written half-rate lower bound to 314,030,001.
The [Lean allocation](received-line-integer-occupancy-reserve.md) proves safety
through 311,950,000, leaving a gap of **2,080,000** errors to the written proof.
The integer replay covers 367 intervals. The geometric proof remains external to Lean.

At half rate [six vector septics](septic-half-mca.md) give
2,164,260,867 bad scalars at 369,098,752 errors on the second prime.
An [optimality calculation](septic-substitutions.md) covers rational
affine transforms of these six pairs after any power substitution,
with a free choice of receiver. [Lean checks the actual second-prime
failure](../../../ArkLib/Research/ProximityGap/Frontier/SepticHalfFailure.lean).
The exclusion is a written proof with exact checks. A
[sampling argument](septic-all-heads.md) proves the same optimum
for any number of folded messages using two fixed multipliers
on the 16-site quotient, subject to the stated degree and
multiplicity bounds. This includes both residues 0 and 1 modulo
$2^{26}$ with an arbitrary common polynomial factor.

At the first prime the [half-rate quotient bound](first-half-quotient16.md)
gives 313,174,699 for any number of scalar quotient words with a
common direction. [Rational factor restrictions](first-prime-quotient-factors.md)
cover both half and quarter rate in the four-head allocation test.
The [rank transfer](pencil-rank64.md) concerns three partial fibers
on the 64-site quotient. It allows the interpolation degree to increase.

For four heads at the second prime, if the projective tuple of
triangle determinants descends to the indicated quotient,
[the incidence bound](quartet-quotients.md) gives 553,648,128 at
quarter rate and confines eighth rate to two consecutive
possibilities. None of these restrictions on witnesses or
quotients is assumed in the table.

The earlier [two rank drops](mca-two-rank-drops.md) improved the
second-prime half- and quarter-rate MCA ceilings by one error apiece.
Both proofs use the
last available polynomial degree to obtain two extra incidences.
Lean checks the collision estimates and the union arithmetic. The
full construction and proof of nonjointness remain external.

[Splitting the common zeros between two fibres](named-two-fibres.md)
gives the half-rate list ceilings. At eighth rate, the [signed opposite fibre](named-cubic-opposite.md)
and [reciprocal pole](reciprocal-pole-eighth.md) give two ways to add
agreements. A [third fibre](quarter-fibre-reserve.md) holds the common
zeros. [Subtracting the overlap](pole-overlap-refinement.md) then lowers
the previous ceilings by **11** and **4** errors overall, to **918,552,540**
and **918,552,565**. The [fourth-root palettes](fourth-root-palettes.md)
then lower the first-prime ceiling to **918,552,539** by serving both
orientations around the common zeros. [Eight reserved fibres](eighth-root-palettes.md)
give **918,552,532** and **918,552,563**, respectively, by combining
values at the six additional roots and removing duplicate trees.
Lean checks the lift under its finite family hypotheses
and the allocation and overlap arithmetic. The support counts come from
an exact external census. The [negative-doubling construction](new-quotient.md#the-two-named-prime-fields)
gives the first-prime quarter-rate ceiling. The
[six-anchor census](quarter-six-anchors.md) gives the second-prime
quarter-rate ceiling. These six ceilings have written proofs and
exact integer checks.

The three exact MCA counts execute in Lean. On the second prime [the eighth-rate theorem](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeUnconditionalSafety.lean) certifies safety through **671,088,639** errors. Thus **671,088,640** is a lower bound on the first failure. Lean also certifies safety through [311,950,000 and 531,935,000](received-line-integer-occupancy-reserve.md) errors at half and quarter rate. The [quarter-rate operational answer](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineOccupancyQuarterAnswer.lean) lies between 531,935,001 and 553,648,129 on every smooth domain in this field. The table's half- and quarter-rate lower endpoints still use written geometry alongside Lean interpolation, determinant and counting results. [Second-prime kernel floors](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeUnconditionalSafety.lean) · [Polar floors](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimePolarSafety.lean) Scalar and positive-width list budget tests coincide at these parameters. Every named list safety endpoint in the table exceeds the finite Johnson radius at its literal field budget. The half-rate bounds use derivatives of the coefficients of an interpolated equation. At 539,340,518 quarter-rate errors on the first prime, relations among logarithmic derivatives of the polynomial solutions force a degree-at-most-597 map of the projective line with too many completely split fibers. On the second prime at 547,807,172 errors, the same construction forces degree at most two, while the differential equation has at least three poles counted with multiplicity. At 538,870,914 quarter-rate errors on either prime, two independent proofs bound the list. The rational midpoint gives the first-prime budget directly. Comparing the branch discriminant with the height of a four-term unit equation gives the stronger cap of 510,014 words. Explicit received words give the failure bounds; at rate $1/8$ the ceilings 920,649,729 and 921,814,814 are kernel-checked on every smooth domain of order $2^{30}$ at every width, by a sixteen-anchor congruence allocation with a kernel-evaluated overlap bound. [Rate-1/8 congruence lists](list-congruence-upper-bounds.md) · [Half-rate joint occupancy and coefficient proof](half-list-joint-occupancy.md) · [Earlier half-rate second moment](half-list-quadratic-variance.md) · [First-prime eighth-rate discriminant](eighth-list-quartic-discriminant.md) · [First-prime cofactor and split-fiber proof](quarter-list-darboux-cofactors.md) · [Second-prime pole-count proof](quarter-list-second-darboux.md) · [Rational midpoint proof](quarter-list-rational-midpoint.md) · [Four-term bound on both primes](quarter-list-four-term-units.md) · [Cubic primary interpolation](joint-list-contact-boards.md) · [Second-prime sixteenth-rate bound](sixteenth-list-joint-quotient.md) · [Quarter-rate witnesses](quarter-locator-reweighting.md) · [Eighth-rate witnesses](staggered-locator-anchors.md) · [Named MCA evaluator](../../../ArkLib/Research/ProximityGap/SmoothProductionMcaExecutable.lean) · [Second-prime safety proofs](tangent-polar-windows.md) · [Received-line multiplicities](core-multiplicity-mca.md) · [List safety](../../../ArkLib/Research/ProximityGap/Frontier/InterleavedListJohnsonPuncture.lean) · [Second-prime fourth-moment bounds](spectral-deficit-list.md) · [Half-rate lists](oriented-fiber-list-bounds.md) · [Quarter- and eighth-rate lists](rotated-locator-union.md) · [Sixteenth-rate lists](sixteenth-locator-union.md) · [Larger first-prime sixteenth-rate witness](odd-product-sixteenth-locators.md)

All four prize rates have length-independent list bounds at fixed relative errors beyond their asymptotic Johnson radii. The table applies on every injective grid, at every positive interleaving width, in characteristic zero or in the indicated prime characteristic. It implies the sponsor's list inequality whenever the field budget is at least the stated list cap. The quarter-rate proof bounds the heights of solutions on the quotient of a harmonic quartic and compares them with the height of its branch values. The full proofs are written arguments with exact arithmetic verifiers. Lean checks the quartic identities and the Riccati cross-ratio calculation. [Half-rate bound at 181/256](half-list-uniform-length.md) · [Two stronger half-rate agreements](half-list-joint-occupancy.md) · [Quarter-rate four-term proof](quarter-list-four-term-uniform.md) · [Independent quarter-rate Riccati proof](quarter-list-uniform-length.md) · [Eighth- and sixteenth-rate proofs](low-rate-uniform-lists.md) · [Lean algebraic identities](../../../ArkLib/Research/ProximityGap/Frontier/QuarticHarmonicInvariants.lean)

| Rate | Agreement fraction required | Maximum list size | Prime characteristic |
|---:|---:|---:|---:|
| $1/2$ | $181/256$ | 19,999 | $p>425$ |
| $1/2$ | $353/500$ | 1,000,016 | $p>20000$ |
| $1/2$ | $1411/2000$ | 1,200,018 | $p>20000$ |
| $1/2$ | $88/125$ | 1,800,018 | $p>20000$ |
| $1/2$ | $703/1000$ | 1,800,019 | $p>20000$ |
| $1/2$ | $4391/6250$ | 1,800,021 | $p>20000$ |
| $1/4$ | $249/500$ | 510,014 | $p>\max(50000,1000n)$ |
| $1/8$ | $3533/10000$ | 50,000 | $p>425$ |
| $1/16$ | $2499/10000$ | 79,999 | $p>425$ |

At length $2^{30}$, the **first and second designated fields** are respectively safe through **705,448,378 and 708,669,603 errors at eighth rate**, and **818,728,140 and 819,265,011 errors at sixteenth rate**. The bounds cover all centers and positive widths. The first eighth-rate proof combines a bound on words outside the differential equation with logarithmic cofactors. The other three budgets follow from degree bounds on the remaining factors. [Four proofs and exact verifier](low-rate-named-adaptive-cofactors.md)

On the first named eighth-rate code all centers are safe through **707,327,426 errors**. The contact orders of two solution graphs at a singular point control how many independent residue rows that point can contribute. A preceding slope-count argument already gives 706,522,120. [Contact-order proof](eighth-list-resonant-collisions.md) · [Slope-count proof](eighth-list-collision-multiplicities.md)

On the first named eighth-rate code every received word is now safe through **705,985,249 errors**, a gain of 536,871. A quartic discriminant bounds each candidate outside the main differential equation. For candidates on the equation, the same mean agreement controls both terms of the cofactor rank bound. [Proof and exact verifier](eighth-list-coupled-cofactor.md)

At half rate, **4391/6250 agreement** suffices for a list cap of **1,800,021** at every length in characteristic zero or above 20,000. The first named field is safe through **319,373,768 errors**. The proof uses the joint vanishing of two pole factors and the integer orders four and five in the local interpolation bound. [Proof and reproducible comparisons](half-list-cubic-primary.md#a-half-rate-bound-at-43916250-agreement)

At half rate, **703/1000 agreement** gives a uniform list cap of **1,800,019** in characteristic zero or above 20,000. The first designated field is safe through **318,901,321 errors**. On the second field a separate proof gives safety through **321,048,805 errors**. It bounds completely split fibers of a degree-two first integral by comparing square classes at its two branch values. [Uniform proof](half-list-cubic-primary.md#an-additional-resultant-gives-7031000-agreement) · [Second-prime proof](half-list-second-darboux.md)

For the length-32 subgroup of $\mathbb F_{277^{16}}$, the list first failures at the four prize rates are **10, 16, 20 and 23 errors**. This is the only budget-three field of absolute degree at least 13 admitting such a subgroup. [Residue-degree proof and finite-field verification](mu32-residue-degree-list.md)

On the second named field the sixteenth-rate list first failure is at least **820,050,001 errors**. Counting split and irreducible quadratic components separately gains 248,118 errors in the budget-$2n$ bound. [Written proof and exact arithmetic verifier](sixteenth-quadratic-population.md)

At sixteenth rate on **both named fields**, every received word through **819,801,882 errors** has a list of at most $n=2^{30}$ words, at every positive width. The first-failure lower bounds increase by 1,073,742 and 536,871. The proof chooses a separate interpolation multiplicity at each site from the contact order of the primary factor there. [Proof and exact comparisons](sixteenth-list-factor-contact-orders.md)

At the first named half-rate MCA candidate, **268,435,457 errors**, the four required punctured polynomial heads must use **at least 25,707 monomial degrees in their differences** after removing their common polynomial factor. Before division at least 26,550 degrees are necessary. A [written joint support bound with exact arithmetic](joint-matching-support.md) uses rank two on short frequency progressions and three trigonometric moments of the exponent set. A [seven-column refinement](seven-columns.md) handles the six-overlap profile using a difference count and a separate eighth-root coset argument. At least three of the six pair differences have 16,384 terms or more. Each product of two complementary differences is nonzero at at most six sites, forcing at least $n/4$ of its coefficients to be nonzero by dyadic Fourier inversion. [Punctured-head proof and finite controls](half-successor-sparse-heads.md) · [Lean moment-support theorem](../../../ArkLib/Research/ProximityGap/Frontier/DyadicMomentSupport.lean)

At eighth rate on the second named field, **709,206,474 errors** are safe for every center and every positive width. This raises the lower bound on the first failure by 536,871. The proof uses the contact orders of the coefficient of the quadratic derivative term and its ordinate derivatives. [Proof and rational certificate](eighth-list-quadratic-coefficient-contacts.md)

On the 64-site quotient of the first named quarter-rate grid, an improvement over **480,946,859** errors using any number of quotient words exists exactly when three heads already improve that count. This reduces the question on this quotient to a degree-at-most-15 map with score at least 37. On 64 sites, two disjoint equal-degree full fibers and seven sites in a third fiber force both full fibers to be invariant under negation. Six sites can occur without that symmetry. The latter result holds in characteristic zero and on both named fields. [Quotient proof, sharp witness, and checks](quarter-four-heads-64-fibers.md)

At the first named quarter-rate MCA candidate, **447,392,428 errors**, a witnessing pencil must use **at least eleven distinct monomial degrees**. The same minimum applies separately to each of the two triangle pencils required at the first named half-rate candidate, **268,435,457 errors**. A count of constant cosets and a packing bound for simultaneous exponent multiples give the obstruction on the full grid in its actual characteristic. On every normalized quotient of size at least $2^{28}$, arbitrary eight-term joint supports cannot improve the quarter-rate three-head witness. [Full-grid proof and verifier](quarter-pencil-frequency-compression.md) · [Coset interpolation and equality cases](quarter-split-coset-interpolation.md)

Every received word on the first named quarter-rate code is safe through **540,186,851 errors**, for every positive interleaving width. This raises the previous lower bound on the first possible list failure by 41,027. A single quotient cap controls the full degree-five weight interval, and tangency in squared class frequency bounds the four-anchor cofactor rank. [Proof and exact verifier](quarter-four-anchor-dual.md)

On the first named quarter-rate MCA grid, three targets of a cross ratio of four scaled monomials have score at most **$9n/16$** for every choice of exponents, coefficients and targets. Independently, the exact maximum over arbitrary coprime numerator and denominator with at most four monomial degrees in their combined support is **$9n/16$**; a cubic pulled back from 16 sites attains it. At the first undecided error count of 447,392,428, any witnessing reduced pencil must use at least six distinct degrees. The earliest failure within the four-degree family is 480,946,859. [All cross-ratio quotients](quarter-monomial-all-targets.md) · [Four- and five-degree bounds](quarter-sparse-pencil-scores.md) · [Lean projective power-graph bound](../../../ArkLib/Research/ProximityGap/Frontier/PowerProjectivityMatches.lean)

On either designated 512-site subgroup, seven matches between two independently scaled grids force a projectivity to be a scaling or reciprocal scaling. The sharp six-site example and all ordered four-point comparisons were checked over each prime. [Cross-ratio census and involution consequence](named-512-projectivities.md)

For complex dyadic roots of unity, a degree-$d$ rational function has three disjoint fibers of $d$ grid sites on the order-$N$ subgroup for some choice of that function exactly when **$3d\le N$ and the odd part of $d$ is 1 or 3**. The quintic elimination checks 70,216 exponent charts across all conductors, and the degree-ten obstruction follows from a divided difference. The classification holds on either named 128-site subgroup; at 256 sites the exclusion applies to the same labeled configuration tested at both primes. The full finite-field grid remains outside that transfer. [Degree spectrum and construction](dyadic-full-fiber-degree-spectrum.md)

For the single 130-bit field $\mathbb F_{5700000067^4}$ on sixteen sites, both challenges now have exact numerical answers at **all four rates**. In rate order $1/2,1/4,1/8,1/16$, MCA first fails at **3, 3, 3, 3** errors and list decoding first fails at **6, 8, 11, 12**. Four explicit cubics realize the quarter-rate boundary over every field with a sixteenth root of unity. The same thresholds hold for every budget-three field of degree at most three over its subfield generated by a primitive sixteenth root. [All four proofs, characteristic range and field verification](sixteen-all-rate-thresholds.md) · [Pair-minor norm certificate](mu16-pair-rank-transfer.md)

For the first named quarter-rate MCA problem, the optimum among attacks whose scalar differences come from the 32-site power quotient after removal of a common locator is **480,946,859 errors**, even allowing arbitrarily many collinear scalar multipliers. An earlier unrestricted witness would require a different family. [Exact quotient-family result](quarter-four-heads-32-fibers.md) A separate proof covers the three collision fibers of the cross ratio of four scaled monomials with arbitrary exponents on the full subgroup. Their three-head score is at most $9n/16$. [Monomial cross-ratio bound](quarter-monomial-cross-ratio.md)

For the first-prime quarter-rate MCA problem, three arbitrary targets of a cross ratio of four scaled monomials cannot improve the known three-head witness on normalized quotients of **64 sites or at least 512 sites**. The subsequent [128- and 256-site census](quarter-monomial-all-targets.md) covers the two intermediate sizes. On 128 sites, independently, a projectivity agreeing with a power at five sites must be a scaling or reciprocal scaling. [64-site census](quarter-monomial-mu64.md) · [512 through the full grid](quarter-monomial-moderate-quotients.md)

For the first named field, a cross ratio of four scaled monomials of reduced degree below $N/4$ sends fewer than $9N/16$ sites into any three target values on every normalized dyadic quotient of size $262144\le N\le2^{30}$. This excludes arbitrary choices of the three target values at those sizes. [Proof and computational controls](quarter-monomial-target-compression.md)

An earlier step in the complex classification restricted the possible odd parts to **1, 3 or 5**. A reflection identity excludes degree nine; the two remaining minority-pair patterns exclude degree seven. The individual named 128-site and common labeled 256-site transfers also apply to these exclusions. [Degree-nine proof](dyadic-nine-fiber-descent.md) · [Degree-seven proof](dyadic-seven-fiber-descent.md)

On a complex grid of power-of-two roots of unity, a rational function with three disjoint fibers of $d$ distinct grid sites must have **odd part of $d$ at most nine**. This rules out all three production successor degrees in characteristic zero. It also applies on each named 128-site subgroup and to common labeled configurations on the two 256-site subgroups. Whether such fibers exist on the full named $2^{30}$-site grids remains open. [Dyadic descent and limits of finite-field transfer](dyadic-three-fiber-descent.md)

On the 16-site half-rate subgroup in characteristic zero or above $2^{109}$, the exact worst list at five errors is **three**. On eligible fields of budget three in this characteristic range, MCA first fails at **three** errors and list decoding at **six**. The proof transfers the complete five-site support census using determinant norms. [Proof, census and witnesses](mu16-septic-list-large-characteristic.md)

At half rate, agreement on $88n/125$ sites leaves at most **1,800,018** words for every length and every injective grid in characteristic zero or above 20,000. Both designated half-rate codes are safe through **317,827,579 errors**. At quarter rate the second designated code is safe through **549,755,813 errors**. A quartic primary and a pole count prove the second bound. [Half-rate proof](half-list-cubic-primary.md) · [Quarter-rate proof](quarter-list-second-quartic-darboux.md)

On both designated domains at rate $1/16$, the exact worst-case list size is three for every closed error count from **654,311,425 through 704,643,073**. A scaled cubic witness attains three and pair counting excludes four. At the second prime's MCA first failure of 715,827,882 errors, the same list count is either three or four. At length 64 on a 130-bit field with budget three, the first failures are **3 errors for MCA and 44 for list decoding**. [Constructions, upper bounds and finite checks](cubic-list-padding.md)

On the 64-site subgroups of both designated primes, the maximum number of useful pair coincidences among four cubic words is exactly **16**. On 128 sites, three disjoint six-site fibers of a sextic pencil force all three supports to be antipodal. The resulting four-word bounds are 34 useful coincidences in degree six and 38 in degree seven. [Proof and independent prime-field evaluations](mu128-split-sextics.md)

At the second named sixteenth-rate MCA boundary, a four-word list built from a common multiplier and a power quotient would require a quotient of at least 256 sites. The 128-site exclusion enumerates 48,446 test orbits and verifies the surviving locator ratios at both primes. At 86 errors on those 128 sites the worst list is exactly three. [Septic pencil proof and verifier](mu128-septic-six-site-fibers.md)

On the 8,192-site subgroup of $\mathbb F_{8191^{10}}$ at rate $1/16$ and 128-bit tolerance, the first failures are **3 errors for MCA and 5,378 for list decoding**. Four explicit degree-at-most-511 words attain 2,815, 2,815, 2,814 and 2,814 agreements with one center. The pair-root bound excludes four words at 5,377 errors. On the 16,384-site subgroup in the same field, the sixteenth-rate first failures are **3 and 10,754**, respectively. A second quartet has six disjoint 1,023-site sets of pairwise agreements. All four cutoffs hold at every positive width. [Length 8,192 proof and all-site verifier](norm-one-elliptic-list.md) · [Length 16,384 proof and all-site verifier](two-norm-cosets-list.md)

At **536,870,914 errors** on the second prime at quarter rate, an oversized list would force more than a billion polynomial parameters of degree at most 1,538. Interpolating their values and derivatives forces a differential equation on a double cover. Its branch points exclude that many parameters. Thus every center is safe at this count. This deduction uses written algebraic geometry, Lean determinant and factorization identities, and exact integer checks. [Pair extraction](complementary-list-pencil.md) · [Moving-section argument](quarter-list-moving-jets.md) · [Differential contradiction](quarter-list-jet-derivation.md)

At the same length and rate, counting the contacts in both directions extends safety to **536,870,919 errors**. In a separate length-uniform result, if $n\ge 2^{46}(j+1)^4$ and the characteristic exceeds $2n$, agreement on $\lfloor\sqrt{n(k-1)}\rfloor-j$ sites guarantees a list of at most $2n$ on any injective grid at all four integral prize rates. [Two-way contact proof](quarter-list-reverse-contacts.md) · [Uniform bound](quarter-list-moving-jets.md#a-length-uniform-window-beyond-the-quarter-rate-johnson-radius)

The quarter-rate list is safe through **536,870,933 errors** on the second prime. At the intermediate count of 536,870,931 errors the following stronger count of sections suffices. If a list exceeded the budget, exceptional sites would supply at least 496,524,830 sets of agreement marks. At a shared double agreement the parameter difference has a double root. This bounds pairwise weighted intersections, and the spherical Gram bound or the moving-section argument excludes the family over the full range of exceptional-set sizes. Lean checks the local double-root and global weighted intersection bounds. The weighted cubic trace then supplies enough pairs for two further errors. The reduction and the production implication use the written proofs. [Hermite agreement proof](quarter-list-residual-jets.md) · [Final bound and verifier](quarter-list-weighted-deficit.md)

The finite Johnson radius is $1-\sqrt{(k-1)/n}$. At 128-bit tolerance, a field below $2^{256}$ and a smooth domain can realize it as the actual list cutoff, simultaneously at every positive width, exactly at dimension one or at dimension two with length four or sixteen. On the 16-point subgroup of $\mathrm{GF}(17^{32})$, the budget is six. At 11 errors every list has at most six words. At twelve errors a single list contains at least eight. The list cutoff is thus $3/4$, whereas the MCA cutoff on this same code is $3/8$. These are first failures of the closed tests. [Classification](../../../ArkLib/Research/ProximityGap/JohnsonEqualityClassification.lean) · [Exact list boundary](../../../ArkLib/Research/ProximityGap/JohnsonPrimePowerList.lean) · [Exact MCA boundary](../../../ArkLib/Research/ProximityGap/JohnsonPrimePowerDomain.lean)

All four rates are now determined on that same 16-point subgroup of $\mathrm{GF}(17^{32})$. In descending rate order, the MCA first failures are **4, 6, 6, 6** errors and the list first failures are **6, 9, 12, 14**. At half rate no closed ball at five errors contains more than six words, even over an extension, and one ball at six errors contains ten. [All eight bounds and verification scope](sixteen-prime-subfield-thresholds.md)

At the same tolerance, **MCA equality with Johnson** is possible precisely in dimension one or at length sixteen and dimension two. At the latter parameters the prime $111\cdot2^{128}+1$ allows 111 bad fold scalars. Five agreements allow at most 93. At four agreements one pair of received words gives 112 distinct bad scalars. Thus MCA first fails at twelve errors. A **single code** can realize both list and MCA equality only in dimension one, where the BLS field provides examples at all four rates. At length sixteen the list can contain at most twenty words at Johnson. A budget below twenty already fails the MCA test one grid step earlier. [MCA realization and classification](../../../ArkLib/Research/ProximityGap/JohnsonMcaRealization.lean) · [Simultaneous classification](../../../ArkLib/Research/ProximityGap/JointJohnsonEquality.lean)

At quarter rate the two named primes lead to the same polynomial existence question **in two different fields**. On the first prime the split pencil is necessary and sufficient for MCA failure at 447,392,428 errors. On the second prime it is sufficient for 2,147,483,650 distinct bad scalars on one received pair at 536,870,913 errors, which puts MCA strictly below Johnson. Its absence in the second field would leave other attack constructions possible. [First-prime equivalence](../../../ArkLib/Research/ProximityGap/FirstPrimeQuarterPencilReview.lean) · [Second-prime implication](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeTransversePencil.lean)

At the first named quarter rate, the [fourth-word reduction](quarter-fourth-word.md) gives an exact decision by three or four collinear heads through **474,924,268 errors**. If the unrestricted first failure precedes the [four-head first failure](quarter-mca-four-collinear.md), it does so by one error, requires a three-head score of **4 modulo 6** and has only one additional scalar. The proof gives a rank test for that scalar. Lean verifies the cancellation, overlap and numerical implications. The classification and reconstruction are written arguments, and the production rank search remains open.

At half rate on the first prime, an over-budget pair at the first unresolved count, **268,435,457 errors**, would yield a punctured list of four polynomials. Every triangle of heads with distinct pair overlaps gives a degree-268,435,455 pencil. A [logarithmic tangent argument](half-successor-log-tangent.md) rules out every proper decomposition for each of these pencils. By the [group classification](half-successor-pencil-monodromy.md) each has the full alternating or symmetric group acting on its sheets. Whether the required punctured list exists remains open. [Punctured-list equivalence](first-prime-punctured-four-list.md) · [Earlier joint height bound](half-successor-joint-pencil-height.md)

The [combined critical-point count](half-successor-critical-points.md)
requires at least **268,435,441** distinct geometric critical points
off zero and infinity for each such pencil, including grid points.
The [ramification test](half-branch-escape.md) forces at least
**134,217,723** units outside any three geometric values and
[simultaneous interpolation](half-slope-quotient.md) forces at least
**29,826,145** outside any four. This rules out covers with at most
four branch values and leaves the dispersed case open.
At both half and quarter rate the [Fourier determinant bound](split-pencil-gram.md)
requires the two boundary indices to sum to at most **93,359,999**.
The quarter-rate pencil also requires **89,478,478** distinct critical
points off the grid and boundary. These restrictions are written, with
Lean checks of individual algebraic and numerical steps.

For the first named prime at quarter rate, the first unresolved list test is at **536,870,914 errors**. Lean constructs a family one larger than the budget whose support sizes and pairwise overlaps satisfy the Reed–Solomon constraints. This rules out deciding safety from those two conditions alone. For the natural exponent indexing of the subgroup, five masks in that family force all five agreeing polynomial words to coincide, at every positive width. A seven-mask argument now excludes the whole family on every reindexing of any injective grid in odd characteristic, allowing as many as 2,130,440 deletions from each mask. Other support families remain possible. [Arbitrary-indexing proof](fano-mask-list-rigidity.md) [Polynomial compatibility proof](../../../ArkLib/Research/ProximityGap/Frontier/FiveHeadFiberRigidity.lean) [Formal construction](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSupportPackingBarrier.lean) · [Proof on the named number of sites](oriented-fiber-list-bounds.md#pairwise-support-packing-at-the-first-open-quarter-rate-step)

At **694,116,763 errors** on the first prime at eighth rate, a failing list would give two fixed anchor words and **112,491,470 rational maps** inequivalent under fractional linear changes of target. Each map splits three full fibers into three prescribed site sets of the anchors. Their degrees lie from 86,664,595 to 86,864,594. [Neighbor count, field descent and degree interval](first-eighth-split-neighbors.md)

At half rate on the first prime, for every error count from **268,435,457 to 286,331,153** inclusive, MCA failure is equivalent to finding four scalar polynomials of degree at most 536,870,910 whose 15 equality-pattern counts admit an explicit integer allocation. The construction recovers the bad scalars on a single received pair. The required polynomials at the first unresolved count are still unknown. [Allocation test and reconstruction](four-head-partition-allocation.md)

At the same length on four further smooth prime-field inputs, all-center list safety holds at **318,504,960, 547,618,816, 706,478,080 and 816,840,704** errors in descending rate order. Their literal 128-bit budgets are $89n,59n,35n,22n$. The proof bounds an entire family of solutions by the degree of its evaluation map and counts isolated solutions by plane-curve intersection. [Finite bounds, field generators and exact verifier](first-order-integral-families.md)

Normalizing the differential curve lowers the sufficient budgets to $81n,53n,32n,20n$ while increasing the four safe error counts to **318,582,739, 547,807,172, 706,542,381 and 816,890,638**. Each budget occurs on an explicit smooth prime field. [Normalized-curve proof and the eight finite checks](first-order-normalized-curve.md)

Across all eight first unresolved production list tests, the exact maxima for centers whose interpolation degree is at most the required number of agreements are **3, 3, 3, 1** in descending rate order. Hence a center exceeding either budget at one of these counts must have higher interpolation degree. [Degree-restricted classification and witnesses](low-degree-center-list-rigidity.md)

At arbitrary tolerance, the exact thresholds for **one code to have both cutoffs at Johnson** under $q<2^{256}$ are given in the table. Dimension one is necessary. At each allowed length the displayed prime attains the minimum tolerance, and the same code works for all larger tolerances and positive widths. Without the field ceiling, arbitrarily large prime fields allow this outcome at every strictly positive tolerance. [Numerical equivalence](../../../ArkLib/Research/ProximityGap/JointJohnsonFieldCeiling.lean) · [Unbounded fields](../../../ArkLib/Research/ProximityGap/JointJohnsonTolerance.lean)

| Rate | Constant-code length | Largest admissible field order $p$ | Minimum tolerance |
|---|---:|---:|---:|
| $1/2$ | 2 | $2^{256}-189$ | $2/p$ |
| $1/4$ | 4 | $2^{256}-435$ | $6/p$ |
| $1/8$ | 8 | $2^{256}-2063$ | $28/p$ |
| $1/16$ | 16 | $2^{256}-2063$ | $120/p$ |

For dimension-one lists alone, distinct constant symbols use disjoint agreements. At $t>0$ required agreements the largest list has $\min(q^m,\lfloor n/t\rfloor)$ words. At zero required agreements every constant is present. Disjoint blocks of $t$ sites attain the bound. The executable returns the first failure $n-\lfloor n/(B+1)\rfloor$ for $B<q^m$ and an all-safe answer for $B\ge q^m$. It also uses numerical incidence and interpolation checks at individual search counts for higher dimensions before invoking Gaussian elimination. [Exact list function](../../../ArkLib/Research/ProximityGap/DimensionOneList.lean) · [Per-count tests](../../../ArkLib/Research/ProximityGap/ListCountCertificates.lean)

At quarter rate, the [four-anchor selections](quarter-locator-reweighting.md) give **1,074,017,513** and **2,147,714,487** codewords at **771,728,657** and **771,741,384** errors respectively. The second prime also admits [2,147,487,650 words at 771,741,023 errors](quarter-six-anchors.md). On a separate, explicit prime field, second-order interpolation gives simultaneous four-rate safety bounds at the literal 128-bit budget. [Quarter-rate witnesses](quarter-locator-reweighting.md) · [Four-rate common-field theorem](second-order-linear-jet-board.md#literal-128-bit-budgets-on-smooth-prime-fields)

The cubic primary interpolation gives all-center list safety through **816,806,371** and **697,616,763** errors at rates $1/16$ and $1/8$ on the first prime. On the second prime it gives **705,616,763** and **543,870,914** at rates $1/8$ and $1/4$. [Four proofs and exact comparisons](joint-list-contact-boards.md)

At the second-prime half-rate MCA pivot of **314,491,699 errors**, an overrun would place at least **466,186,464 bad fold scalars** on the fixed surfaces of derivative degree at most two or on regular nonintegrable projected equations of ordinate degree at least three. The scalar count for every irreducible quadratic projected equation is independent of its degree in the evaluation variable. [MCA reduction](folded-radial-mca.md) · [Quadratic section bound](quadratic-projected-sections.md)

On the second prime, the all-center first-failure floors at rates $1/4$ and $1/16$ are now **537,870,915** and **818,306,369**. At eighth rate explicit centers exceed the first and second prime budgets at **920,811,049** and **921,826,181 errors** (since lowered to the kernel-checked 920,649,729 and 921,814,814; [note](list-congruence-upper-bounds.md)). Their certified list sizes are 1,078,794,742 and 2,158,985,328 respectively. [Quarter-rate exterior-word proof](quarter-list-exterior-contact.md) · [Sixteenth-rate joint proof](sixteenth-list-joint-quotient.md) · [Eighth-rate construction](staggered-locator-anchors.md)

Plane intersection multiplicities now give all-center safety through **806,056,371 errors** at rate $1/16$ on the first prime and **695,116,763 errors** at rate $1/8$ on both primes. The eighth-rate proof bounds the entire list by fewer than $n$ words on either field. [Proof and exact certificate](linear-contact-quotient.md)

At rate $1/16$ on the second named prime, every center has at most $2n$ words through **810,406,368 errors**. A second interpolation on each candidate differential equation first gives 805,531,368. Assigning multiplicities from agreement counts at each site gives the stronger bound. On the first named prime at rate $1/8$, an explicit center exceeds its budget at **921,069,147 errors**. [Uniform proof](sixteenth-list-quotient-jets.md) · [Adaptive proof and certificate](sixteenth-list-adaptive-quotient.md) · [Explicit eighth-rate witness](antipodal-locator-backup.md)

## Statement and endpoints

`ProximityPrize.RankReview.correctForEveryDomain` proves `FullPrizeReview.correctForDomain` for any finite field of size $q$, any supplied smooth domain of length $n>0$, any nonnegative tolerance $ε$, every dimension $k$ realizing rate $1/2$, $1/4$, $1/8$ or $1/16$, and every positive list width $m$. For every real radius in $[0,1]$, it classifies affine-line MCA security and the worst interleaved closed-ball list size. The sponsor uses $2^{-128}$ as an example tolerance. The companion paper highlights $k\le 2^{40}$ and $q<2^{256}$. Its list challenge asks for the radius and explicitly permits inefficient decoding. [Lean specification](../../../ArkLib/Research/ProximityGap/FullPrizeContract.lean) · [Sponsor statement](https://proximityprize.org/) · [Arnon, Boneh and Fenzi, §1](https://eprint.iacr.org/2026/680)

The sponsor asks for a **largest safe real radius**, assuming the field is large enough for that maximum to exist. With closed Hamming balls, this existence assumption holds exactly when radius one is safe. The paper's Definition 4.3 writes the MCA support inequality for interior radii. Lean uses that same inequality at zero and one, as required by the challenge's closed interval. Closed Hamming balls are constant between grid points. If the first failing error count is $e>0$, the safe radii are exactly $[0,e/n)$, with supremum $e/n$ and last safe grid count $e-1$. Failure at zero gives an empty safe set. If every count passes, radius one is the attained maximum. At positive dimension and width the radius-one list contains all $q^{km}$ words, so at $ε<1$ the literal list maximum never exists. The operational formula identifies the boundary in each case. [Discrete boundary and endpoint lemmas](../../../ArkLib/Research/ProximityGap/RankBoundary.lean) · [MCA maximum criterion](../../../ArkLib/Research/ProximityGap/Frontier/_MCAGoodRadiusMaximum.lean) · [List maximum criterion](../../../ArkLib/Research/ProximityGap/ListClosedForm.lean)

The sponsor calls the relative minimum distance the **capacity radius**. Its error count is $n-k+1$. MCA is constant from $n-k-1$ errors through radius one, so every finite first failure lies at least two errors below capacity. At every positive width and tolerance $ε<1$, the list first failure equals capacity exactly when $\binom nk\le\lfloor εq\rfloor$. Otherwise it falls at least one error short. Determining how much farther below capacity an individual code lies can still require the rank test. [Companion paper, p. 5](https://eprint.iacr.org/2026/680) · [Capacity comparison theorems](../../../ArkLib/Research/ProximityGap/CapacityBoundaryReview.lean)

At 128-bit tolerance with $q<2^{256}$, Lean also settles the literal MCA maximum separately at each dimension $0<k<n$. A greatest safe real radius exists exactly when $\binom{n}{k+1}\le\lfloor q/2^{128}\rfloor$, and its value is one. Below that budget the support-rank test gives the operational first failure. [Single-rate field criterion and attained maximum](../../../ArkLib/Research/ProximityGap/JointAdjacentFieldReview.lean)

Under the same field-size and tolerance assumptions, the largest possible smooth length for simultaneous radius-one MCA safety and first list failure at minimum distance is **128** at rates $1/2,1/4,1/8$ and **256** at rate $1/16$. The BLS12-381 scalar field realizes every eligible dyadic length up to each ceiling, at every positive interleaving width. Above each ceiling, every such field and smooth domain already fails MCA at $n-k-1$ errors and exceeds the list budget at $n-k$ errors. Earlier failure is possible. [Sharp length ceilings and field realization](../../../ArkLib/Research/ProximityGap/JointDyadicCeilings.lean)

For an arbitrary supplied tolerance $ε$, write $B=\lfloor εq\rfloor$ and $N=\binom{n}{k+1}$. When $\binom{B+1}{2}\le q$ (in particular, when $B^2<q$), MCA is safe at the sponsor's capacity radius exactly when $N\le B$. In that case every radius through one is safe. Otherwise a first failure occurs at or before $n-k-1$ errors and there is no largest safe real radius. Without any restriction on the field or tolerance, radius-one safety still requires $Nq\le B(q+N-1)$. [Arbitrary-tolerance circuit criterion](../../../ArkLib/Research/ProximityGap/ToleranceCircuitCriterion.lean)

## How the formulas determine the answer

At $e$ errors put $t=n-e$, $B=\lfloor εq\rfloor$ and $L=B+1$. Either challenge fails as soon as one of the following tests succeeds. The tests examine supports and finite-field linear equations. Their inputs contain the actual evaluation points. [Answer definitions and correctness](../../../ArkLib/Research/ProximityGap/RankReview.lean)

| Test | What certifies failure | Work for one error count |
|---|---|---|
| MCA | For each scalar, select exactly $s=\max(t,k+1)$ positions. Solve the folded-agreement equations together. Each scalar's joint-agreement equations must strictly reduce the dimension of that common solution space. | For $1\le B<q$, fix two scalar labels at zero and one. There are $\binom{q-2}{B-1}$ scalar sets and $\binom{n}{s}^L$ support assignments per set. For $B=0$ the sole scalar may be fixed at zero. For $B\ge q$ failure is impossible. |
| List | Choose one support of exactly $t$ sites for each of $L$ list members. Overlap equations force consistency with one center. An inclusion–exclusion sum of powers of $q$, using Vandermonde kernel dimensions and width $m$, is positive exactly when distinct compatible words exist. | $\binom{n}{t}^{L}$ ordered support choices. The general sum has $2^{\binom{L}{2}}$ terms per choice. |

The fixed-size MCA test preserves the original event for each received pair. A folded support on which the rows have no joint explanation contains a size-$(k+1)$ subset on which the second row already fails interpolation. Keeping that subset and padding inside the original support to $s$ preserves failure. An affine change of the scalar parameter preserves the folded-agreement and joint-agreement conditions and places two selected scalars at zero and one. Hence the MCA error at radius one already occurs at $\max(0,n-k-1)$ errors. [Fixed-size and normalized rank theorem](../../../ArkLib/Research/ProximityGap/Frontier/ExactSizeMcaSupport.lean)

Lagrange interpolation supplies explicit parity equations on each MCA support. For lists, whenever $\binom{L}{2}\le q$, only the base kernel and one comparison per pair are needed. This condition holds at $ε=2^{-128}$ throughout $q<2^{256}$, at every positive width. The number of support choices can still be enormous. The Lean functions `mcaBoundaryWith` and `smoothListBoundary` compute the first failure from explicit coordinates, field operations and an integer budget. MCA also takes an enumeration of the field. The theorem `smoothCorrectAtPrizeTolerance` proves that passing the integer quotient of the field order by $2^{128}$ yields the stated canonical security conditions. A separate prime-field program implements the tests and compares them with direct exhaustive decoding on three length-three fixtures over $\mathbb F_3$ and $\mathbb F_5$, including width two, across all four error counts. [MCA rank theorem](../../../ArkLib/Research/ProximityGap/Frontier/SimultaneousSupportRank.lean) · [Explicit parity equations](../../../ArkLib/Research/ProximityGap/Frontier/SimultaneousSupportParity.lean) · [List Vandermonde theorem](../../../ArkLib/Research/ProximityGap/Frontier/ListSupportRank.lean) · [One comparison per pair](../../../ArkLib/Research/ProximityGap/Frontier/ListSupportForcedPair.lean) · [Small-field probe](../../../scripts/probes/probe_supplied_domain_rank_thresholds.py)

The executable tests zero first and then bisects the remaining grid. In the fallback it needs at most $\lfloor\log_2 n\rfloor+2$ radius tests, at most 32 for $n=2^{30}$. Each radius test can still require an impractical number of support patterns. [Correctness and probe count](../../../ArkLib/Research/ProximityGap/RankBinarySearch.lean)

For positive widths it switches to the single-pair list test whenever the field order covers the number of pairs. The Lean MCA evaluator generates the free scalar labels from the set with zero and one removed and produces supports directly at their required size. On the order-four subgroup of the field with five elements, a direct enumeration of all 390625 received pairs gives worst bad counts 1, 4, 4, 4 and 4 in order of increasing errors. The independent finite-field rank probe gives first failure at one error for budget three and at zero errors for budget zero. Every Gaussian block omits the interpolation anchors, whose residuals vanish. For each selected label, adding just the second ordinary row block detects joint agreement because its folded row is already present. [Finite-field probe](../../../scripts/probes/probe_supplied_domain_rank_thresholds.py) [Gaussian evaluator](../../../ArkLib/Research/ProximityGap/Frontier/SimultaneousSupportGaussian.lean) · [Executable checks](../../../ArkLib/Tests/ProximityPrize/GrandChallengeReview.lean)

At length $n=2^{30}$ the production evaluator computes all three established named-field MCA integers directly. On the first prime it returns 536,870,912 at rates $1/8$ and $1/16$. On the second it returns 715,827,882 at rate $1/16$. The two-head formula $\min(B,\max((n-k)/2,\lfloor B/2\rfloor))$ is valid on every smooth field from budget zero through 894,784,857, 1,163,220,311 and 1,297,438,039 in decreasing order of these three low rates ($1/4$, $1/8$, $1/16$). The first-prime answers are evaluations of this formula. The second-prime answer uses the higher three-head interval. For budgets outside the proved windows the function calls the general evaluator. [Finite-field theorem](../../../ArkLib/Research/ProximityGap/Frontier/SmoothTwoHeadProduction.lean) · [Production evaluator](../../../ArkLib/Research/ProximityGap/SmoothProductionMcaExecutable.lean) · [Named execution tests](../../../ArkLib/Tests/ProximityPrize/GrandChallengeReview.lean)

The executable also returns the integer budget $B$ as the first failing MCA count whenever $k+B+1\le n$ and $k+3\max(B-1,0)\le n$. This includes budget zero on every proper Reed–Solomon code. Below $B$ errors the staircase inequality bounds all received pairs by $B$ bad scalars. At $B$ errors one pair on $B+1$ positions supplies $B+1$ distinct bad scalars. The entry point `mcaBoundaryWith` requests its field enumeration only on fallback. At length $2^{30}$ this computes every budget from zero through 178,956,971, 268,435,457, 313,174,699 and 335,544,321, respectively, in decreasing rate order. [Executable and proof](../../../ArkLib/Research/ProximityGap/RankExecutable.lean) · [Production-scale executions](../../../ArkLib/Tests/ProximityPrize/GrandChallengeReview.lean)

The evaluator can certify both bounds from integer inputs alone in the large-field range. `RankExecutable.circuitsCovered n k B` certifies MCA safety through radius one if $\binom n{k+1}\le B$. With positive dimension and width and $B<q$, `RankExecutable.packingBoundary n k q m B` returns the first failing list count whenever $\lfloor\binom nk/(k+1)\rfloor\le B$. It returns $n-k+1$ if the full binomial fits the budget and $n-k$ otherwise. Both checks stop multiplying as soon as the relevant cap is reached. On the length-128, 246-bit example these checks compute both answers at rates $1/4$, $1/8$ and $1/16$ without enumerating any field elements. [Executable and correctness proofs](../../../ArkLib/Research/ProximityGap/RankExecutable.lean)

When a full list cutoff is unavailable, the binary search first tests each agreement count $t$ arithmetically. Put $L=B+1$ and $x=\lfloor Lt/n\rfloor$. The closed ball is safe if $nx(x+1)+(k-1)L(L-1)<2xLt$. At positive dimension and width the worst list has exactly $\binom nk$ words at $t=k$, and it has at least $q$ words at $t<k$. The binomial computation stops at $B+1$. For the full five-point domain over $\mathbb F_5$, dimension two and budget two, these tests give the first failure at three errors. Both `listBoundaryWith` and `smoothListBoundary` accept a coordinate supplier that runs at the first inconclusive count and is reused for subsequent rank tests. [Per-count certificates](../../../ArkLib/Research/ProximityGap/ListCountCertificates.lean) · [Executable fixtures](../../../ArkLib/Tests/ProximityPrize/GrandChallengeReview.lean)

At budget one the first failure is $\lceil(n-k+1)/2\rceil$ at every positive width and dimension $1\le k\le n$. For $k+1\le n$ it also returns $n-k-1$ whenever

$$
\left\lfloor\frac{\binom nk}{\binom{k+2}k}\right\rfloor\le B,\qquad nB<\binom n{k+1}.
$$

At $k+2$ agreements, distinct list words use disjoint $k$-coordinate interpolation samples. At $k+1$ agreements, fixing the product of the roots gives an over-budget list. Capping the two binomial recurrences at the comparison thresholds avoids constructing the subsets. More generally, prescribing $a$ additional coefficients gives an exact cutoff at $n-(k+1+a)$ whenever the corresponding adjacent inequalities meet. If $q\ge4n^2$ and $B\ge1$, Lean proves that they cannot meet for $a\ge1$. At $n=2^{30}$, $4\le k\le 2^{29}$ and $1\le B\le2^{31}$, the same proof rules out the $a=0$ test as well: $\binom n4$ already exceeds $(B+1)\binom{k+2}k$. This excludes every such certificate for the eight designated large-budget cutoffs. [Exact interval and limitation](../../../ArkLib/Research/ProximityGap/Frontier/SmoothListPackingRadius.lean) · [Integer certificate](../../../ArkLib/Research/ProximityGap/SmoothListExecutable.lean)

For every code with two parity checks, the complete MCA curve has two values. If the length is $n=k+2$ and the field order is $q$, the worst probability equals $1/q$ below radius $1/n$ and $n/q$ from radius $1/n$ onward, at every positive interleaving width. Each circuit omits one site. The $n$ sums of those circuits differ by the omitted evaluation value, so the subset-sum witness attains the circuit count. This includes every length-four half-rate prize code. The certified evaluator returns the boundary immediately for these dimensions. It returns zero errors for budget zero, one error for budgets from one through $n-1$, and all-safe for budgets of at least $n$. [Two-parity-check theorem](../../../ArkLib/Research/ProximityGap/Frontier/TwoParityMca.lean)

**A closed answer in sufficiently large fields.** Write $B=\lfloor εq\rfloor$ with $ε<1$. If $B\ge\max\{\binom{n}{k+1},\binom nk\}$, every MCA radius through one is safe and the first failing list count is $n-k+1$ for every positive width. This gives the value on the supplied code from $n,k,B$ alone. At 128-bit tolerance the single condition $q\ge2^{128}\binom{n}{\lfloor n/2\rfloor}$ is necessary and sufficient for this combination of answers at all eligible rates on a positive even length. At half rate, the worst list at $n-k$ errors has exactly the central binomial number of words, which gives necessity. For longer domains this condition can exceed the field-size range of the companion paper. [Joint theorem and adjacent list case](../../../ArkLib/Research/ProximityGap/JointLargeFieldReview.lean) · [Exact field-size criterion](../../../ArkLib/Research/ProximityGap/JointLargeFieldCriterion.lean)

For codes with two parity checks ($n=k+2$), positive dimension and $0<B<q$, the first failing list count is **2** when $B<\binom n2$ and **3** otherwise. Before two errors the list has at most one word. At two errors its exact maximum is $\binom n2$, for every positive interleaving width. At budget zero both challenges already fail at zero errors. [Joint proof at 128-bit tolerance](../../../ArkLib/Research/ProximityGap/Frontier/TwoParityPrize.lean)

## Numerical results at 128-bit security

Over the prime field of order $65\cdot2^{239}+1$, `RankKnownDomain.numericalBoundaries` proves that the universal formulas give the table's length-128 values at every positive width. The proof uses the independently established numerical thresholds and uniqueness of the operational boundary. For length $2^{30}$ over the **same field**, Lean certifies the safe and failing MCA radii shown. The first failure lies strictly above the safe radius and at or below the failing radius. [Literal equality with the rank formulas](../../../ArkLib/Research/ProximityGap/RankKnownDomain.lean) · [Independent length-128 theorem](../../../ArkLib/Research/ProximityGap/KnownDomainReview.lean) · [Length-$2^{30}$ bounds](../../../ArkLib/Research/ProximityGap/Frontier/FineGridProductionMcaIntervals.lean)

| Rate | MCA at length 128 | First failing list count at length 128 | Safe MCA radius at length $2^{30}$ | Failing MCA radius at length $2^{30}$ |
|---|---|---:|---:|---:|
| 1/2 | First failure at 62 errors | 63 | 1269/4096 | 31/64 |
| 1/4 | Safe through radius one | 97 | 2174/4096 | 95/128 |
| 1/8 | Safe through radius one | 113 | 2788/4096 | 111/128 |
| 1/16 | Safe through radius one | 121 | 3201/4096 | 239/256 |

**Complete length-32 family.** Let $B=\lfloor q/2^{128}\rfloor$. On every smooth length-32 domain with $3928630\le B\le10518299$, MCA first fails at 14 and 23 errors at rates $1/2$ and $1/4$. At rates $1/8$ and $1/16$ every radius through one is safe. Lists first fail at 15, 24, 29 and 31 errors in decreasing rate order. These statements hold at every positive width. Lean certifies a concrete realization over the prime $17·2^{147}+1$, including the order of a generator. [Uniform four-rate classification](../../../ArkLib/Research/ProximityGap/Frontier/FourRateBudget32.lean) · [Concrete field and domain](../../../ArkLib/Research/ProximityGap/Frontier/FourRatePrime152.lean)

**Complete length-$2^{30}$ example.** On the order-$2^{30}$ subgroup of the prime field $q=11·2^{125}+1$, the 128-bit integer budget is one. The first MCA failure is **one error at every rate**. In decreasing rate order the first list failures are **268435457, 402653185, 469762049 and 503316481**, for every positive interleaving width. Lean checks the field certificate, generator order, both answer functions and the literal table. [Production benchmark](../../../ArkLib/Research/ProximityGap/Frontier/BudgetOneProduction.lean) · [Rank answers on this domain](../../../ArkLib/Research/ProximityGap/RankProductionDomain.lean)

These two examples exhibit different security behavior. Both 128-point cutoffs exceed the finite-length Johnson radius at every rate. With integer list budget one, the first list failure is the two-codeword midpoint. At every length of at least 16 and rate at most one half this cutoff is strictly below Johnson, including on the length-$2^{30}$ field just listed. The integer comparison uses $(n-e)^2$ and $n(k-1)$ for first failure $e$, taking $e=n$ for an all-safe answer. [Checked Johnson comparisons](../../../ArkLib/Research/ProximityGap/RankJohnsonComparison.lean) · [Exact midpoint bound](../../../ArkLib/Research/ProximityGap/Frontier/ListBudgetOne.lean)

For smooth domains over fields of order $q<2^{256}$, the following capacity bounds apply once the length reaches the denominator of the stated radius. In decreasing rate order, both 128-bit budgets fail by **127/256, 191/256, 223/256, 479/512**. At **511/1024, 767/1024, 895/1024, 1919/2048**, MCA error is exactly one and some list has more than $q^2$ members. Each conclusion holds at every positive width. The stated radius lies $1/h+1/n$ below the sponsor's capacity, where $h$ is its denominator. [Uniform gap theorems](../../../ArkLib/Research/ProximityGap/SmoothPrizeCapacityTable.lean)

At rate $1/8$ the uniform list bound is sharp. Among all eligible fields with $q<2^{256}$ and smooth domains of length at least 256, every closed list budget fails from $223/256$ onward. The order-256 subgroup of the BLS12-381 scalar field meets the budget at *every* smaller radius. Thus no smaller uniform failure radius is possible. [Sharp family boundary](../../../ArkLib/Research/ProximityGap/SmoothEighthListBoundary.lean)

The finite-length bound is stronger whenever $n>h$. Write $n=mh$ and $k=mj$ for the appropriate base $h$ above. Both 128-bit budgets fail by **$(h-j-2)m+1$ errors**, an improvement of $m-1$ errors. Using the larger saturation base gives MCA probability one and a list larger than $q^2$ by the same formula. For example, at rate $1/8$ every eligible length-512 domain fails the list budget by 445 errors. Every longer domain than 256 has a first-failure fraction strictly below $223/256$. Al Kindi's construction reserves one power-map fiber and spends unused polynomial degree on $m-1$ common roots. The MCA proof transfers a bad line from the punctured base and proves that the new roots preserve its bad scalars. [List lift and equality case](../../../ArkLib/Research/ProximityGap/SmoothReservedListBoundary.lean) · [MCA transfer and finite-length table](../../../ArkLib/Research/ProximityGap/SmoothReservedMcaBoundary.lean) · [Al Kindi, Theorem 1.1](https://eprint.iacr.org/2026/2245)

For a lower bound write $t=\lfloor\sqrt{n(k-1)-1}\rfloor$. On every injective domain of length $n\ge256$ at the four rates, the entire closed ball at $n-t$ errors, the first integer strictly above the finite Johnson radius, has list size at most $40n,32n,14n,14n$ respectively. This holds at every positive width. Whenever the budget covers this bound, $n-t+1$ is a lower bound on the first failure. For the two designated production fields the budgets are only $n$ and $2n$. The rate-$1/8$ case on the second field has a separate, tighter calculation. [Integer and list theorems](../../../ArkLib/Research/ProximityGap/Frontier/MultipleOmissionJohnson.lean) · [Two-sided theorem on the formal answer](../../../ArkLib/Research/ProximityGap/SmoothListRankBracket.lean) Degree-2 and degree-3 Hahn dual-eigenvalue inequalities and simultaneous `(s, r)` inclusion–omission sharpen these integer list bounds on every injective domain and positive width: at $n=2^{30}$, rate-$1/16$ `J+1` drops to $4{,}294{,}967{,}340$ ($4n$), rate-$1/4$ `J+1` drops $5.33\times$ to $6.44\text{B}$, rate-$1/8$ `J+2` drops $3.96\times$ to $5.74\text{B}$, and explicit sub-$2^{61}$ bounds hold $+4{,}799$, $+8{,}192$, $+10{,}592$, and $+12{,}288$ errors past Johnson. A division-free integer Cauchy–Schwarz hint bound confines every codeword of any over-budget `J+1`/`J+2` ball to a thin shell of width $+15{,}050$ to $+47{,}064$ above the Johnson agreement count. [Cubic Hahn bounds](../../../ArkLib/Research/ProximityGap/Frontier/CubicHahnJohnson.lean) · [Mixed inclusion–omission](../../../ArkLib/Research/ProximityGap/Frontier/MixedInclusionOmissionJohnson.lean) · [Generalized fiber rigidity](../../../ArkLib/Research/ProximityGap/Frontier/GeneralizedFiberRigidity.lean) · [Hint boundary shells](../../../ArkLib/Research/ProximityGap/Frontier/HintBoundaryShell.lean)

At each of the four base lengths $h$, attaining its list bound also constrains the field. For every embedded field $K$ with $h$ dividing $|K|-1$, the extension degree $[F:K]$ must be at most 2, 3, 31 or 6, in rate order. This follows by counting products and a second coefficient over $K$. The numerical optimum at the base lengths for rates $1/2,1/4,1/16$ remains open. [Field exclusions and extension-degree proof](../../../ArkLib/Research/ProximityGap/SmoothBaseSubfieldObstruction.lean)

On the two designated length-$2^{30}$ subgroups, the 128-bit MCA supremum is strictly below the finite-length Johnson radius $1-\sqrt{(k-1)/n}$ at all four rates on the first prime and at rates $1/8,1/16$ on the second. The comparison holds at every positive width. For lists at rate $1/8$ on the second prime, Johnson lies strictly between 694116762 and 694116763 errors. At 694116763 errors every closed ball contains at most 1,660,990,722 codewords, within the budget of 2,147,483,648. The first failing list count is therefore at least 694116764. [Designated-prime Johnson comparisons](../../../ArkLib/Research/ProximityGap/DesignatedPrimeJohnson.lean)

On every eligible smooth code, the Johnson radius lies on the Hamming grid exactly when $k=1$, or $k=2$ and $n$ is a perfect square. In dimension at least four, neither operational cutoff equals Johnson at any tolerance. On the second named field let $g=314491699$ at half rate and $g=536870913$ at quarter rate. In both cases $g<nJ<g+1$. Safety at $g$ is equivalent to an MCA supremum strictly above Johnson. Failure at $g$ is equivalent to one strictly below. The direction at each of these two counts remains open. [Grid-alignment theorem](../../../ArkLib/Research/ProximityGap/JohnsonGridEquality.lean) · [Named two-way equivalences](../../../ArkLib/Research/ProximityGap/SecondPrimeJohnsonPivot.lean)

**Other MCA fields.** At $n=2^{30}$, for prime-field subgroups with $268435458\le B=\lfloor p/2^{128}\rfloor\le536870913$, the four first failing counts in decreasing rate order are $268435456$, $\min(B,402653184)$, $\min(B,469762048)$ and $\min(B,503316480)$. On the first designated prime ($B=n$), rates $1/8$ and $1/16$ have operational supremum $1/2$. At half rate the first failing count lies in **[268435457, 313174699]**. A single received pair exceeds the scalar budget at the upper endpoint. Its predecessor still needs a uniform safety proof to establish that the endpoint is sharp. At quarter rate Lean bounds the first failure in **[447392428, 480946859]** errors. At 447392427 errors, the exact maximum is **894784856** bad labels. [Checked interval](../../../ArkLib/Research/ProximityGap/Frontier/QuarterRateTwoRichFloor.lean) · [Two rich families](quarter-rate-two-rich-cores.md) [Formal quarter-rate ceiling](../../../ArkLib/Research/ProximityGap/Frontier/_P1RateQuarterAdjacentExactPin.lean) · [Written two-head interval](three-rates-two-head-window.md) [Four-head witness](../../../ArkLib/Research/ProximityGap/Frontier/FirstPrimeSepticCores.lean) [Exact four-rate window](../../../ArkLib/Research/ProximityGap/Frontier/SharpApolarMCA.lean) · [First-prime evidence](integration-assessment-2026-11-21.md)

On the second designated prime ($B=2n$), the kernel-checked rate-$1/16$ supremum is **715827882/1073741824**. Every received pair is safe through **715827881** errors, and a three-head witness fails at the next count. At every positive interleaving width this also holds on every injective domain of that length whenever $\lfloor p/2^{128}\rfloor=2^{31}$. Lean proves that the larger prime-field interval $2013265923\le B\le2147483648$ has first failure $\lfloor B/3\rfloor$ on every injective length-$2^{30}$ domain. [All-domain classification](../../../ArkLib/Research/ProximityGap/Frontier/UniversalCubicThreshold.lean) · [Exact named theorem](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeCubicExact.lean) · [All-domain budget and probability theorem](../../../ArkLib/Research/ProximityGap/Frontier/UniversalCubicBudgetWindow.lean)

The same cutoff **715827882/n** holds at the second designated prime for every dimension $2\le K\le2^{26}$ and every positive width, on every injective domain of length $n$. The proof transports the predecessor safety down in dimension. A three-head construction attains failure in the smaller dimension. [Dimension comparison](../../../ArkLib/Research/ProximityGap/Frontier/DimensionRaiseMCA.lean) · [Named threshold and general field budgets](../../../ArkLib/Research/ProximityGap/Frontier/TerminalDimensionThreshold.lean)

At the second prime written geometric arguments give first-failure lower bounds of **314,070,001**, **536,080,001** and **671,088,640** at half, quarter and eighth rate. [Covered-hit charges](mca-covered-hits.md) give the first two improvements. The [quarter-rate variance test](mca-quarter-variance.md) strengthens the moving-center argument. [Integer occupancy](integer-head-occupancy.md) then sharpens the head count. [Strict weight](strict-weight-head-moments.md) and [coupled quotient moments](coupled-quotient-moments.md) retain the height and order constraints throughout the allocation. [The half- and quarter-rate proofs](mca-uncovered.md) use a derivative divisor to count exceptional scalars and give extra interpolation weight to sites outside the rich cores. The [moving center](mca-moving-center.md) changes coordinates on the covered sites. [Dividing translated coefficients](mca-center-layers.md) saves rows and further equations constrain the common factors. Lean checks weighted selection, the charge for missed sites, the saving for deficient heads and the bilinear allocation. An exact integer verifier checks the allocation. Lean proves the eighth-rate bound end to end on every injective domain of the named size: the logarithmic per-component price discharges the only hypothesis of the eighth-rate assembly. At half and quarter rate the sharper polar price gives Lean bounds of **309,812,501** and **529,407,001**; that assembly saturates near these values. Removing heavy heads, conditioning the surfaces on the removed heads, stacking Veronese levels and adding an anchored triangle determinant raises the Lean bounds to **310,289,902** and **529,979,156** ([kernel floors](second-prime-kernel-floors.md)). Using [higher fixed Hasse derivatives](fixed-hasse-quarter-safety.md) raises the quarter-rate Lean floor to **530,004,683**. [Quadratic ownership counts](quadratic-hasse-quarter-safety.md) raise it again to **530,085,877**. The [integer union estimate](integer-quadratic-quarter-safety.md) reaches **530,118,621**, then [received-line heights](received-line-quarter-safety.md) give **531,217,288** and [cofactor selection](received-line-cofactor-quarter.md) reaches **531,621,874**. [Sharing companion degree across factors](received-line-shared-quarter.md) raises this to **531,840,293**. The [nine-head allocation](received-line-nine-head-quarter.md) gives **531,864,001**. The [compatibility reserve](received-line-compatibility-reserve.md) raises this to **531,865,251**. [Integer occupancy and the new allocation](received-line-integer-occupancy-reserve.md) raise the Lean lower bounds on first failure to **311,950,001** at half rate and **531,935,001** at quarter rate. The written endpoints still need the graph intersection bounds, the derivative equation and the full conditioned allocation in Lean. Lean constructs the tangent-head interpolants. The geometric input from normalization and ramification is written for the half- and quarter-rate endpoints. On the designated subgroup, Lean proves failures by **380,283,564**, **553,648,129** and **679,477,248**, respectively. [Tangent determinants](tangent-polar-windows.md) · [Core multiplicities](core-multiplicity-mca.md) · [Polar kernel floors](second-prime-polar-safety.md) · [Shared-factor degree bounds](shared-factor-degrees.md) · [Eighth-rate geometric proof and verification scope](eighth-rich-head-safety.md) · [Half-rate witness](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeCyclicCubics.lean) · [Quarter-rate witness](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimePlanarQuartet.lean) · [Eighth-rate Lean witness](../../../ArkLib/Research/ProximityGap/Frontier/EighthTransverseAttack.lean) · [Geometric construction](eighth-transverse-mobius.md) · [Half-rate sparse surface polars](half-sparse-gauss-window.md) · [Half-rate blow-up window](half-blowup-gauss-window.md) · [Half-rate Lean core](../../../ArkLib/Research/ProximityGap/Frontier/HalfBlowupGaussWindow.lean) · [Quarter-rate blow-up window](quarter-blowup-gauss-window.md) · [Quarter-rate Lean core](../../../ArkLib/Research/ProximityGap/Frontier/QuarterBlowupGaussWindow.lean)

For every budget $1565873494\le B\le2013265922$, the last safe count is **671088639** and the first failure is **671088640**. The exact cutoff across the combined 581,610,155 budgets is $\max(671088640,\lfloor B/3\rfloor)/n$. On the integer steps $671088640\le e\le715827881$, the exact error probability is $3(e+1)/p$ whenever $p\ge2305843008139952128$. [Combined Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/ThreeHeadThresholdCurve.lean)

At rate $1/16$ the three-head interval extends to every multiple of 16 from $2^{30}$ onward in characteristic above $3n^2$. A two-interpolant argument gives an explicit two-head interval at rates $1/4$, $1/8$ and $1/16$ in characteristic above $2n$. The three-rate two-head window is now kernel-verified in Lean ([ThreeRatesTwoHeadCorollary](../../../ArkLib/Research/ProximityGap/Frontier/ThreeRatesTwoHeadCorollary.lean) via `DoubleQuadraticThreshold` and `SmoothTwoHeadProduction`), and it holds on every smooth domain of length $2^\nu\ge2^{30}$ over every finite field for budgets through $2(n-k-\lfloor(n-1)/3\rfloor)+1$ ([UniformTwoHeadThreshold](../../../ArkLib/Research/ProximityGap/Frontier/UniformTwoHeadThreshold.lean)); the length-uniform rate-$1/16$ three-head interval and the five-eighths plateau are now kernel-verified for every $n=16k\ge2^{30}$ in characteristic above $3n^2$ ([UniformThreeHeadThreshold](../../../ArkLib/Research/ProximityGap/Frontier/UniformThreeHeadThreshold.lean)). [Length-uniform interval](uniform-three-head-threshold.md) · [Adjacent five-eighths plateau](rate-sixteenth-three-head-plateau.md) · [Three two-head windows](three-rates-two-head-window.md)

**List budgets with a short numerical formula.** On every injective domain, for $1\le k\le n$ and positive width, the worst list at $n-k$ errors has exactly $C=\binom{n}{k}$ words. If $\lfloor C/(k+1)\rfloor\le B<C$ and $B<q$, the first failure is $n-k$. If $C\le B<q$, it is $n-k+1$. For other budgets the rank test still applies. Further results include first failures of 94 at length 128 and quarter rate over a degree-27 extension, and 268435457 at length $2^{30}$ and half rate on a field with budget two. At every length through $2^{128}$ the scalar list cutoff transfers to every positive width over every finite field. [Binomial window](../../../ArkLib/Research/ProximityGap/Frontier/ListInterpolationBoundary.lean) · [PR #520](https://github.com/SlopDotCash/proximityprize/pull/520) · [Extension-field example](../../../ArkLib/Research/ProximityGap/Frontier/SubfieldQuarterListThreshold.lean) · [Budget-two example](../../../ArkLib/Research/ProximityGap/Frontier/QuarterBudgetTwoThreshold.lean) · [Scalar projection](../../../ArkLib/Research/ProximityGap/Frontier/InterleavedListProjection.lean)

Other results explain why the field and particular domain matter. Prime-field sequences have different MCA behaviors on the two sides of the entropy threshold, and the critical exponent itself permits different outcomes. At $n=k+2e$, the unconditional extremum over domain and received pair is sharp, while attainment on a specified smooth domain requires further information about that domain. Character cancellation remains an open input to one route to shorter production bounds. [Prime-field phase law](../../../ArkLib/Research/ProximityGap/Frontier/PrimeFieldEntropyPhase.lean) · [Critical examples](../../../ArkLib/Research/ProximityGap/Frontier/PrimeFieldCriticalEntropy.lean) · [Apolar extremum](../../../ArkLib/Research/ProximityGap/Frontier/ApolarEndpointExact.lean) · [Conditional incidence route](../../../ArkLib/Research/ProximityGap/Frontier/_PrizeFloorOfBGK.lean)

For an explicitly presented finite field, the list test also has executable Lean functions `gaussianSafe` and `gaussianPairSafe`. They calculate the required kernel dimensions by field operations on the domain coordinates. The evaluator tests include a half-rate code over the field with three elements, with cases for failure at zero, failure at one and safety through radius one. The second function uses a single extra pair constraint at a time when the pair bound applies. [Executable radii and the 128-bit correctness theorem](../../../ArkLib/Research/ProximityGap/RankExecutable.lean) · [Executable MCA test](../../../ArkLib/Research/ProximityGap/Frontier/SimultaneousSupportGaussian.lean) · [Verified Gaussian elimination](../../../ArkLib/Research/ProximityGap/Frontier/FiniteGaussianNullity.lean) · [Executable list tests and correctness proofs](../../../ArkLib/Research/ProximityGap/Frontier/ListSupportGaussian.lean)

At the second prime, a hypothetical counterexample at 715827881 errors would force too many scalar labels onto a single irreducible cubic. The checked upper bound for the original cubic, together with the lower bound forced by those labels, excludes that case. A three-head construction gives an over-budget received pair at 715827882. Lean proves that the universal rank formula and its Gaussian-elimination implementation return that integer on the named code. At the same budget and length the result holds on every smooth domain over every eligible finite field, including extension fields. The field-order certificate supplies the characteristic bound used by the cubic argument. [Cubic exclusion and matching witness](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeCubicExact.lean) · [Executable equality](../../../ArkLib/Research/ProximityGap/SecondPrimeRankReview.lean) · [All smooth fields at this budget](../../../ArkLib/Research/ProximityGap/SecondBudgetSmoothReview.lean)

For every smooth length-$2^{30}$ domain at rate $1/16$, including domains over extension fields, the first failing count is $\max(671088640,\lfloor B/3\rfloor)$ for $1565873494\le B\le2147483648$ at 128-bit tolerance. A subgroup of order $2^{30}$ forces $2^{30}\mid(q-1)$. For $q<2^{256}$ the field-order proof deduces that the characteristic is at least 2013265921, which supplies the characteristic hypothesis of the geometric argument. The same proof package gives the exact worst-pair probability $3(e+1)/q$ for $671088640\le e\le715827881$ when $2305843008139952128\le q<2^{256}$. [Characteristic certificate](../../../ArkLib/Research/ProximityGap/Frontier/SmoothCubicCharacteristic.lean) · [All widths and the rank answer](../../../ArkLib/Research/ProximityGap/Frontier/SmoothCubicBudgetWindow.lean)

A certified example uses the quadratic extension of the prime field of order $1433·2^{69}+1$. Its 128-bit budget is 2102772736, and its rate-$1/16$ MCA test first fails at 700924245 errors on the order-$2^{30}$ subgroup. Lean proves the extension degree, the order of the subgroup generator and the literal rank answer. [Quadratic-extension example](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticCubicWindowExample.lean)

## Reproducing the evidence

Use a checkout with its own project build directory and the pinned toolchain and dependencies. The test target checks reviewer declarations and numerical cases. The flagship manifest checks transitive axiom dependencies. The Python probe provides an independent finite-field calculation. [Review client](../../../ArkLib/Tests/ProximityPrize/GrandChallengeReview.lean) · [Flagship manifest](../../../scripts/flagship_axioms.txt)

```sh
git rev-parse HEAD
./scripts/lake-locked.sh exe cache get
LEAN_ABORT_ON_PANIC=1 ./scripts/validate.sh --axioms
python3 scripts/probes/probe_supplied_domain_rank_thresholds.py
```

## Prize submission

The sponsor describes the statement as preliminary. Its guidelines call for acceptance at a reputable field-appropriate conference or journal, a publicly archived academic version, and an emailed PDF explaining the result and its relationship to prior work. AI-assisted work requires human verification and editing. The judges assess significance and eligibility. The repository records the formal result, while numerical production evaluations, peer review and prize adjudication have their own evidence requirements. [Submission guidelines and FAQ](https://proximityprize.org/)
