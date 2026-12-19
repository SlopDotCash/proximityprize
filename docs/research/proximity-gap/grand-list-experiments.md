# Which agreement sets can coexist in a large list?

Research log begun 2026-12-11 on `6845b5d`. This concerns only the [grand list challenge](https://proximityprize.org/). For a finite field of size \(q\), a smooth coset of size \(n\), dimension \(k\) and positive width, write \(L(t)\) for the worst list at **at least** \(t\) joint agreements. Put \(B=\lfloor q/2^{128}\rfloor\). The operational target is to compute the first integer \(e\) with \(L(n-e)>B\). With closed balls, when this integer is positive the real safe set is \([0,e/n)\). The last safe grid point is \((e-1)/n\). [ArkLib's contract](https://github.com/Verified-zkEVM/ArkLib/blob/167a487848640cfcf1870b6f9839be5b28a4c57c/ArkLib/Data/CodingTheory/ProximityGap/GrandChallenges.lean) uses this adjacent pair.

## 17 December follow-up on the named fields

[Four serving fibres](fourth-root-palettes.md) lower the eighth-rate P1
ceiling to **918,552,539**. The class budget is 110,376 per full fibre.
The two fourth-root rows use 71,812 and 38,564 classes, so the common
vanisher still fits. With [eight reserved fibres](eighth-root-palettes.md),
a common phase works for both fields. After counting the six additional
populations without duplication, the ceilings fall to **918,552,532**
and **918,552,563**. On the converse side, [contact branches](contact-branches.md),
[component populations](contact-components.md), the [half-rate comparison](contact-half-limit.md)
and [reducing the discriminant](contact-discriminant.md) improve the
written floors at both list budgets. [Controlling hits on each
component](contact-support.md) adds another 31 and 4 safe errors at
budget $n$ for rates $1/8$ and $1/16$. See the [current intervals](full-prize-review.md#earlier-joint-lean-bracket-and-named-benchmark-fields).
The explicit constructions and the safety arguments have separate proof obligations.

## Proof proposal

A large list puts a strong restriction on the same received word viewed on many different sets of coordinates. Near capacity one can see this by keeping \(k+3\) coordinates. A word that misses exactly two of them determines a pair. Every other such pair belongs to the same fractional linear involution, so an exceptional number of pairs can occur for two reasons. The involution can be a symmetry of the subgroup, or the sample can happen to retain many of the pairs of a particular nonsymmetry. The second possibility should be rare even when the adversary chooses the map **after** seeing the sample. Two disjoint pairs determine the involution. This leaves fewer than \(n^4\) choices with at least two pairs, which makes high moments of a random sample useful. The fraction of retained pairs should scale as the square of the retained fraction. This cancels the large loss at the lower rates in the [earlier inverse estimate](surveys/2026-11-29-list-inverse-theorem.md#36-characteristic-p).

My first test is whether that observation forces product-class extremizers over the actual prime fields at \(t=k+1\). At higher agreement a candidate proof would have to find a comparable family of small local certificates for the **actual** agreement sets, paying for many redundant restrictions only once. This is where the proposal can fail. A list can already beat the budget while occupying a tiny fraction of the possible supports. A bound whose numerator still counts essentially all subsets of the domain will be too large. I will test the numerical consequence before treating the sampling method as a candidate for the whole interval.

On the construction side the natural conjecture is that the surplus comes from the cheapest way to make many locators identical modulo a low-degree divisor. The [reserved-fibre construction](https://eprint.iacr.org/2026/2245) fixes the constant term. The [two-anchor study](sponsor-regime-ceilings.md) also fixes values on one fibre and spends sites on another. I want to test whether dividing out a pole instead of prescribing a whole extra fibre frees enough choices to make a larger list. If the divisor is \(Y(Y-1)\), the numerator can use one extra root. The common vanishing factor can be placed over the pole itself. This keeps both fourth roots of unity available. The quantity to optimize is the mass of the most frequent values at the remaining anchor, with the degree and label constraints imposed **before** counting available values.

These variations are motivated by gaps in the local estimates. I have no priority claim for them. A full proof would need the upper bound and a construction to meet at consecutive integers.

## External checks

* [Brakensiek and coauthors](https://arxiv.org/abs/2609.08005), [Jeronimo](https://arxiv.org/abs/2609.05870) and [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) obtain polynomial list bounds for fixed slack in large characteristic. The dependence on the slack matters when the required list cap is fixed. The [third-order calculations here](fourth-order-list-bounds.md) quantify that issue.
* [Alrabiah, Goyal and Guruswami](https://arxiv.org/abs/2611.07607) give obstructions for full-length codes. An additive configuration on the full prime field need not be contained in a dyadic subgroup.
* [Upstream certificate witnesses](https://github.com/Verified-zkEVM/ArkLib/blob/167a487848640cfcf1870b6f9839be5b28a4c57c/ArkLib/Data/CodingTheory/ProximityGap/GrandChallenges/CertificateWitnesses.lean) provide one-sided bounds and extension-field packing. [better.codes](https://better.codes/) and its [repository](https://github.com/proximity-prize/proximity-prize/tree/4533893ea5c4fb012e057c68fb3f2381b0ceac26) optimize the toy protocol. A protocol score alone gives no adjacent crossing for this question.

At lengths 64 and 128, [a weighted count of exchanged hits](exchanged-hits.md)
determines the first failure at all four rates on explicit budget intervals.
The proof prices a column by the possible parities of the marks omitted by
its occupants. The algebraic census and the weighted count have separate
verification steps. [Requiring a compatible third hit](compatible-exchanges.md)
lowers both minimum budgets.

## New tests from simultaneous interpolation

The [revised first-order profiles](short-contact-profiles.md) give safe
counts of 323,513,943, 555,064,234, 713,799,711 and 822,354,717 at both
named primes, in rate order. The probe identifies which inequality
fails first at one more error for each fixed choice of parameters.

[Hermite trajectory rank](hermite-trajectory-rank.md) controls the degrees
of independent equations that retain contact at every site. Counting
[successive degree layers](hermite-layers.md) constrains common factors
with multiplicity. At 722 million half-rate agreements the
[critical product](critical-product.md) and [lower-order eliminant](compressed-eliminant.md)
leave [a large regular population](eliminant-population.md) necessary
for any overflow. [All multiplicities alone](hermite-hilbert-obstruction.md)
can miss compatibility with a single centre, which motivates retaining
[the polynomial of the marked hits](hit-polynomial-rank.md). The
[kernel obstruction](kernel-slicing.md) limits the reach of this method
at low derivative order. The [tangent frame](normal-frame.md) treats
the half-rate phase-one word through order 40. [Dividing out the
hits](moving-conormals.md) and [varying interpolation nodes](moving-secants.md)
exclude all supports through orders 51, 90, 126 and 279 on suitable
words. [Projecting the tangent directions](varying-secants.md) extends
those exclusions to orders 52, 92, 127 and 280. A separate [fibre rank bound](fibre-difference-rank.md) counts
actual solutions when enough projections have low rank. [Pairing half-fibres](coupled-half-fibres.md)
strengthens the BLS conclusion to 47 fibres. At 722 million agreements,
[active-product bounds](active-products.md) can be followed by
[high-site tests](mixed-contact-defect.md). A separate [deletion schedule](residual-deletions.md)
leaves weights 7 through 15. [Taylor generator pairs](sixteen-base.md)
reduce several isolated counts.
[Higher anchor moments](higher-anchor-moments.md)
give a separate necessary condition for a list exceeding the budget.

The [December 12 review](december-list-transfer.md) separates the
ingredients usable in the given finite field. The [shared-label
bound](shared-locator-rank.md) relates message and complementary
locator dimensions. [Taylor reconstruction](taylor-span-rank.md)
turns this into a stronger tradeoff on a common equation and
safety on affine subspaces. For over-budget lists the
[quadratic and cubic product bounds](anchor-triples.md) constrain
every translation. [Individual products](shared-product-packets.md)
have limited multiplicity and [mixed moments](mixed-anchor-moments.md)
give almost the maximum possible quadratic expansion at half rate.

The [full phase](named-pole-transport.md) preserves an extra bit
at a pole. [Using two fibres](named-two-fibres.md) lowers the
half-rate first-failure ceilings on the first and second named
primes to 494,925,579 and 494,927,053 respectively. These gains are
[optimal within the two formal label families](two-fibre-limit.md),
including allocations split between the fibres.

## What the tests changed

1. **Can the large list always be recognized from a short syndrome?**
   The [volume obstruction](list-volume-obstruction.md) rules this out
   for the proposed uniform bound. At slack of order $1/\log p$, even
   typical centres can have exponential lists. A second construction
   with a pole outside the domain survives in characteristic zero.
   A useful inverse result therefore needs a hypothesis on how close
   the list is to the maximum, or a restriction on slack and field size.
2. **Can we at least identify the largest list?** At $k+1$ agreements,
   [one exceptional deletion and a second moment](punctured-product-lists.md)
   give this for dyadic $n\ge64d^2$ at rate $1/d$ and $p>43n/7$.
   For $n\ge32768$ the weaker $p>21n/5$ suffices. There are additional
   cases at smaller lengths and large characteristic.
   With $P=\binom n{k+1}/n$, the maximum is $P$ at every positive width.
   The next agreement has a sufficient budget below $56\cdot10^{-12}P$
   at production length by [averaging retained pairs](average-involution-list.md). This determines two intervals of exact first
   failures. It still leaves a bound above $2^{128}$ at $k+2$.
   The cost of the support count dominates the saving from averaging.
3. **Can we eliminate the dependence on interleaving width?**
   [Counting the extra agreements forced by a collision](scalar-projection-list.md)
   gives equality of scalar and interleaved budget tests at every
   smooth length for $q\le2^{2^{128}}$. The scalar question remains.
4. **Can a common pole raise the number of failures?**
   [The simultaneous construction](simultaneous-pole-lists.md) exceeds
   the entropy coefficient two from the [reserved-fibre method](https://opencryptology.org/2026/2245.pdf)
   along a half-rate sequence. [Allocating the remaining fibre](pole-palette.md)
   improves the actual half-rate failure certificate at $n=2^{30}$.
   Raising the gain by even one more site is impossible within the
   specified signed-label allocation, for each of the three budgets.
   Enlarging the search from cost five to six gave the same answers.
   The tail and Fourier estimates explain why. [Moving sites](pole-palette.md#changing-the-size-and-path-sum)
   from the support to the common zero set and changing the path sum
   also failed to improve these gains at cost at most five.
5. **Can we improve the universal bound in the interval left over?**
   The earlier interpolation proof exploited a derivative degree cap
   when counting inputs. A successive Taylor remainder basis retains
   that cap after substitution. The elementary change gives a first
   saving. Cancellations between products of two and four terms give
   a larger one. [The two rank estimates](adapted-taylor-lists.md)
   reduce the number of independent constraints at every site without
   increasing the degree of the certificate or its list charge.
6. **Can puncturing locate the exact boundary at a second agreement level?**
   At length 16 and half rate it can. At ten hits the maximum is
   [exactly thirteen](thirteen-septics.md) in characteristic zero or
   $p>2^{84}$. A fourteen-word list would have a fifteen-site
   puncture carrying six words. The complete-graph alternative is
   impossible and the remaining configurations reduce to 54,836
   extensions of shorter syndromes. Combining this result with the
   five- and seven-error maxima settles every budget on the prime-field
   length-16 half-rate instance. The upper census depends on this
   length and does not scale directly to production.
   The [same thirteen messages](lifted-septics.md) give longer
   constructions through budget twelve. At length 32 and budget four
   the first failure is exactly ten errors.
7. **Can we recover the missing point of a punctured centre?**
   At quarter rate on sixteen sites, always choosing a deletion
   retaining the most words forces each new value to be predicted
   by four old sites in every list of size at least 229 at five
   agreements. All surviving patterns are product classes.
   The [resulting maximum](five-cubic-agreements.md) is exactly
   273 in characteristic zero or $p>2^{124}$.

8. **Why should four consecutive Taylor coefficients be enough?**
   A fifth independent gradient cannot occur in four local parameters.
   The difficulty is that a dependence among the first four could be
   temporary. Choosing a variable Taylor centre gives a differential
   recurrence that propagates the first dependence. This makes the
   [rank test](saturated-contact.md) exact. The same argument supplies
   a counterexample to specializing the centre before taking the rank.

## Sharp results in restricted families

[Dyadic punctures](dyadic-punctures.md) keep a growing number of
errors in a coset. This gives an exact first failure at $n-k-1$
in a range of very large fields. [Two omissions and short Galois
conjugates](dyadic-gradient.md) extend that range to budgets
$P2^{-2^{-23}n^{1/6}}\le B<P$ for $n\ge2^{148}$, where
$P=\binom n{k+1}/n$. This written bound covers arbitrary centres at
all four rates and any positive width. At quotient size 128 the
[cubic path maximum](cubic-path-maximum.md) and
[finite-field inverse](named-cubic-inverse.md) determine the limit
of the fibre construction over both named primes. Any further
messages satisfy a [stabilizer restriction](named-cubic-stabilizer.md).
The worst list on the production grids remains open. The [one-extra-root proof](extra-root-centres.md)
determines four rational-centre maxima. A [puncture obstruction](finite-field-punctures.md)
limits lifting to characteristic zero. A [trajectory obstruction](trajectory-obstruction.md)
explains why polynomiality without hit information cannot remove
an entire power of $k$ from the regular count.

## Smaller witnesses for a failing list

[Short intersections](syndrome-depth.md) replace the search over one
support per message by a dimension bound and a count of distinct linear
lifts. [Lean now checks the minimal-support criterion](syndrome-depth.md#what-lean-proves)
directly for the library list size. At 350,504,916 half-rate errors, [greedy selection](shift-half.md)
cut the bound to 3,376. The stronger [joint estimate](simultaneous-half.md)
now proves safety at that count. [Compatible deformations](list-deformation-line.md)
and [the terminal plane](short-syndrome-plane.md) identify ranges where
one-dimensional intersections suffice. Searching these intersections
still exceeds the available computations at the designated length.

## What still needs a proof

For every smooth length-$2^{30}$ domain over a prime field
$P_{\rm BLS}\le p<2^{256}$, the resulting **written** first-failure
intervals are below. The upper endpoints at the last two rates and
the current formal intervals are in [the staircase bracket](staircase-lists.md).

| Rate | First failure at least | First failure at most |
|---|---:|---:|
| 1/2 | 351,505,565 | 524,287,967 |
| 1/4 | 599,662,225 | 794,820,609 |
| 1/8 | 763,069,706 | 931,135,489 |
| 1/16 | 869,444,372 | 1,002,438,657 |

At half rate, [a weighted grade and new weight-eight support](combined-722293.md)
add **3,513** safe errors beyond the
[marked-contact calculation](marked-contact-half.md). The full replay
covers 268 cases. The rank and geometry argument is written. Lean checks
local grade inequalities and the earlier marked-contact comparison.
[Simultaneous caps and switching moment estimates](joint-caps-half.md)
add **442** more errors to the safe range, reaching **351,449,266**.
[Keeping the same grade in both boundary estimates](joint-boundary-list.md)
adds **9,558** more and reaches **351,458,824** safe errors.
[Switching sections and leading coefficients](switching-contact.md)
then add **1,052** to reach **351,459,876**. The exact audit checks the
complete 268-case schedule, including two degree-26 repairs.
[Charging coefficient zeros with multiplicity](coefficient-list.md)
adds another **1,683** safe errors. All 268 terminal cases pass at
722,280,265 agreements. Lean checks the local order bound and the
finite sum. The geometry and full replay remain separate inputs.
[Changing the order on one grade](contact-high-sites.md) and repairing
the low-weight and weight-twelve comparisons add **1,108** safe errors.
That comparison needs 722,279,157 joint agreements.
[Combining unit content and high contact](content-high-sites.md)
independently reduces the high-sites requirement by **1,000** to
**722,278,157**. Its 268 cases use one common marking. Lean checks
the corrected grade-94 comparisons from the local bounds and budgets.

[Retaining the grade forced by the coefficient](retained-boundary-list.md)
lowers the requirement to **722,250,000** agreements. This adds **29,157**
safe errors over high sites or **28,157** over the combined estimate. The full replay covers 268 cases, and an independent check
matches all 773 entries in 54 Lean tables.
[Pricing the roots of a full-degree coefficient](list-top-coefficient.md)
adds another **13,740** safe errors, reaching **351,505,564**.
The 268-case calculation uses 14 new full-degree comparisons.
Lean checks their contact debits and a noncancellation argument.
The passage from interpolation to the bounds on the whole list is written.

Independently, [counting the sites with content order zero](content-reserve-half.md)
adds **358** safe errors over the switching bound to reach **351,460,234**. The
[Lean summation](../../../ArkLib/Research/ProximityGap/Frontier/ListContentReserve.lean)
retains the positive margins in the two exceptional comparisons given
the local and global budgets. The geometric reduction remains written.

[Using the grade of each retained partition](graded-source-half.md)
gives **351,463,824** safe errors. This adds **1,157** over the
high-contact comparison. Lean checks the 46 marked prices at weight
eleven and degree 25 for the supplied ranks. All 268 terminal cases
are covered by the written proof and finite calculation.

An independent [common contact histogram](contact-histogram.md)
verifies 351,447,602 safe errors across the same 268 cases, giving a
separate comparison on the limiting grade. These schedules are
alternatives. The [conditional Hankel cut](contact-observable.md)
does not give a uniform improvement.

At rates $1/8$ and $1/16$ the [boundary of the retained graph](pp26-terminal.md)
gives smaller populations at 310,672,158 and 204,297,453 agreements.
At eighth rate [a signed cubic cut](pp26-signedeighth.md) adds 39 safe
errors. It checks the two positive-slot degrees left by the previous
cuts. The full argument uses written geometry and exact arithmetic.

At quarter rate [a grade exclusion on each degree interval](pp26-sharp.md)
adds 1,200 safe errors on every injective grid. The two grade losses use
opposite ends of the interval. Lean verifies the local inequalities.
The rank argument and the total charge are written and checked by exact
arithmetic.

The [signed total-degree cap](pp26-curves.md) improves the quarter-rate
floor by 54 errors on every injective grid. The proof charges the
loss in width and total degree to the same coefficient. Lean checks
the new inequality and its summation. The remaining interpolation and
population bounds use a written argument and exact arithmetic.

The [independent half-rate argument](newton-prices-half.md) uses two comparisons
for seven linear cases. The [length bands](trace-bands.md) now follow
in Lean from the [explicit forward coefficient equations](newton-half.md#formal-boundary)
at weight eight. The global estimates remain written.
[Trace reconstruction](trace-half.md) gives an independent argument.
For comparison the [two orientations with revised scores](oriented-stronger.md)
give the formal half-rate ceiling 524,287,996.
The [weighted quadratic bound](quadratic-adaptive.md) controls actual
local ranks from contact and factor hypotheses.

All four lower endpoints use [cancellation of local ranks](telescoping-quotient.md),
[contact at hits and misses](hit-miss-contact.md) and
[simultaneous degree and plane bounds](filtered-incidence.md).
The [all-order rank proof](all-order-taylor.md) and
[lattice sums](brion-bands.md) allow a
[cut on the number of positive-order jet factors](clipped-rank.md).
The new common step is [differentiation on each component](differential-cuts.md).
A proper derivative cuts down the dimension. If all derivatives
preserve the component and its Taylor tail vanishes, the coefficient
image has a cheap slice at the variable Taylor centre.
At 722,000,000 agreements [unequal powers of two factors](residual-synthesis.md)
reduce an overflow to one irreducible equation with 268 possible degree triples.
[Contact-dependent orders and marked full fibres](combined-722298.md)
cover all 268 triples at 722,297,983 agreements. This gives 51,017 more
safe errors. The exact checks include all grade and last-degree choices
at weight eleven. The [previous 68-case proof](combined-722350.md) works at
[722,349,000 agreements](combined-722349.md) by changing the weighted
source at degree 28 and checking 296 retained patterns at weight twelve. Joint tests on grade and height control two hard
coefficient patterns in [degree 26](degree-26-half.md) and
[degree 27](late-eleven.md). The [shared Hankel recurrence](four-observables.md)
gives a separate approach to individual cases below this marking.
The [722,382,500-agreement proof](extended-722382.md) keeps 58 triples.
A [quadratic grade estimate](extended-higher.md) bounds the retained
degree in the two degree-27 cases at weight eleven.
The [722,389,251-agreement proof](retained-722389.md) allows two
additional lengths at retained degree 22, using the same moment
calculation at weights eleven and twelve. A [polynomial cancellation](contact-deficit.md)
controls a rational function on each trajectory at lower hit counts.
The [722,394,512-agreement proof](focused-grades.md) uses
a separate witness for each of four grade restrictions. This keeps
the same 55 triples as the next larger marking.
The [722,400,000-agreement proof](combined-7224.md) leaves
[55 possibilities](primary-7224.md). A [different grade](eight-7224.md)
recovers the degree-23 comparison at weight eight.
[Signed sections](signed-7224.md) and the
[bound on retained degree](higher-7224.md) handle the new low-degree
cases at larger weights.
An [alternative calculation on 36 triples](transfer-7224978.md)
works with 722,497,800 marked hits. At 722 million hits the
[uniform list ceiling](large-722.md) fits the budget for every prime
above $2^{262}$, outside the field range of the table.
The [722,500,000-agreement proof](combined-7225.md) uses that reduction
and [a second marking](primary-7225.md) to retain 36 triples.
[Affine orders](eight-ungraded.md), [signed comparisons](signed-7225.md)
and [the extra grade of long coefficients](eleven-middle.md) close them.
The earlier [722,800,000-agreement proof](combined-7228.md)
combines a [multiplicity-35 reduction](primary-7228.md) with individual counts at
[weight eight](eight-middle.md), [weight nine](nine-ranges.md),
[weight ten](ten-ranges.md) and [higher weights](higher-weights.md).
The earlier [723-million proof](combined-below-half.md) covers 31
triples by [a quadratic frequency test](primary-below-half.md),
[local moments](terminal-below-half.md) and [linear weight-eight cuts](eight-linear.md).
The previous [combined comparison](combined-w-half.md) covers 32
triples, using [eight contact ranges](seventeen-ranges.md) in degree 17.
In the preceding bound [restricting to the occupied range of orders](short-tuples-half.md)
finishes the 31 triples from [the W reduction](primary-w-half.md)
together with [two linear families](linear-w-half.md). The earlier
[larger primary family](paired-prices-half.md) uses a
[weight-nine moment estimate](nine-moment-half.md). The earlier
[repriced schedule](repriced-half.md) combines the
[degree-seventeen estimate](seventeen-linear.md) with [signed quotient cuts](signed-half.md)
and the [weighted curvature estimate](weighted-curvature.md).
Earlier [Hermite interpolation and separate population charges](hermite-half.md)
combine with [degree-specific prices](degree-prices-half.md).
[Direct contact prices](priced-half.md) remove every
degree-ten case at weight nine. [Simultaneous site orders](simultaneous-half.md)
use the first two derivatives on the same hits. [Grade intervals](banded-half.md)
reduce the loss from using different terminal support bounds.
[Averaging punctures](shift-half.md) on a fixed irreducible
branch limits the population loss. A [tighter contact allowance](short-half.md) pays for a
larger height threshold. [Stopping three quotient chains early](stopped-half.md)
improves the [weighted comparison](stronger-linear-half.md) and
[leading coefficient bound](height-half.md) for linear equations. For quadratics the [joint discriminant bound](mixed-half.md)
controls two multiplicities and a [fixed set](vertical-half.md) forces a
common factor in the site variable.
The [population estimate](tight-quadratics.md) for solutions nearly
exhausting their contact allowance and [the linear-factor estimate](linear-hit-moment.md)
are separate. At quarter rate a [grade-specific count](grade-refund-quarter.md)
recovers width in the degree-24 quadratic. The earlier
[third-derivative orders](priced-quarter.md) handle 46
terminal triples. The [base-point correction](base-point-quarter.md) reduces
the Hankel charge. A [cubic denominator](twenty-nine-quarter.md) in a
fourth differential invariant allows primary multiplicity 29. The
[previous schedule](thirty-quarter.md) used multiplicity thirty. The [missed-site argument](leading-cubic-hit.md),
[stopped cubic](stopped-cubic.md) and [second coefficient](second-trace.md)
strengthen [the trace bound](quadratic-trace.md). The
[Hankel determinant](amplified-hankel.md) gives high multiplicity.
When all three determinants vanish, counting poles on the two
branches separately controls the Taylor graph. The [previous proof](long-quarter.md)
uses [Newton polygons](newton-quarter.md), [common graded orders](graded-hit-orders.md)
and [a cubic coefficient](cubic-hit-moment.md).
The [four-cap calculation](four-cap-graph.md) gives a separate
direct count at low graded degree. The [shifted](shifted-quarter.md) and
[weighted discriminant](weighted-quarter.md) estimates handle
weights twelve and thirteen. [Reciprocal series](reciprocal-top.md) describe the local
column relations in every order.
The [eighth-rate Hermite proof](hermite-eighth.md) uses multiplicity
31 on the trajectories outside the common factors.
In the [previous calculation](refined-eighth.md) the initial site order depends
on contact. The [earlier stopped comparisons](stopped-eighth.md)
preserve the cap on positive factors. In the [prior calculation](final-eighth.md)
a separate bound on reducible
cubics leaves room for a larger support in the [last quotient](decreasing-cap.md).
The [strict graph calculation](strict-graph.md) supplies the small-degree case.
The [occupied-site inequality](occupied-sites.md) bounds the population
of a single equation under additional hypotheses on its separant.
The [tilted support at sixteenth rate](tilted-sixteenth.md) distinguishes
the remaining three grades and gives a polynomial lift of the signed
quotient comparison. The [Hermite proof](hermite-sixteenth.md) chooses the
shift separately for each retained factor. In the [prior bound](dual-sixteenth.md),
four remaining equations use
contact-dependent orders and the derivative discount. A [last-slot
degree cap](retained-sixteenth.md) controls two earlier quartics. In the [earlier proof](graph-sixteenth.md)
two quartic equations
use a third cap for small positive degree and a proper intersection
on the [separant ladder](separant-ladder.md) for larger degree. The [earlier multiplicity](primary-multiplicity.md)
and [indicial bounds](indicial-list.md) give additional estimates
under different hypotheses.
The [multiaffine obstruction](multiaffine-contact.md) rules out
one proposed higher-order interpolation space even for two words.
The [stopped quotient](stopped-quotient.md) retains a final rank
and [a content estimate](top-cubic-hit.md) handles two cubic cases.
[Third-order interpolation](third-moment-orders.md) supplies a conditional
quarter-rate count when every distribution has concentrated hits.
At sixteenth rate, an [explicit list with maximum apolar degree](list-full-apolar.md)
shows that a short annihilator is unnecessary for overflow.
A [common set of Laurent patterns](common-laurent-lists.md) across
31 primes cannot improve any of these four upper endpoints.
At sixteenth rate, [four coset moments](sixteenth-coset-moments.md)
constrain witnesses under additional centre and separation assumptions.
[Punctured fibres](separated-cosets.md) show why periodic pairs are
hard to force. A different [sparse ratio restriction](moving-poles.md)
applies to sublists at larger agreement counts.
The BLS scalar prime admits [a field-specific Laurent bound](bls-laurent-256.md)
for one fixed order-256 family per size at eighth rate and
[an opposite-value bound](bls-opposite-separation.md) for the fixed
half-rate pole profile. [Quotient rigidity](quotient-escape.md) gives
exact optima in an enlarged family at three primes. These results
concern restricted constructions. At sixteenth rate
[the order-512 calculation](bls-laurent-512.md) gives a separate
restricted cutoff. [Square classes](list-square-classes.md) strengthen the
[power-class bounds](list-power-classes.md) that constrain
arbitrary lists at one more agreement than each common construction.
[A fourth-moment estimate](list-pair-products.md) gives quadratic
product growth even at the construction counts. [Shared roots and jets at infinity](list-pair-tails.md)
strengthen it and bound the number of exceptional translations.
The upper endpoints at half and quarter rate use the
[partial fibre](pole-palette.md) and the [cubic divisor](new-quotient.md) respectively.
The quarter-rate upper endpoint has a
[Lean construction](../../../ArkLib/Research/ProximityGap/Frontier/CubicSynthesis.lean)
with all the degree, cardinality and joint distance bounds. The
[prize inequality](../../../ArkLib/Research/ProximityGap/Frontier/CubicPrizeFailure.lean)
is proved using the canonical interleaved list size.
At half rate, [dual flags](dual-flag-lists.md) strengthen the
[weighted plane argument](weighted-plane-lists.md). Any over-budget
list at the BLS scalar prime with at least 549,320,000 agreements
has packed affine dimension at least 25. At 549,453,955 agreements
a [seventh-order comparison](shortened-seven.md) also forces the
residual degree above 1,281,958 through affine dimension 100.
A [fifth-order test](shortened-five.md) also excludes any affine
dimension if the differences after division by a common factor
have degree at most 1,040,000, even at 549,453,865 agreements.
With 549,453,955 agreements, the [separant ladder](shortened-ladder.md)
raises this threshold to 1,066,275 in every dimension.
[Binary choices of fibres](binary-pole-rank.md) obstruct a general
reduction to a few low-rank families at 549,453,955 hits.
For [three simple locator models](arbitrary-pole-centres.md), optimizing
over arbitrary centres within one presentation gives the exact
first failure 524,287,870. The same conclusion holds for
[unions of 7,000 rational centres](multiple-pole-centres.md)
under the stated presentation restrictions. For unrestricted lists the BLS scalar
half-rate interval is
$[351391825,524287870]$. A candidate first failure $e$ still requires
a universal upper bound at $n-e+1$ agreements and a simultaneous
over-budget list at $n-e$ agreements. The [two named benchmark fields](full-prize-review.md)
have substantially smaller budgets, so the new safety profiles do not
apply there. Neither the written results nor the kernel-checked components
settle the general challenge.

## An exact calculation inside the interpolation argument

I next tested the guess that the minimum of the two triangular counts
already gives the exact block rank. At $m=13,W=12,t=10,c=3,y=8$ the
bound is 66 but elimination gives 64. The missing constraints appear
when one reads the two projections in the other order. The kernel
of the output projection is indexed by a narrow band of integer points.
Taking low source coefficients there gives ordinary evaluation of
low-weight polynomials on that band. This identifies the exact local
problem, and bounding its dimension by cutting the band into parallel
planes [improves the safety certificates again](taylor-hilbert-lists.md).
This gave the intermediate half-rate safety bound of 344,944,763 errors.

A different obstruction arose at these profiles. At rate $1/16$ on BLS and $1/4$
for the larger budget, reducing the rank further at the same support
cannot buy the next error because the separant charge is already binding.
The next question is how to count **simultaneous** solutions to several
interpolation equations, or how to bound the degree of the solution set
after removing components on which all the equations are singular.

## Counting the singular locus separately

The first useful extra equation was already available. On a later
separant stage the **original** irreducible equation still vanishes.
Their intersection costs one fewer Taylor cut. The other saving comes
from assigning different weights to successive derivatives. The
[weighted proof](weighted-separant-lists.md) works with the ordinary
order-three rank estimate, so its conclusion does not depend on the
two refinements of that estimate. Its eight numerical profiles all
fail the earlier charge test. These profiles are a step toward the
first-failure table above.

The main unresolved issue is the scale of the bound. Even allowing
a single regular stage, the current power-map argument pays a factor
of order $k^r$ at derivative order $r$ for fixed positive agreement
slack and fixed jet degree. Raising the order quickly becomes too
expensive at the sponsor budgets. A proof using many equations would
need to control their common components, including the possibility
that every equation contains the same irreducible hypersurface.

## What several equations can actually force

The first hypothesis was that a sufficiently large surplus would
produce two coprime equations. A [sixteen-site kernel](kernel-common-factor.md)
disproves the simplest form of this idea. Two independent equations
can share a factor in the last variable even with the full support.
A second example on 32 sites over the BLS scalar field has a qualifying
polynomial lying on the common factor. Thus counting the dimension
of the space of equations over $F(X)$
cannot by itself show that a second equation reduces dimension.

My next hypothesis was that it would suffice to force a repeated
factor. The [last partial](repeated-derivative-lists.md) imposes an
especially cheap extra test. Combining it with the [longer Taylor
chart](extended-taylor-chart.md) improves the half-rate safety bound
to 347,307,472 errors. At that point the singular solutions still
cost too much as the interpolation multiplicity grows. A test of the
claim that their term alone must exceed the budget failed at the two
lower rates on the first large profiles. The sum of regular and
singular charges was the relevant obstruction.

The useful surprise was that *all* partials, including the ones in the
value variable, can be had at the same cost. The apparent loss of many
orders on differentiating in that variable is compensated by earlier
identities on the very same polynomial. They can be ordered by the sum
of the differentiated slot indices. This gives high multiplicity in
the full space of jets. Taking [Frobenius coefficients](frobenius-jet-lists.md)
then gives a much smaller equation. Its singular part can be counted
directly. The [revised rank estimate](hilbert-slices.md) computes the
cost of the very large interpolation problems that this makes possible.
The next two improvements use Taylor prefixes and two different interpolation orders. Lean checks the passage from contact to
a common compressed equation and the budget arithmetic separately.

At order four the points of large dimension need an equation smaller
still. There are at most two transverse variables there, so one can
compress in just two directions. This suggests using the original
equation to handle the small components and using the compressed
equations on all the others. For each recurring factor we can repeat
this division of labour after taking out its **actual** multiplicity.
The [codimension-two calculation](codimension-two-jets.md) shows that
a list exceeding the budget at 349,771,139 half-rate errors must put
words on factors whose thirtieth powers divide every interpolation
equation. The product of the distinct exceptional factors has total
degree at most 103 and derivative weight at most 53. The three lower
rates give corresponding multiplicities 32, 39 and 37.

This is the remaining case in that argument. Even a single such factor
could contain too many regular solutions for the current estimate. A
further proof must use the high contact at the received points, a sharper
count for the solutions of an individual differential equation, or a
different argument. After that, the distance to the constructed failures
would still need to be closed.

## Can repeated factors actually occur at large multiplicity?

At quarter rate, the received word $x^{n/2}$ gives a [production example](kernel-common-factor.md#the-entire-kernel-can-share-a-high-power).
In the order-one subspace a common factor occurs to at least power
17,145. In the larger third-order support with $h=185$, all compressed
equations still vanish on the same surface to order at least nine.
The actual list is exactly the two constants $1,-1$. This refutes the
idea that the compression automatically leaves a set of dimension at
most one. It also illustrates why counting the whole common zero set
can greatly overestimate a list of polynomial solutions.

## A shorter incidence argument

The old incidence calculation allowed a worst-case family with many
fixed agreements while still charging for all $k$ coefficients.
When $a$ evaluations are fixed we need just the **first** $k-a$ Taylor
coefficients. The change cancels the loss for concentrating agreements.
[The new estimate](pinned-incidence.md) improves the four safety counts
by 171,291, 163,017, 110,039 and 63,979 errors. In particular the
half-rate safety count passes 348 million. The combination below improves these counts again.

The same saving makes it possible to use an actual hit as the Taylor
centre in a second argument. At order four, where the last partial
does not vanish locally, this leaves just three dimensions. A similar
calculation works after dividing out one common zero. Consequently an
over-budget list at the four test radii must have [at least $10^{34}$
members](exceptional-hits.md) on factors regular on the polynomial
trajectory but with last partial vanishing at over 99.99% of their
hits. Quadratic factors alone cannot account for these members.
The fourth-order case still needs a bound at singular sites. Neither
the common-surface example nor the singular-site reduction provides
the pair of adjacent thresholds needed for the challenge.

## The degrees of the two equations play different roles

The first response to the exceptional-factor problem was to try to
replace one copy of the factor by something cheaper with the same
contact. For a [large class of leading coefficients](polynomial-flow-lists.md)
this works. It uses the fact that all interpolants share the factor.
At a word where the whole problem has only two solutions, even a very
large common multiplicity is possible, so some restriction on the
shape of the factor really is needed for this argument.

A different route gave the first cross-order bounds. A third-order
equation is always coprime to an irreducible factor involving the
fourth variable. The [combined calculation](cross-order-lists.md)
uses an equation much too large for the single-equation list count.
It enters the estimate only to the first power. The regular Taylor
recurrence uses the small fourth-order factor instead. This removes
the repeated-factor exception at the new safe counts, gaining another
270,974, 334,020, 298,114 and 236,153 errors respectively.

The very next error exhausts the third-order rank estimate on all four
supports. A [local rank saving](contact-relations.md) applies when
individual factors constrain the first four Taylor coefficients after
the received symbol. It leaves a precise obstruction. At half rate
an over-budget list at 348,314,200 errors would force a factor of
multiplicity at least 47 whose leading contact form depends on the
fifth coefficient at all but at most 4,848 sites. Its contact is
at least five on all but at most 511 sites. More than $10^{36}$
words each require such a factor, potentially different ones.
This was the obstruction before the following calculation.

## Cancelling unknown ranks

I tested two local explanations for the missing equation. One was that
ordinary third-order interpolation still paid for too many independent
tests. [Removing middle planes](band-rank.md) improves the estimate.
Even exact local ranks in that class of supports face a
[quantitative limit](band-rank-barrier.md). The second explanation was
that an extra power of the fourth derivative would help. The
[two-slice calculation](replacement-powers.md) leaves one factor,
linear in the last derivative. Its coefficient can still depend on all
the earlier ones.

The more useful observation was that finding one equation **outside**
the known multiples is enough. The earlier first-order proof could
subtract two exact ranks. At fourth order we have upper bounds on
both. To get a valid subtraction, make the rank of the multiples
exactly the unknown rank needed in the next problem. If every problem
fails, summing their dimension inequalities cancels these unknowns.
[A chain of quotients](telescoping-quotient.md) implements this idea.
Its first numerical test exposed a second problem. For a linear last
slot the next coefficient can already have a cubic denominator. In
precisely the case where the denominator argument breaks, differentiating
at a pole makes its order strictly increase. This guarantees a proper
equation from the first Taylor coefficient that must vanish by the
degree bound. The two cases gave the first quotient bounds.

The new numerical tests fail one error later. They still use a single
set of caps and a worst-case bound on the contact loss. A possible
next step is to exploit the actual numerator and denominator of a
surviving rational equation. For example a moving pole involves much
more than the first derivative of its denominator. One needs a count
of simultaneous trajectories or further independent equations to
benefit from that information.

There is also a limit to increasing the Taylor order alone.
The [binomial minor test](band-rank-orders.md) excludes every order
through 40 for the specified exact-rank interpolation test at the
last error count before the known half-rate witnesses. It makes no
prediction about feasibility at order 41. A separate
[entropy obstruction](entropy-jets.md) now treats all undiscounted
orders through $D$, including finite widths. The
[discounted test](discounted-jets.md) succeeds at very high order,
leaving the number of solutions uncontrolled.

## A different way to identify locators

At quarter rate a signed power map can fix three values at once.
Modulo $Y^3-1$, inversion is squaring. This suggests moving a factor
down the tree under **negative** doubling. The product of both child
factors equals the parent factor up to a monomial unit. A single phase
keeps track of those units and of the value at zero. Thus we can divide
a difference of locators by $Y(Y^3-1)$, including over fields without
primitive cubic roots. The [cubic construction](new-quotient.md)
gives $2^{21}$ more agreements than the former quarter-rate example.
Simply increasing the exponent of the power map has a
[counting obstruction](new-quotient-limits.md). This leaves open both
other divisors and ways of combining paths with different counts.

## After the cubic lift

All the internal indices are even, so using half as many phases
suffices. At smaller quotients this gives five new
[named-field ceilings](new-quotient.md#the-two-named-prime-fields).
A [character calculation](cubic-inverse.md) rules out combining
different equal-size path vectors in characteristic zero. The same
claim fails already over the field of seventeen elements. For the
lower two rates even substantial pooling would fall short by
[Hölder's inequality on the tree](new-quotient-limits.md#a-bound-on-unions-of-prescribed-path-vectors).

On the upper-bound side the useful new restriction comes from
looking at all the solutions together. High local contact at a
missed site can still cost an actual zero of the leading coefficient.
The [hit frequency proof](hit-miss-contact.md) forces many solutions
to pay for those zeros by bounding the overlap of their agreement sets.

## When a pair determines most of the received word

The first seven-word list at quarter rate on sixteen sites made
seven look plausible as the maximum at seven agreements. Fixing those
particular centre values actually proves very little about the maximum.
We should choose a pair with three shared hits, since the difference
of the two messages is forced up to scale. We can subtract one and
rescale all messages without losing even one hit. Eleven values are
then fixed. A triangle of such pairs forces two split differences of
the next word. Their common scale can be recovered from any one
noncommon root, unless the differences are proportional.

The search refuted the proposed maximum. The triple of exponents
$0,1,8$ led to [eight words](seven-cubic-agreements.md). They admit
short formulas in every admissible field, and give the first failing
count in [Lean for four more budgets](../../../ArkLib/Research/ProximityGap/Frontier/CubicFourToSeven.lean).
For an upper bound there was a real obstacle to the triangle argument.
Nine abstract supports can have no edge in three triangles. A
[graph check](cubic-graphs.md) shows that, if all choices of hits
avoid that case, the actual sets must have size exactly seven. Some
edge then sits in two triangles whose four words have no common
hit. The two configurations suffice to test every potential nine-word
counterexample in large characteristic.

At six hits the same strategy loses too many sites. A different way
to use the split difference is to first shorten on one hit and then
fix one of the remaining quadratics. The neighbors sharing two hits
use three residual values with a common ratio. When there are many
such neighbors, the edges of their triangles give a dense multigraph.
If we delete sites in an order preserving connectivity, then we can
put them back without making a field-size guess at any step. This
motivates the [quadratic neighbor test](quadratic-neighbors.md).
That calculation gives a six-hit upper bound of 50. Working on
[the original sixteen sites](cubic-neighbors.md) gives the stronger
bounds $21\le L(6)\le43$ in characteristic zero or above $2^{124}$.
Thus the unresolved quarter-rate budgets here are 21 through 42.

At dimension two there is a simpler exact answer at five hits.
The lines $a+X/a$ and $b+X/b$ meet at $X=ab$. Six powers of a
primitive sixteenth root give fourteen distinct products of pairs.
At the repeated product one can keep one pair together and give
the other two lines separate sites. All six lines then have five
hits. Seven would require at least 22 overlapping pairs by the
integer second moment, more than the 21 pairs available.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ShortListExtension.lean)
checks this construction. [Ten lines at four agreements](disjoint-lines.md)
complete the list profile at dimension two in characteristic zero or
above $2^{77}$. In particular budgets ten through 34 have first
failure at thirteen errors. Independently of the characteristic,
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/TenSmoothLines.lean)
verifies the ten-line lower bound, hence first failure at twelve
errors for budgets six through nine at every positive width. The
first failure is eleven errors for budgets three through five.

## Production length

The rank calculation at production length can lose equations even
when no algebraic dependence has been found. An evaluation plane with
too few points necessarily wastes some of the available monomials.
Grouping it with a densely populated plane can conceal the loss.
[Subdividing the surviving planes](plane-margin.md) saves enough rank
for one, one, seven and nine further errors. The inequalities leave
a wide gap to the production counterexamples. A sharper version of
this calculation alone would still have to explain how the actual
worst lists arise.


## The limit of local counting

The hypothetical exact rank from the cheaper of the two plane
estimates also fails. On a band with 22 points, one more dependence
reduces the rank to 21. The successful replacement builds integer
pivots that work at every weight cutoff. [Compression](taylor-compression.md)
and [a six-variable sum](brion-bands.md) give an exact answer for
the enlarged local space. The [production check](compressed-contact.md)
uses all eight such counts. Further progress on the same fixed
supports needs information lost in passing to the enlarged space,
dependencies across sites, or stronger global incidence estimates.
