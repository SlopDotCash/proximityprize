# What the December 12 preprints suggest for list decoding

The [release history](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#december-12-2026)
lists twelve manuscripts. I used that revision for the comparison.
The list arguments here are independent of the validity of the
manuscripts' main claims.

## Where to count the conditions

The useful part of [*The abc conjecture*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
for this problem is the way simultaneous conditions are imposed
before taking dimensions. In [Section 3](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L1039-L1188)
one needs divisibility to survive several substitutions. For a
Reed–Solomon list there is a similar loss if two constraints on
one set of hits are optimized on different sets. Keeping the same
site order for both gave the [joint comparison](simultaneous-half.md).
We can apply the idea again to the initial and terminal local
dimensions at a site. Using their common contact in both ranks
[removes the entire degree-ten case](priced-half.md).

There is a second use. The list interpolation space has two
budgets, total degree and derivative weight. Randomizing the second
budget gives a product whose logarithmic derivative measures the
global degree saved. This gives the [entropy coefficient](entropy-jets.md)
and the [change when derivatives are discounted](discounted-jets.md).
It also suggests a test of whether that coefficient can be improved.
A universal comparison of rational ranks must work over
an auxiliary small field. There a single received word can realize
many prescribed jets at an extra point. A nonzero interpolant would
then have too many roots counted with multiplicity. This determines
the leading term for the specified dimension test.

It is important to distinguish an equation from a bound on its
solutions. At half rate the discounted calculation reaches the
agreement just above the BLS example, but it uses over half a
billion derivative slots. Even a single linear differential equation
can leave many polynomial solutions when its order is this large.
For instance $f^{[s]}=0$ contains all polynomials of degree below $s$.
Any successful use of the large equation must exploit extra features
of its coefficients, its contact at the received word or other
equations in the same space.

## Where to retain a shared label

The [shared tensor label](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L601-L616)
suggests treating a message and its complementary locator as two
ways of recovering the same index. On the grid this yields a
[binomial rank bound with equality examples](shared-locator-rank.md).
Applying it on [overlapping sublists](overlapping-sublists.md)
raises the necessary sum of affine dimensions to 132 at the first
agreement count above the BLS half-rate construction.
There is also a simultaneous version of the divisibility idea.
Keep the same label in every factor of a tensor. The received
word then forces [vanishing on all the diagonals](locator-product-rank.md)
after passing to the next degree. The [secant argument](secant-rank.md)
uses independent evaluation points to count those tensors and
raises the required dimension to 133. For the local polynomial
calculation, retaining both parameter degrees gives a
[rectangular determinant](jet-rectangle.md) whose polarizations
control every direction.

For products at conjugate anchors, a single occupied site recovers
a whole multiset. The [multiplicity comparison](shared-product-packets.md)
and [cubic expansion](anchor-triples.md) keep track of how many
distinct places are used, a question also raised by the
[truncated counting functions in the Vojta manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf).
[Mixed moments](mixed-anchor-moments.md) give almost the full
unordered-pair count at half rate. To derive a contradiction one
would still need an upper bound on the number of possible labels
for the same centre.

On the construction side, transport by an odd change of generator
preserves more information when the complete phase is kept.
[Sorting within that phase](named-pole-transport.md) and
[reserving positions at two fibres](named-two-fibres.md) give
one-centre examples on the two smaller named fields.

## Where the transfer stops

Three issues prevent a direct application of the arithmetic results.

* An integer radical bound does not bound the number of polynomials
  reducing to a prescribed set of values at one prime. Lifting a
  modular equality to integers introduces unknown multiples of that
  prime. Even incidence patterns on roots of unity can change on
  reduction, as in [the puncture examples](finite-field-punctures.md).
* The other seven manuscripts in the transcendence group concern
  adelic comparison, periods and monodromy, Schanuel, Mumford–Tate,
  odd zeta values, Leopoldt and Gross–Kuz’min, and $p$-adic Schanuel.
  A dimension or height comparison over many places needs control
  of the chosen representatives at those places. The list data
  specify only the one residue field. The residue-field passage
  in [the abc text](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L3727-L3743)
  does not supply the required uniform estimate for tensors chosen
  after fixing the sponsor prime.
* The [effective Zilber–Pink manuscript](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026)
  studies special intersections in a complex ambient variety.
  An effective lift preserving the finite-field incidence constraints
  is missing here too. Prime-distribution estimates from the
  [Dedekind zeta manuscript](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026)
  could help choose test fields. They would still leave the
  prescribed prime and adversarial received word untreated.

The immediate target is the dimension of the image on the actual
residual trajectories of messages hitting a site. These trajectories
share the same messages across sites. A proof using that dependence
could go beyond the independent sum of local ranks. It would need to
retain enough divisibility after removing a common factor, since
[division can consume the available multiplicity](contact-division.md).

## What changed after the first comparisons

The divisibility question led to two different tests. In the
[Hermite determinant](hermite-trajectory-rank.md), one can pay for
the contact conditions on the source and recover part of the cost
from divisibility in the image. [Counting the degrees of the
resulting equations](hermite-layers.md) then gives restrictions
on the common factors at the same time as the coefficient bound.
For the [signed quotient](tilted-sixteenth.md#a-polynomial-lift-with-the-same-margin)
the same accounting has a direct description. Enlarging the allowed
coefficient degrees costs extra equations on independent trajectory
rows. The cost cancels the extra freedom after quotienting by the
known multiples. This explains why the signed test works even with
negative widths in the formal count.

There are limits to what this analogy buys. A [finite list of
polynomials](hermite-hilbert-obstruction.md) can imitate all the
required rank inequalities without the required hits. And even on
the actual dyadic sponsor grid, [moving secants](moving-secants.md)
exclude every simultaneous equation of the prescribed degree at
certain low orders. These arguments use only the field, polynomial
identities and the indicated dimension or counting estimates.
They require no number-theoretic conjecture from the release.

## A simultaneous test on a fixed received word

There is a further way to keep the divisibility information. At each
degree cutoff, retain the whole space of equations with free contact.
An irreducible factor can survive every cofactor test only by dividing
all of them to increasing powers. Taking their product before counting
the dimensions gives a [simultaneous bound](critical-product.md)
on its degree, weight and height. For the projection to one fewer
variable the useful quantity is the order remaining **after** the
derivative that removes a common factor. It survives a
[resultant at a singular point](compressed-eliminant.md) and lets
one lower the projection degrees. At 722 million half-rate agreements,
[the count](eliminant-population.md) puts the lower-order alternative
and other exceptions below 5% of the minimum list budget. The regular
solutions off that equation remain the unresolved part of this test.

## Comparing the two multiplicities

At the same hit count, [blocking the degree filtration](residual-synthesis.md#unequal-powers-in-the-same-space)
lets us keep different multiplicities at two factors. Each block
pays for both factors in the same monomial count. Even after paying
for one unshifted block, this forces the lighter factor to have high
contact on every choice of hits. The remaining list must concentrate
on one irreducible equation. At [722,500,000 hits](combined-7225.md)
a new degree test on that equation suffices to finish the population
bound. Neither the block argument nor the numerical comparisons use
the arithmetic conclusions of the preprints.

## One denominator for four observables

For one trajectory, use the same marked sites when forming four
expressions in the linearized differential equation. After the
locator cancellation all four have denominator dividing the cube
of a single polynomial of degree at most $U$. The row operations
for that denominator work across all four Taylor blocks at once.
The [four-block calculation](four-observables.md) reduces the
ratio of degree to vanishing order from $8U+2$ to $15U/2+4$
for the stated determinant, provided it is nonzero on the equation.
[Lean checks the recurrence step](../../../ArkLib/Research/ProximityGap/Frontier/BlockHankel.lean).
The proof of nonvanishing applies to specific classes.

The [722,350,000-agreement proof](combined-722350.md) uses a
different simultaneous comparison. A large grade restricts the
degree still available for the coefficients of a fixed equation.
Keeping that restriction all the way to the local contact estimate
settles two exceptional patterns. It avoids any nonvanishing
hypothesis on the four-block determinant.
