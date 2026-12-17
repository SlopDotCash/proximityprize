# Proximity Prize research progress


**2026-12-17 · Target D05 (the coset dichotomy for the subspace-design minor on
mu_n) is refuted.** [D05-coset-dichotomy-refuted](d05-coset-dichotomy-refuted.md)
instantiates the in-tree over-budget list construction (all `(k+1)`-subsets of
`mu_n` sharing `e_1`) exactly on `mu_n` and verifies end to end — building the
received word and codewords and checking agreement — that the largest
beyond-Johnson closed-ball list has non-coset agreement sets, robustly across a
prime sweep to saturation (`n=16`: `L` stabilises at 35 >> 16, all 35 agreement
sets non-coset, up to `p = 61441`; `n=32,64`: `L = 574, 504`, all non-coset).
This refutes D05(ii) literally; the rectangle `n`-core (`RectNCore`) is nonempty
for every such list yet does not imply coset agreement sets, so D05(ii)'s claimed
equivalence is false; and the lists are `L >> n` and super-polynomial, beyond any
single `n x n` GM-MDS / `n`-core shape, so D05(i) fails too. The regular-stage list
question is not a coset dichotomy on a minor but the open bound on the `F_p`
codeword list itself (`SubJohnsonListBound`'s `L`), which the `n`-core enumeration
does not control. Probe `scripts/probes/regular_stage/d05_coset_dichotomy.py`
(`--cases`, PASS).

**2026-12-17 · Eleven more exact smooth budgets at length 32.**
[Four projections, a dual configuration and parity](affine-direction-prices.md)
lower the five-agreement plane bound from 642 to **631**. At dimension
two, budgets 631–1,127 have first MCA failure at **28** errors and first
list failure at **31** on every smooth coset at every positive width.
Two exact replays agree on all 4,186,495 profiles. Lean verifies the
point prices, the final equality contradiction given the geometry, and
failure and list bounds at a prime of budget 631. The full upper bound
uses the written projection argument.

**2026-12-17 · Exact dimension of grouped basis products.**
[The ideal description and recurrence](pp26-matroidrank.md) handle arbitrary
multiplier order, including overlapping rank losses on small sets. The
proof gives a corrected contraction rule and keeps higher-dimensional
intersections when point conditions alone give a false count. Exact
finite-field calculations cover 2,922 configurations and 695 independent
ideal checks. The application at dimension sum 133 is a historical
benchmark. The general formula is a written proof.

**2026-12-17 · Accidental split pencils at the production shape reach p = 9697 on 32 sites.**
[A characteristic-0 norm test lists every accident prime at once](split-pencil-accident-census.md).
On $\mu_{16}$ the largest primes with an accidental three-full-fibre pencil are 449, 337 and 17
for degrees 3, 4, 5, over all primes. On $\mu_{32}$ at degree $6=n/4-2$, a reflection exchanging
two fibres gives an accident at $p=9697$, against the previous 1153, so "$p>n^C$ implies the
characteristic-zero classification" fails at the production shape for every $C\le2.65$. The tail
comes from strata with about half the conditions. Exact computations and a short written lemma;
no transfer statement and no endpoint moves.

**2026-12-17 · The binary Paley test for four-head lists is a random filter.**
The quadratic-character test for punctured four-head lists is a
2-descent with the Paley matrix as its Rédei matrix. [Solving the marked
systems over $\mathbf F_2$](paley-four-fiber-descent.md) on 64,200 markings at
$n=32,64,128,256$ gives balanced solutions at 0.76 to 1.21 times the rate
of uniform colourings. About $2^{138}$ survivors are then expected at the
P1 half-rate successor, so no binary rank statement decides that cell.
The quartic test removed every sampled survivor. At $n=16$ it accepts
exactly the genuine lists. These are computations; the cell stays open.

**2026-12-17 · Full Lean proof of two first-failure intervals at length 32.**
For dimension two, [full planes and ordered incidences](affine-full-plane-kernel.md)
give first MCA failure **28** for budgets 705–1,127 on every smooth coset
and **29** for budgets 1,419–4,959 on every injective grid. First list
failure is **31** on both intervals. Lean proves the statements at every
positive width, including failure at equality, and certifies example
primes with the lower budgets. This formalizes existing numerical bounds.
The sharper written bounds outside these intervals still need the
corresponding geometric proofs in Lean.

**2026-12-17 · Pinned agreements now count all polynomial solutions.**
[The regular count and recursive application](local-pinned-jet-cuts.md#regular-solutions-over-any-field)
are verified in Lean over arbitrary fields under explicit binomial and
characteristic guards. Shortening the Taylor prefix on each retained
family replaces the incidence product by the density factor $n/A$
per dimension. Factoring each successive resultant extends the count
to singular solutions and supported interleaved list certificates.

**2026-12-17 · Degree nine closes a new quarter-rate interval.**
[Pricing the ninth degree separately](quarter-ninth-band.md) adds
**12,650** safe MCA errors to the weighted contact result, for a
written first-failure floor of **588,131,623**. The proof retains all
injective grids and all positive widths over primes at least the BLS
scalar prime. Lean checks the order and budget implications, and two
exact arithmetic runs agree on the 64,360 reservation profiles.

**2026-12-17 · Lower-rate list counts beyond the source tables.**
[Exact counts at unrestricted degree and weight](unrestricted-resultant-floors.md)
raise the Lean list first-failure bounds to **755,903,577** at rate
one eighth and **862,312,162** at one sixteenth, gains of **846,634**
and **1,278,050** errors. The proofs include every positive width and
every smooth domain at length $2^{30}$ over primes from the BLS scalar
prime to $2^{256}$ exclusive. A separate sharper singular-resultant
bound is proved for an irreducible equation.

**2026-12-17 · Gabizon ePrint 2026/2048 read in full; it moves no list floor.**
[Body read via the Wayback PDF](../kb/gabizon-2048-body-read-2026-12-17.md) (eprint.iacr.org is Cloudflare-walled). The note's beyond-Johnson list bound holds only for agreement `α` in `(α*(ρ), √ρ)`, where `α*` is the larger root of `α²/ρ − 1 + 3(1−α)²/(4(2−ρ)) = 0`. Its best radii `1−α*` = 0.3101 / 0.5312 / 0.6809 / 0.7816 sit **below** every `SponsorRegimeBracketV3.blsListFloor` radius (0.3207 / 0.5500 / 0.7016 / 0.8009), so it moves no list lower end; the characteristic threshold `max{d(ρ), k}` is sub-`2^256` but is not the binding constraint. [C] `scripts/probes/s14_gabizon_2048_compare.py --self-test`.

**2026-12-17 · Another 4,000 safe errors at rate one sixteenth.**
[Moving the direct degree-twenty calculation through height 459](quadratic-contact-rebates.md#complete-sixteenth-rate-instance)
and adjusting six source heights raises the written first-failure floor
to **860,045,825** for all injective grids at length $2^{30}$ over primes
at least the BLS scalar prime, with any positive finite width. Two runs
agree on the maximum bill over 801,151 shapes and on all 119 signed
intervals. Lean checks the budget conversion and the contact arithmetic
for general highest-jet degree. The geometric argument remains written.

**2026-12-17 · Shorter tests on finite families.**
[Local incidence and pinned Taylor cuts](local-pinned-jet-cuts.md)
allow the equations to change at each step of the dimension induction.
Lean verifies the incidence inequality and constructs the tests from
the common agreements of regular polynomial solutions. Each step
costs at most $ckn/A$ per dimension, with $c=\max(1,2(\nu-1))$ for jet
degree bound $\nu$. No new numerical threshold is claimed by these
lemmas alone.

**2026-12-17 · Quarter-rate MCA by weighted contact.**
[Two discriminant estimates](quarter-contact-discriminant.md) force a
rational graph through enough sites to lower their interpolation order.
The written first-failure floor is now **588,118,973**, up **15,911**,
on all injective grids at length $2^{30}$ over primes at least the BLS
scalar prime. Lean proves the integer contact estimates. The exact
replay includes the identity labels and both cases of the joint degree.

**2026-12-17 · Characteristic-0 answer-table model and a literature sweep.**
[The characteristic-0 table](characteristic-0-answer-table.md) assigns every
open benchmark cell a conjectured complex first-failing count (the window upper
endpoint, the best characteristic-free attack) and states the single statement
that would prove the finite-field value matches it. The lower-end configurations
are excluded over the complex numbers by the dyadic three-fibre classification
(odd part above nine) and the agreement-k+1 inverse theorem; complex optimality
at production length is not proved, so the table is a model. A
[literature sweep](../../kb/lit-digest-2026-12-17-window.md) since 2026-11-27
finds no result that moves a smooth-coset endpoint and records that multiple
out-of-domain samples make list decodability, not mutual correlated agreement,
the operative quantity for the protocols. The script
`scripts/probes/s14_char0_answer_table.py` reproduces the table.

**2026-12-17 · Short vectors at generalized Fermat primes.**
[A carry argument in base g](digit-rigidity-generalized-fermat.md) shows
that a nonzero product of $z$ factors $X^u-g$ in $\mathbb Z[X]/(X^m+1)$
has a coefficient of size at least $z+1$ for $g=2$ and
$((g-1)^{z+1}-1)/(g-2)$ for $g\ge 3$. At a prime $p=g^{n/2}+1$ this
settles the maximum-norm question of Step B with one conjugate prime
for $g\ge 3$ and two for $g=2$, where the norm bound needs about
$\log(2n)/(2\log g)$. Exact counts at $p=257$, $1297$ and $65537$ agree.
Every such prime exceeds $2^{n/2}$, so this is a model and moves no
endpoint. A dual certificate is stated for a general prime.

**2026-12-17 · A second contact bound adds 11,673 safe errors at rate one sixteenth.**
[Quadratic leading coefficients and separants](quadratic-contact-rebates.md)
give first MCA failure at least **860,041,825** on every injective grid
of length $2^{30}$ over primes at least the BLS scalar prime, for all
positive finite widths. Two exact replays checked 119 signed intervals,
all 16 uniform sources and 801,151 singleton shapes. The proof pays
for a vanishing leading coefficient separately. Lean checks the budget
algebra. The geometric argument is written.

**2026-12-17 · Below the norm band, list rigidity for structured centres is governed by the first-moment bound, not AM-GM.**
[The rigidity threshold below the norm band is the first-moment (counting) bound](norm-band-first-moment.md).
For the Step-B ideal `a_r = prod_{odd j<=r}(p, zeta - g^j)` of `Z[zeta_n]`, the least `r` with no
nonzero `{-W,..,W}` element is certified (exact lattice enumeration, cross-checked by brute force)
to sit at the first-moment line `z* = round(m log2(2W+1)/log2 p)`, not at the AM-GM norm band
`z_amgm = m log2(W^2 m)/(2 log2 p)`. In `T = (z*/m) log2 p`: mean `T* = 1.62` for `W=1`
(target `log2 3`), `2.39` for `W=2` (target `log2 5`), flat in `m` across `m in {8,16,32}` while
`T_AMGM = (log2 m)/2 + log2 W` grows; `|z* - z_fm| <= 1` in all 384 cases. The negacyclic BCH
weight floor (min distance `z+1`) is proved and verified but does not beat AM-GM for existence.
So the current proved band `r/n > log2(2n)/(2 log2 p)` is loose by ~(log2 m)/2 in the exponent;
the conjectured true threshold `r/n > log2(2W+1)/log2 p` is tight (vectors exist below it) and the
sponsor attack threshold `r/n = 2/256` lies essentially at it. Not a proof at production length.
Probes: `scripts/probes/probe_norm_band_svp.py`, `probe_norm_band_bruteforce.py`, data `norm_band_sweep.tsv`.


**2026-12-17 · Linear-size-field RS list bounds do not reach the prize subgroup.**
[Arc folding, subspace designs and Yuan-Zhu over mu_n](arc-folding-subgroup.md).
The near-capacity `O(1/eps)` list results (Yuan-Zhu 2612.20746, AGG26b,
Guruswami-Wang folded RS) all rest on a root-equidistribution step
`sum_i min{r, ord_{x_i} F} <= nD/p + o(n)` for the subspace-design minor,
proved by spreading roots over the orbit of a primitive ratio. For `E = mu_n`
(single coset, ratio of order exactly `n`) the dilation hypothesis fails
(`|mu_n*S| = 30n`, not `<= 2n`) and the root bound is violated by the factor
`p/n`, since every root of a divisor of `X^n-1` lies in `mu_n`. No arc-folding
hybrid beats order three: its advantage is on arc-aligned errors, the binding
attacks are coset-aligned (J6). Exact probe `arc_equidistribution.py` (PASS).
The surviving route is a coset dichotomy for the minor (Target D05). [C/P]

**2026-12-17 · Two list bounds by recursive elimination.**
[The three-step certificates](recursive-resultants.md#production-certificates)
raise the Lean list first-failure lower bounds to **346,562,532** at half
rate and **593,416,493** at quarter rate. These gains of **5,028** and
**39,482** errors use the full 128-bit budget. The proofs apply to every
injective length-$2^{30}$ grid over primes at least the BLS scalar prime.
Both supports exceed the same budget with the previous single elimination.

**2026-12-17 · What the Paley lane can deliver for the prize.**
[No proved chain runs from a Paley estimate to a prize bound](paley-prize-bridge.md).
Every Paley link to Reed–Solomon codes goes from a list bound to Paley,
uses another code, or works at $k+1$ or $k+2$ agreements. At primes
$2^{254}\le q<2^{256}$ every list floor has $r/n\ge0.1366$, inside the
norm-descent band, so its rational-centre lists are the
characteristic-zero ones. There the list is a fibre count with additive
phases only, and Parseval makes any coefficient bound vacuous by over
$10^8$ bits. These are written arguments with a probe. No interval moves.

**2026-12-17 · The five-agreement cap drops from 662 to 642.**
[Charging intersections of three- and four-site lines](mixed-line-pair-prices.md)
settles twenty more dimension-two budgets, **642–661**. On every smooth
32-site coset and every positive finite width, the first MCA and list
failures are 28 and 31 errors respectively. The geometric proof is
written. Two exact replays covered 4,186,495 local profiles and all
96 point profiles. Lean checks the summation and component arithmetic.

**2026-12-17 · Recursive elimination down to polynomial roots.**
[The recursive list theorem](recursive-resultants.md) now handles every
derivative order in Lean. Each resultant is factored again, so its
singular part can be counted one order lower until the ordinary root
bound applies. The proof charges the actual degree of each factor and
tracks the larger characteristic requirement. It applies to supported
interpolation certificates at every finite interleaving width.

**2026-12-17 · Ten more exact budgets on 32 sites.**
[Charging line pencils by their pair partitions](affine-flat-pair-prices.md)
bounds the number of five-hit bad labels by **662** at dimension two
in characteristic different from three. For budgets **662–671** on
every smooth 32-site coset and every positive width, MCA first fails
at 28 errors and lists at 31. The proof uses a written configuration
argument, an 82,347-profile replay and Lean for the final integer steps.

**2026-12-17 · One fold of the 2-power tower for pulled-back lines.**
[The fold note](tower-one-fold-conjugate-collinearity.md) writes the exact
one-fold recursion through the norm form and shows that any invariant built
from constant folds is blind to the list on the cover. Lean proves the reverse
even-direction collapse in the unique band and the algebraic core of a wider
band: three excess scalars of a pulled-back line have explaining polynomials
collinear up to conjugation when $8\kappa + 3j \le h + 6$. The band is wider than
unique decoding only below rate 1/8 and stays above Johnson. No prize cell changes.

**2026-12-17 · The cascade summation is sharp for integral counts.**
The [source review and sharpness proof](surveys/2026-12-17-source-transfers.md)
tracks twenty repositories and three papers. Lean proves the exact
maximum over nested integer removal counts for any number of rounds.
In all 84,322 distinct eighth-rate reservations, the first round
dominates every unit price by more than a factor of two. This
isolates the cost that must change within that relaxation.

**2026-12-17 · Quarter-rate MCA with the last factor retained.**
[Reserving the final factor in all three rounds](quarter-fourth-reserved.md)
adds **57** safe errors to the fourth-power argument and raises the
written first-failure lower bound to **588,103,062** for primes at
least the BLS scalar prime. Lean proves the [allocation optimum](quarter-mca-reserved.md).
Independent arithmetic checks cover all 64,360 profiles, including the
boundary at height 171. The geometric argument remains written.

**2026-12-17 · The three readings of the sponsor's threshold are one integer.**
[The contract note](sponsor-contract-final-statements.md) states the
proposition a complete solution must prove, with each quantifier traced
to the sponsor's wording as re-read on 2026-12-17. Lean proves that the
supremum of the safe radii is the first failing count divided by the
length, that it is not attained, and that the last safe grid point is one
step below. The attained-maximum predicates carry only safety at radius
zero. No threshold is determined.

**2026-12-17 · Cyclic spans on larger dyadic grids.**
[Coefficient transfer at the two named primes](pp26-lift.md) holds for
all quartic supports on 32,768 roots and quintic supports on 2,048 roots.
Four exact runs covered 3,928,573,952 prefixes. After power substitution,
three disjoint translates of such a quintic support cannot be fibres
of a production pencil. This applies to the specified translates only.

**2026-12-17 · Site-cost rows of the half-rate secondary step in Lean.**
[`HalfListOrderRows`](../../../ArkLib/Research/ProximityGap/Frontier/HalfListOrderRows.lean)
proves the basic rows of input (b) of the [half-rate kernel-floor map](half-list-kernel-floors.md).
An irreducible first-order equation of positive derivative degree has
contact order at most its degree in the function plus its degree in the
derivative at every point. The squared site occupancies of a family of
polynomials of degree at most $w$ sum to at most $|G|^2w+|G|n$. Together
with the weighted contact budget these bound the mean contact order of a
factor over the sites. `HeavyGroupBound` remains a hypothesis: the
surplus inequality is not a concave function of the orders, so the mean
does not yet give it. The kernel-checked floors 314,491,700 and
314,491,713 do not move.
[Lane log](swarm-2026-12-16-lean-closure.md)

**2026-12-17 · Cubic fibres on 64 smooth sites.**
[A reciprocal determinant and four finite-field censuses](pp26-secants.md)
show that a degree-three rational map has at most three full fibres
on a coset of the 64th roots in characteristic zero or above $3^{56}$.
Three are attained. For 17 bad labels at 15 errors and dimension 32,
the only remaining locator component degrees in the parameter are
$5$ and $2+3$. The first failing error for budgets 16 and 17 remains
in $\{15,16\}$.

**2026-12-17 · A higher degree at quarter rate.**
[Stabilization of the source count](mixed-resultant-quarter.md) admits
jet degree 360 and raises the Lean list first-failure lower bound by
**256,105** to **593,377,011**. The closed safe radius holds on every
injective grid over primes at least the BLS scalar prime. A separate
[all-order proof](all-order-resultant-counting.md) counts singular
solutions at one lower derivative order and includes the case of an
inactive highest derivative. The mixed elimination lemma allows a second
independent equation when one is available.

**2026-12-17 · Local choices in over-budget line families.**
[Counting triples of labels](affine-site-choices.md) forces more than
two local affine functions on at least **536,870,916** sites at rate
one eighth, for every over-budget family at length $2^{30}$ over
fields at least as large as the BLS scalar field. Lean proves the
uniform bound for operational interleaved RS witnesses. A written
tangent estimate raises the count to **538,956,516** at 321,973,999
agreements. These constrain constructions across all rates and leave
the threshold intervals unchanged.

**2026-12-17 · Third-order recovery and a larger half-rate width comparison.**
[Graded interpolation and a direct stage count](third-graded-bridge.md)
prove full scalar and interleaved list equality through **440,709,899**
errors at half rate, up by **5,050,615**. Every generator preserves its
own error through **344,548,885**. These Lean theorems cover all injective
grids of length $2^{30}$ over primes at least the BLS scalar prime. The
affine-line bound gives 77 bits at BLS. The separate 128-bit argument
at this radius still depends on written geometry.

**2026-12-17 · A common parameter is necessary at combined dimension 134.**
At 549,453,955 half-rate agreements,
[a two-coordinate projection and determinant argument](pp26-fieldrigidity.md)
rules out unequal message and locator ratio fields for every list
above the BLS budget at dimension sum 134. The
[sharper ceiling through 133](combined-133-ceiling.md) provides the
reserve for a large exceptional sublist. The proof works for every
marking and positive width in characteristic zero or above $2^{30}$.
The geometry is written. Lean checks projection and chain inequalities
and numeric bounds. The common-field case at 134 remains open.

**2026-12-17 · Lean proves stronger operational list floors at all four rates.**
[Eliminating the highest derivative on singular solutions](resultant-list-floors.md)
raises the first failing count to at least **346,557,504**, **593,120,906**,
**755,056,943** and **861,034,112** respectively, on every smooth grid
of length $2^{30}$ over primes from BLS to $2^{256}$ exclusive at every
positive width. The safety proofs also cover arbitrary injective grids.
The formal gains are 1,548,712, 1,829,137, 1,063,007 and 272,259 errors.
Each upper endpoint and the exact threshold question remain unchanged.

**2026-12-17 · Quarter-rate MCA gains 4,382 safe errors.**
[Two contact orders on one factor](pp26-fourth.md) force the fourth
power of the first derivative to disappear or identify a common
rational value. The first failure is at least **588,103,005** for
every injective grid of length $2^{30}$, every prime at least the BLS
scalar prime and every positive width. The proof uses exact arithmetic
over 64,360 triples. Lean checks the alignment and counting lemmas.
The full argument remains written.

**2026-12-17 · Projected Early cuts add 1,000 safe errors at rate one eighth.**
[Two derivative products in the first removal round](projected-eighth.md)
give first MCA failure at least **751,767,825** on every injective grid
of length $2^{30}$ over primes at least the BLS scalar prime. The gain
holds at every positive width. The 183,828-shape replay includes the
exceptional and survivor charges. Lean checks the chamber and selected
arithmetic steps. The geometric proof remains written.

**2026-12-17 · Both named primes inherit the full list comparisons.**
A [direct exceptional-set count](field-size-projection.md) extends the
four scalar versus interleaved list equalities to any finite field of
characteristic at least the code dimension and order above the BLS
128-bit budget. On the second prime at quarter rate the comparison
reaches **690,868,655** errors. Lean also proves exact preservation
of each generator’s own error through the corresponding line radius.
The count alone gives 31 and 32 bits on the two named primes.

**2026-12-17 · Stronger list floors at the two lower rates.**
At length $2^{30}$ the [constant jet-factor caps](flag-lower-rates.md)
give first failure at least **753,993,936** and **860,761,853** errors
at rates one eighth and one sixteenth respectively. The gains are
676 and 442 errors for the full band from the BLS prime to $2^{256}$
exclusive. Lean checks the two operational brackets on every smooth
domain at every positive width. An independent exact replay also
checks the preceding agreements against the fixed profiles.

**2026-12-17 · Lean raises all four large-prime MCA floors.**
[Separate covers for each jet displacement](positive-jet-covers.md)
give first failure at least **334,447,657**, **576,430,942**,
**739,320,307** and **847,967,371** at length $2^{30}$ in rate order.
Safety holds on all injective grids over primes at least the BLS
scalar prime, at every positive width. The [projection consequence](../../../ArkLib/Research/ProximityGap/Frontier/McaProjectionProduction.lean)
compares the full scalar and interleaved list sizes. The exact
matching replay checks 26,453 blocks separately from the Lean proof.

**2026-12-17 · Half-rate lists above the BLS budget require combined dimension at least 134.**
At length $2^{30}$ and 549,453,955 marked agreements, the
[common annihilator argument](pp26-secantgain.md) and the
[dual support count](pp26-dual-support.md) exclude the last cases
with message and complementary locator affine dimensions summing to
133. This holds on every injective grid in characteristic zero or
above the length, for every marking and every positive finite width.
The calculation uses [cubic multiples](cubic-locator-quotient.md) and
allows extra unmarked hits. Lean checks several algebraic steps.
The geometry is written, and the finite count uses exact integer
arithmetic. Larger dimensions remain open.

**2026-12-17 · First-prime eighth-rate list ceiling of 918,552,551.**
On each smooth coset of length $2^{30}$, a [reciprocal pole](reciprocal-pole-eighth.md)
and an opposite fibre give a single received word with **1,074,805,354**
distinct messages in range. This exceeds the budget by 1,063,530 at
every positive width and lowers the ceiling by one error. Lean verifies
the local identities, embeddings and arithmetic. The full construction
uses a written proof and an exact integer census.

**2026-12-17 · Sharp width-two loss on a scalar alphabet.**
The [conic code](conic-generator.md) attains scalar error $q/(q+1)$
and interleaved error one under a uniform generator with $q+1$ seeds.
For characteristic at least five, Lean proves this for every field of
order at least 23 and proves the construction fails at order 17.
A written proof and a check of every one-tag plane extend the result
to order 19. This resolves the field-order cutoff for this construction.
The prize concerns Reed–Solomon codes with a different generator.

**2026-12-17 · Sixteen sites at quarter rate, budgets 16 through 28.**
The first MCA failure is **eight errors** throughout this range, on every
smooth coset and at every positive width. A [29-label witness](sixteen-cubic-double-extra.md)
solves two outside decoder equations at one missing site. Lean checks the
field-size reduction, hole identities and local events. The seven-error
upper bound and specialization use exact external certificates. With four
seven-site heads and the stated characteristic guards, the maximum is
[22 for noncollinear heads](sixteen-rich-quartets.md) and
[16 for a varying collinear direction](sixteen-collinear-quadratics.md).
The unrestricted maximum remains open.

**2026-12-17 · Another 25,000 safe MCA errors at rate one eighth.**
[Retaining the joint exponent](retained-cascade.md) through the
terminal recurrence and using factor-dependent interpolation gives
first failure at least **751,766,825** on every injective grid of
length $2^{30}$ over primes at least the BLS scalar prime, at every
positive width. The exact replay covers all 183,828 shapes and
10,864 signed comparisons. Lean checks parts of the algebra and
accounting. The geometric argument is written.

**2026-12-17 · Half-rate list first failure at least 345,008,792 in Lean.**
At the BLS prime the gain is **137,505 errors**. A [degree-dependent
support](layered-bls-half.md) and [cap on positive derivative
factors](flag-bls-half.md) give smaller interpolation ranks. At
[multiplicity 104](flag-bls-half104.md) the resulting proof reaches
`RankReview.listAnswer` at every positive width. Larger primes retain
any stronger adaptive floors. The written bound of 351,392,825 still
needs further geometric work in Lean.

**2026-12-17 · P2 quarter-rate safety through 530,085,876 errors.**
[Quadratic interpolation costs](quadratic-hasse-quarter-safety.md)
reduce the required surface degrees. Lean bounds the number of bad
scalars by **2,147,227,484**, leaving **256,164** below budget.
The [operational theorem](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeQuarterAnswer.lean)
improves the lower endpoint by 81,194 to **530,085,877** on every
smooth P2 grid. The upper endpoint remains **553,648,129**. A separate
list comparison gives equality across widths through 667,696,122
errors on every injective P2 grid of that length.

**2026-12-17 · Power-image degree at least 11,453,246,720.**
For any non-toric coordinate collision curve in the half-rate
predecessor on the designated subgroups, [cyclic shifts of the active
sites](apolar-orbit-weights.md) bound the scaling group by 4,194,304,
or 65,536 in saturation. The count weights coordinate pairs by their
number of branches and uses both orientations of the incidence matrix.
Lean checks the finite prices and numerical implications. The geometry
is written. Trivial scaling groups remain possible.

**2026-12-17 · Lean raises all four large-prime MCA floors.**
[Restricting pairs of derivative exponents](positive-jet-mca.md) raises
the first possible failing counts to **334,353,221**, **576,305,478**,
**739,279,042** and **847,907,947** in rate order. The gains range from
285,292 to 1,188,232 errors at the same tolerance. The [matching
calculation](positive-jet-support-obstruction.md) limits what can
be gained from the same zero patterns alone. The [full-list
comparison](../../../ArkLib/Research/ProximityGap/Frontier/McaProjectionProduction.lean)
also applies at the larger radii in the [review](full-prize-review.md).

**2026-12-17 · A stronger operational MCA lower bound for P2.**
At quarter rate the [fixed Hasse proof](fixed-hasse-quarter-safety.md)
certifies safety through **530,004,682 errors** on every injective grid
at every positive width. It gains 25,527 steps over the previous Lean
proof. The [operational answer](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeQuarterAnswer.lean)
on every smooth P2 domain of length $2^{30}$ lies in **[530,004,683,
553,648,129]**. The full scalar and interleaved maximum list sizes agree
through **667,655,525 errors**. The stronger written MCA endpoints
**[536,020,001, 553,648,128]** still require formalization.

**2026-12-17 · The six remaining spare degrees at half rate.**
A [primitive graph](apolar-spare-graph.md) describes the unused root
of the locator over every deficient coordinate. It is constant exactly
when the $e+2$ marked parameters extend to $e+3$ projective hits.
All other cases have degree one through six. The [component
argument](apolar-spare-normalization.md) bounds each of them by eleven
geometric components on the production subgroups. Lean checks the
arithmetic, while the geometry and reconstruction are written proofs.
The six degrees and saturation remain possible under these bounds.

**2026-12-17 · At most eleven components in the saturated predecessor.**
If $e+3$ bad parameters occur at the half-rate predecessor on either
designated production subgroup, every locator component has first
degree at least 7,456,542. [Inactive coordinates](apolar-saturated-wronskian.md)
rule out a Möbius relation between powers on the collision curve.
Lean checks the differential identity and the consequences of the
ramification inequality. The geometry is written. One irreducible
component of sufficiently high genus still satisfies the estimate.

**2026-12-17 · Three higher bounds at production length.**
For every injective grid of length $2^{30}$, every prime at least
the BLS scalar prime and every positive width, the following written
bounds apply at tolerance $2^{-128}$. The numbers bound the first
failing integer from below. Exact verifiers check the numerical
certificates. Lean proves local inequalities in each argument.

| Problem | Rate | First failure at least | Additional safe errors | Reason |
|---|---:|---:|---:|---|
| List | 1/4 | 599,662,225 | 1,200 | [Rank bounds by grade](pp26-sharp.md) |
| MCA | 1/8 | 751,741,825 | 199,888 | [Sparse derivatives](pp26-cascade.md) |
| MCA | 1/16 | 860,030,152 | 48,327 | [Entry-specific charges](pp26-clips.md) |

**2026-12-17 · A larger necessary locator degree and cubic rank.**
At 549,453,955 agreements and combined dimension 133,
[three omitted positions](cubic-locator-quotient.md) force locator
degree at least $s+9$ for a list above the BLS budget. The space of
cubic multiples has dimension at least $s+13$. The two lower bounds
rise by one at $r\le64$ and by two at $r\le62$. Lean proves
triangular independence, gluing and the numerical comparison. The
application to the quotient and the two population bounds are written.

**2026-12-17 · Equal ratio fields at combined dimension 133.**
An over-budget list at the half-rate BLS predecessor must have
[the same rational parameter on both sides](pp26-distinctfields.md)
at this dimension sum. Contraction on whole fibres, a projection of
the locators and a count by eigenspaces remove the earlier high-degree
exception. The field argument is written. Lean checks the abstract
rank and counting implications.

**2026-12-17 · Eighth-rate list safety through 763,069,705 errors.**
A [signed section on the limiting cubic](pp26-signedeighth.md) adds
39 errors to the safe range on every injective production grid at
primes at least the BLS scalar prime. The new first-failure floor is
763,069,706. Lean verifies parts of the comparison and an exact
program checks the numerical inputs to the written proof.

**2026-12-17 · A shorter received word from the locator parameter.**
At the half-rate BLS predecessor, [interpolating entire locator fibres](pp26-maximal-support.md)
retains every message on a common quotient even when the parameter
fields differ. A largest complete polynomial subspace controls the
exceptional labels. At combined dimension 133 this forces intrinsic
locator degree at least $s+7$, where $s$ is the affine locator dimension.
This explains why the [sharp abstract products](pp26-castelnuovo.md)
cannot supply the corresponding list. Lean checks the subspace
implication and finite comparisons. The quotient descent is written.

**2026-12-17 · Both outer half-rate dimension pairs excluded.**
At 549,453,955 agreements, [bounds on rational pencil chains](pp26-curvature.md)
exclude $(61,72)$ for a list above the BLS budget. [Component ranks
and the restrictions of actual locators](pp26-nextsplit.md) exclude
$(72,61)$ too. At combined dimension 133 the remaining message dimensions
are among 62 through 71. The [locator degree and common quotient bounds](pp26-pencilaudit.md#7-combining-the-newly-published-degree-and-quotient-bounds)
together force total intrinsic degree at least 138. These conclusions
apply at every positive width in characteristic zero or greater than
$2^{30}$. A separate [fibre proof](pp26-fiberrank.md)
rules out growth at most two in every characteristic at combined dimension
133 down to 548,055,722 agreements. Lean verifies the local rank,
common-zero and counting steps. The global separation remains written.

**2026-12-17 · First MCA failure at 28 errors for budgets 672–1,127.**
On smooth 32-site domains in dimension two, [repeated line
incidences](affine-four-core-defect.md) give 135 more exact budgets.
The only two local counts that escape the new price would realize all
six permutations of a three-point set by affine maps in characteristic
different from three. Lean checks the global sum. An exact verifier
tests 82,041 profiles and reconstructs all 1,128 nonjoint witnesses at
budget 672. List decoding first fails at 31 errors throughout.

**2026-12-17 · Half-rate safety through 334,067,928 errors in Lean.**
The [graded proof](half-graded-mca.md) raises the first MCA failure
floor by 1,103,618 to **334,067,929** on the large prime grids. The
[full-list projection](../../../ArkLib/Research/ProximityGap/Frontier/McaProjectionProduction.lean)
now gives equality across all positive widths through **435,469,420**
errors at half rate. This equality leaves the common list size open.
Separate Lean proofs of [the derivative recurrence](derivative-product-flow.md)
and [graph elimination](derivative-product-elimination.md) supply steps
toward the stronger written two-product bound. The terminal intersection
and mixed-volume count remain to be formalized.

**2026-12-17 · Another 221 exact length-32 budgets.**
At dimension two on a smooth 32-site coset, budgets 1,413 through
4,959 first fail at 29 MCA errors and 31 list errors at every positive
width. [Intersecting three-site lines](affine-plane-defect.md) reduce
the number of exceptional planes and force other planes to consume
extra noncollinear triples. Lean proves the combined count from the
geometric prices. A written construction gives 4,960 failures at three
agreements. The exact maximum at four agreements remains open.

**2026-12-17 · p-adic lifting does not separate accidental pencils.**
[Five untried routes](wild-padic-lifting.md) to the transfer wall are
closed with proofs and exact probes. At a triple of fibres the
configuration scheme over $\mathbb{Z}_p$ is $\operatorname{Spec}\mathbb{Z}_p/p^m$,
so the Jacobian has full rank at every pencil and accidents are non-flat,
not singular. All eight certificates lift only to first order; second-order
accidents exist at $(n,p)=(64,193)$. Accident covers are simply branched
with $2d-5$ moduli. The Carlitz analogue over $\mathbb{F}_2[t]$ has the same
norm band and the same first-moment counts. No endpoint moves.

**2026-12-17 · When arbitrary generators preserve the MCA error.**
If affine-line error is below one, [every generator](operational-generator-lossless.md)
has exactly the same operational error after any nonempty interleaving,
even with more seeds than field elements. At the boundary the
[conic module example](conic-generator.md#the-module-example-in-lean)
attains the full width-two loss over every odd finite field.
Lean proves both statements at the canonical probability interface.

**2026-12-16 · A bounded quotient for large half-rate lists.**
At 549,453,955 agreements a list above the BLS budget either has total
intrinsic degree at least 187 or the message and locator spaces have
[the same parameter field](common-parameter-constraint.md). In the latter
case with degree sum at most 186, [descent using common agreements](common-agreement-quotient.md)
retains every message on a single received word at no more than 202
sites. At combined affine dimension 133 and degree sum 137, the
bounds leave two 139-site cases. Lean checks the descent from normalized
data and the arithmetic tables. The geometric argument remains written.

**2026-12-16 · Two unequal pairs extend the quarter-rate field range.**
The [paired-target construction](quarter-paired-targets.md) improves the
MCA upper endpoint by one error to **792,723,456** on an additional field
interval, raising its strict cutoff from about $1.16801$ to $1.18782$
times $2^{255}$. Of 1,572,864 signatures per anchor, 151,232 have two
unequal sibling pairs. Shared roots reduce the required surplus to
14 labels. Lean checks the new collision estimate and a 256-bit prime
in the interval. The mask count and the physical construction use
the written proof and an exact integer verifier.

**2026-12-17 · At most three exceptional decoders per line.**
At the half-rate predecessor on the named length-$2^{30}$ subgroups,
a putative $e+2$ bad labels require [at least 89,478,486
lines](predecessor-line-packing.md). At $e+3$ there can be no collinear
triple. Lean proves that four collinear labels force two disjoint blocks
of slack three from the incidence hypotheses. The apolar and subgroup
steps are written. Both populations remain to be excluded.

**2026-12-17 · Half-rate list safety through 351,392,824 errors.**
At length $2^{30}$, primes at least the BLS scalar prime and tolerance
$2^{-128}$, the [68-case comparison](combined-722349.md) raises the
written first-failure floor by 1,000 to **351,392,825** on any injective
grid and at every positive width. A new weighted source at degree 28
and 142 additional weight-twelve patterns account for the change.
Lean checks the largest numerical comparison. The full proof uses
written geometry and exact counts.

**2026-12-16 · Graded MCA interpolation on the three lower rates.**
At length $2^{30}$ the [graded row and class-cap proofs](graded-classcap-mca.md)
raise the Lean first-failure lower bounds to **575,795,697**,
**738,374,266** and **846,719,715** at rates $1/4$, $1/8$ and $1/16$.
The increases are 1,235,721, 726,677 and 384,742 errors over the
[uniform truncation](truncated-column-mca.md). The [full-list projection](../../../ArkLib/Research/ProximityGap/Frontier/McaProjectionProduction.lean)
now uses these bounds.

**2026-12-16 · Savings in evaluation collisions.**
If each candidate marks $r$ points of a common set $V$, double counting
forces shared marks across pairs. [Lean proves a collision inequality](../../../ArkLib/Research/ProximityGap/Frontier/ReservedCollisionBudget.lean)
that subtracts those marks whenever they consume part of the same
pairwise degree bound as the evaluation collisions.

**2026-12-17 · A sharp loss for a generator with one extra seed.**
The [three-column construction](conic-generator.md) gives a scalar
linear code with worst error $q/(q+1)$ at width one and $1$ at width
two, attaining the general interleaving bound. It uses the full
projective line of $q+1$ seeds. This is a written proof with exact
checks at $q=37,41,43$, separate from the affine-line prize problem.

**2026-12-16 · A wider field interval for quarter-rate MCA failure.**
[Choosing targets independently on four-leaf blocks](quarter-block-anchor.md)
gives the **792,723,456** upper endpoint for primes up to a strict cutoff
of approximately $1.16801\cdot 2^{255}$, up from $1.15863\cdot 2^{255}$.
Lean verifies an explicit prime in the added interval, an element of
order $2^{30}$, the numerical bound and the collision calculation.
The count uses an external integer verifier and the construction is written.

**2026-12-16 · Nine more exact quarter-rate budgets at length 16.**
The first MCA failure is **eight** for every smooth domain and positive
width at budgets **18–26**. A [triangle of three cubic heads](sixteen-cubic-triangle.md)
yields 27 bad parameters for one received pair. The seven-error upper
bound of 16 survives the three additional characteristics in this window.
The full result is a written proof with exact computation. Lean verifies
the algebra and the passage from core agreements to individual bad events.

**2026-12-16 · Two named inputs of the half-rate list floor in Lean.**
[`HalfListSecondaryStep`](../../../ArkLib/Research/ProximityGap/Frontier/HalfListSecondaryStep.lean)
proves inputs (a) and (c) of the [half-rate kernel-floor map](half-list-kernel-floors.md).
Every nonzero first-order equation has an exact local contact order at
every point, and an irreducible equation of positive derivative degree
has boundedly many polynomial solutions in common with any equation it
does not divide. The module also assembles the secondary step: the
quotient-contact surplus inequality at the exact contact orders of a
factor bounds its group by the resultant count. `HeavyGroupBound`
remains a hypothesis. The mean-order rows and the certificates uniform
in the weight of the factor are still missing, so the kernel-checked
floors 314,491,700 and 314,491,713 do not move.
[Lane log](swarm-2026-12-16-lean-closure.md)

**2026-12-17 · Lossless affine lifting for operational MCA.**
An upper bound of $P$ bad scalars per pair gives error at most $P/q$
in every affine input dimension, including for vector alphabets.
[The proof](operational-lossless-lift.md) chooses a direction that
preserves all relevant support obstructions at once. Lean also checks
equality of worst errors for positive affine dimension and positive
finite output width, over a finite alphabet with no list-size premise. This
removes the previous factor $q/(q-1)$ in the conversion and leaves the
scalar line problem open.

**2026-12-16 · List bounds by field size and full-list comparisons.**
[Coupled degree exchanges](lower-rate-exchange.md) raise the three
lower-rate Lean bounds by 467, 304 and 62 errors across the sponsor
regime. The [half-rate profiles](staircase-half-adaptive.md) exploit
larger field budgets, reaching **345,352,567** for $31\cdot2^{251}\le p<2^{256}$.
The half-rate floor at the BLS scalar prime remains **344,871,287**.
[Applying the MCA projection](../../../ArkLib/Research/ProximityGap/Frontier/McaProjectionProduction.lean)
also proves equality of maximum list sizes across all positive widths
on arbitrary length-$2^{30}$ grids through the four radii recorded in the
[review](full-prize-review.md#specific-domain-bounds).

**2026-12-16 · Locator degrees at the BLS half-rate predecessor.**
At 549,453,955 agreements and combined dimension 133, every list
over budget must have [locator series degree at least $s+4$](locator-fibres.md)
and $\dim V^2\ge2s+5$. For any nonconstant rational $t$,
$\dim(V+tV)\ge\dim V+3$. The proof counts products of independent
evaluations and handles concentration on a few entire fibres
separately. The [finite checks](../../../scripts/probes/probe_locator_fibres.py)
cover all twelve splits left by the degreewise contraction.
The geometry and the linear algebra are written proofs.

**2026-12-16 · Two more dimension splits excluded at half rate.**
At the BLS half-rate predecessor of 549,453,955 hits, any list
over budget with message and complementary locator dimensions
$r+s=133$ must have $61\le r\le72$. The [degreewise contraction](pp26-sandwich.md)
excludes the splits $(60,73)$ and $(73,60)$. The
[Schur-square constraints](pp26-squares.md) also apply without an MDS
hypothesis. Both arguments cover every marking and positive width.
Lean checks the graded recurrence and selected inequalities. The
polynomial geometry remains written.

**2026-12-16 · A stretched exponential list bound at two extra hits.**
For $J=\min(n,\log_2 p)$ and $P=\binom n{k+1}/n$, the
[gradient argument](dyadic-gradient.md) proves
$L(k+2)\le P\,2^{-\Omega(J^{1/6})}$ on dyadic cosets at the four
rates. It uses two omitted hits to force large rational rank, then
counts overlaps of short odd powers to recover a constant fraction
of that rank. This gives the exact first failure $n-k-1$ for a
larger range of exponentially large fields, uniformly over all
positive widths. It leaves the length-$2^{30}$ benchmarks open.
The proof is written. The [exact checks](../../../scripts/probes/probe_dyadic_gradient.py)
exercise the linear algebra, lattice count and finite estimates.

**2026-12-16 · Higher written bounds for list decoding and MCA.**
At length $2^{30}$, tolerance $2^{-128}$ and primes at least the BLS
scalar prime, three results improve first-failure lower bounds on
every injective grid at every positive interleaving width.

| Problem | Rate | First failure at least | Additional safe errors | Method |
|---|---:|---:|---:|---|
| List | 1/4 | 599,661,025 | 54 | [Signed degree caps](pp26-curves.md) |
| MCA | 1/8 | 751,541,937 | 35,112 | [Partial summation](pp26-eighth.md) |
| MCA | 1/16 | 859,981,825 | 24,000 | [Grading the separant graph](pp26-sixteenth.md) |

Lean checks selected inequalities and identities. The full estimates
use written geometry and exact arithmetic. The earlier eighth-rate
note now specifies the reduced excess in both relevant cases, E6 and Q1,
as in its verifier.

**2026-12-16 · The label inequality for lists in Lean.**
On an injective grid over any field, distinct messages of degree
below $k$ with at least $k$ marked hits each number at most
$\binom{r+s}{r}$. Here $r$ and $s$ bound the affine dimensions of
the messages and of the locators of the unmarked sites.
[Lean proves this](../../../ArkLib/Research/ProximityGap/Frontier/SharedLabelBound.lean)
with no remaining hypothesis, discharging the first of the three
inputs of the [dimension obstruction](secant-rank.md). A scalar list
above the BLS budget therefore has combined dimension at least 131
in Lean. The steps to 132 and 133 still use written geometry.
Unions of cosets attain the inequality, so it does not bound lists
of large dimension.

**2026-12-16 · Higher Lean MCA bounds at all four rates.**
At length $2^{30}$ and tolerance $2^{-128}$, the first failures on each
smooth sponsor-regime domain are at least **332,964,311**, **574,559,976**,
**737,647,589** and **846,334,973**, in decreasing rate order.
[Retaining the location-degree slots](half-mca-degree-slots.md) adds one
error at half rate. [Truncating the interpolation columns](truncated-column-mca.md)
adds 6,945, 31,118 and 30,718 at the other rates. The safety results hold
on arbitrary injective grids and at every positive width. The stronger
written bounds and the [remaining intervals](full-prize-review.md#specific-domain-bounds)
are separate.

**2026-12-16 · A single projection for a whole list.**
For a linear code of distance at least $D$, assume the MCA error at $L$
errors is strictly below one. At $E<D$ with $2E\le D+L$, every received
array has one linear projection that preserves all distinct codewords
in its radius-$E$ list. [Lean proves](../../../ArkLib/Research/ProximityGap/Frontier/McaListProjection.lean)
equality of the full maximum list sizes at every positive width.
The proof uses a collision's union of agreement sites to certify a bad
scalar. It requires no budget or upper bound on the field size.

**2026-12-14 · A dimension obstruction at the BLS predecessor.**
With 549,453,955 agreements, any list above the BLS scalar budget
needs [combined affine dimension at least 133](secant-rank.md)
for its messages and complementary locators. This holds on every
injective grid at length $2^{30}$ and half rate, for all positive
widths and every marking. The proof projects the two polynomial
spaces at independently chosen points. Lean checks the rank
implication, the contraction at dimensions three and four and the
numerical reduction from geometric inputs. The [iterated overlap
estimate](iterated-sublists.md) also treats dimension caps 133 and
134 at larger agreement counts. No upper bound on the dimensions
of arbitrary lists follows.

The [uniform jet estimate](jet-rectangle.md) improves seven local
order-four entries. Separate written exclusions cover
[affine third derivatives](affine-third.md) at 722,236,260 agreements,
[movable branches](movable-branches.md),
[first-derivative denominators](linear-denominator.md),
[a logarithmic change of variable](logarithmic-jet.md), and
[squarefree second-derivative poles](jet-pole-resonances.md)
under the hypotheses of those notes. These exclude individual
types of equation. The [68-case bound](combined-722350.md)
still requires 722,350,000 agreements for arbitrary lists.

**2026-12-14 · Two products on the fourth derivative graph.**
At half rate and length $2^{30}$, the [written proof](mca-derivative-products.md)
raises the MCA first-failure floor to **344,548,886** for every prime
at least the BLS scalar prime, injective grid and positive width.
The [verifier](../../../scripts/probes/probe_mca_derivative_products.py)
checks 15,294 terminal comparisons and 220 combinations with a
survivor. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaDerivativeProducts.lean)
checks arithmetic from supplied geometric and rank inputs.

**2026-12-14 · A mixed graph for the fourth derivative.**
For every prime at least the BLS scalar prime, all positive widths
and every injective grid of length $2^{30}$, the [half-rate proof](mca-mixed-graph.md)
raises the written MCA first-failure floor to **344,347,825**.
The worst case uses all 58 derivative-index units on one factor.
The [verifier](../../../scripts/probes/probe_mca_mixed_graph.py)
checks 15,294 final comparisons and 204 combinations with a survivor.
The numerical Lean checks rely on written geometric and rank arguments.

**2026-12-13 · Joint height and grade at half rate.**
The [68-case proof](combined-722350.md) reaches a written
first-failure floor of **351,391,825** on injective grids at
length $2^{30}$, prime at least the BLS scalar prime and every
positive width. Lean verifies the height cutoff and numerical
reduction from explicit geometric inputs. A separate
[four-block determinant](four-observables.md) uses a common
recurrence, with nonvanishing proved in certain classes.
At 549,453,955 agreements the [shortened estimate](shortened-ladder.md)
covers residual degree through 1,066,275 in every dimension.
The [restricted first failure](multiple-pole-centres.md) of
524,287,870 at BLS survives unions of 7,000 rational centres
under the stated presentation hypotheses. The unrestricted
first failure remains open.

**2026-12-13 · Replacing the BLS source approximants.**
At 520,091,245 errors the [characteristic obstruction](mca-quotient-choice.md)
survives arbitrary choices of quotient polynomials on all labels.
Two lattice certificates force every candidate into the tree family.
For the 1116 designated labels, a different polynomial with enough
hits must miss at least 196,608 sites in every selection of 127
ordinary fibres and Z. The unrestricted case remains open.

**2026-12-13 · Adaptive Paley rows against geometric progressions.**
The [arbitrary row theorem](paley-geometric-adaptive.md)
gives an operator norm saving for most generators with
arbitrary weights on both sides. The row set may be chosen
after seeing the generator. Each size must be at least
$p^\epsilon$ and their product at least $p^{1/4+\epsilon}$.
The written proof covers split and nonsplit tori and
generators of the squares. It combines an [off-diagonal
Gram moment](paley-geometric-gram.md) with walks whose
steps have distinct prime denominators.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyGeometricInertia.lean)
checks the distance-operator argument. The algebraic geometry
and the final bound are written. Exceptional generators
and unrestricted discrepancy remain open.

**2026-12-13 · Reserving the remaining derivative index.**
At length $2^{30}$ and half rate the [three-unit reservation](mca-reserved-degree.md)
raises the written MCA first-failure floor to **344,191,825** errors
for all injective grids over primes at least the BLS scalar prime
and every positive width. If a third-order factor survives, the
other factors spend at most 52 of the 55 index units. Lean checks
the two budgets and net dimensions given the rank inputs.
The interpolation and geometric application remain written.

**2026-12-13 · Keeping degree 27 in the half-rate count.**
The [58-case proof](extended-722382.md) gives a written first-failure
floor of **351,359,325** at length $2^{30}$ on every injective grid
over primes at least the BLS scalar prime, for every positive width.
Using both units of [quadratic last degree](extended-higher.md)
lets the same retained-degree count cover the two degree-27 cases.
Lean checks the arithmetic and case reduction from explicit geometric
hypotheses. The full formalization and exact first failure remain open.

**2026-12-13 · Isolating quadratic bias at two selected poles.**
For arbitrary disjoint polynomial-size parents, the
[two-pole comparison](paley-pole-spectrum.md) retains exact
joint marginals and all selected edge signs. For independent
products in two distinct inverted charts, every projectivity
moving the pair of zero and infinity gives a power-small
relative error from uniformity. Dilations and scaled inversions
keep an explicit power of the quadratic bias. The written proof
also treats a single chart above $p^{1/5+\gamma}$.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPoleSpectrum.lean)
checks the character budget and product comparison identities.
The identity comparison still needs an upper bound.

**2026-12-13 · Exact hit sets can force the characteristic.**
At the BLS half-rate ceiling an [exact construction](mca-exact-supports.md)
gives B+1 nonjoint supports of 553,650,579 hits each. Every site belongs
to at least two supports. As few as 8657 specified supports in that
family force global codewords on any corresponding grid of different
characteristic. Lean checks the local algebra and arithmetic.
The construction uses the written pole count and separation bound.

**2026-12-13 · A shared moment comparison at half rate.**
The [retained-degree argument](retained-722389.md) gives a written
first-failure floor of **351,352,574** on every length-$2^{30}$
injective grid over primes at least the BLS scalar prime and every
positive width. [Three consecutive partials](contact-deficit.md)
give a rational expression whose height bound has a Lean proof.
An explicit example defeats unconditional determinant nonvanishing.
The [quadratic argument](half-tilted-trace.md) avoids that hypothesis
for six cases at 722,375,000 hits. The unrestricted exact threshold
and end-to-end formal proof are open.

**2026-12-13 · What would have to beat the pole construction?**
For the BLS scalar prime at half rate, [arbitrary received words](arbitrary-pole-centres.md)
cannot improve the overflow at 524,287,870 errors within three
specified simple-locator models, fixing one presentation at a time.
At one fewer error, [dual flags](dual-flag-lists.md) force affine
dimension at least 25 in any over-budget list, and a [seventh-order
bound](shortened-seven.md) forces residual degree above 1,281,958
through dimension 100. These are written results with arithmetic checks.

**2026-12-13 · A lower threshold for adaptive translated unions.**
The [intersection and Gram estimates](paley-translated-energy.md)
give the matching-center formula down to $p^{15/41+\epsilon}$
for two sets of small multiplicative doubling. The result is
uniform over both translating sets and bounded complex vertex
weights. The [exceptional generator count](paley-translated-unions.md)
now allows $\sigma<1/2-15/41$.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyTranslateGram.lean)
checks the incidence injection and relative-map identities.
The threshold is written. The common-center term and
unrestricted Paley discrepancy remain open.

**2026-12-13 · Lean checks for the 55-case list bound.**
The [formal arithmetic](focused-grades.md#lean-coverage) checks all
ten primary comparisons at 722,394,512 agreements and the passage
from 268 cases to 55. The budget theorem needs the residual,
cofactor and terminal estimates. The half-rate first-failure floor
of 351,347,313 remains a written result.

**2026-12-13 · One quarter of the Paley directions.**
For disjoint balanced sets of size $N\ge p^{3/16+\gamma}$ and
$4N^2\le p$, [the triangle estimate](paley-fixed-triangles.md)
and the two-orientation bound put the mean absolute value of a
fixed block of at most $\sqrt p$ normalized Jacobi terms below
$1/4+o(1)$. Lean checks the graph inequality and the
[auxiliary projection identity](paley-reanchoring-cost.md).
The incidence estimate is written. The full signed sum remains open.

**2026-12-13 · Grand MCA at 730 million hits.**
At length $2^{30}$ and half rate the [shared degree charge](mca-shared-price.md)
raises the written first-failure lower bound to **343,741,825** errors
for every injective grid over primes at least the BLS scalar prime,
all positive widths and tolerance $2^{-128}$. Two adjacent rounds
use disjoint parts of the primary degree. A variance estimate on
squarefree factors gives the local contact bound at indices three
and four. The geometry and rank calculations remain written inputs
to the Lean estimates.

**2026-12-13 · The characteristic can be forced at the BLS ceiling.**
For half-rate MCA a [family of $B+1$ marked subsets](mca-characteristic.md)
at 520,091,245 errors forces global codewords in every different
characteristic. With exact hits over BLS the [minimum for forcing
global rows](mca-forced-lift.md) over the complex numbers is
$\lceil 2(n-k)/(n-e-k)\rceil$ throughout the current interval.
The two-column and binary-prefix arguments have Lean lemmas.
The realizations are written proofs and do not change either bound.

**2026-12-13 · Half-rate MCA safety through 342,491,324 errors.**
The [revised local spaces](mca-universal-chart.md#improving-the-first-failure-floor)
add 19,500 errors at length $2^{30}$ for all injective grids over
prime fields at least as large as the BLS scalar field, at all positive
widths and tolerance $2^{-128}$. This is a written proof with integer
checks. The same note shows that changing the test alone cannot beat
the exact full Taylor rank difference for fixed spaces and cutoff
when the test must hold for every hit. Lean checks the linear algebra
of this comparison. The exact first failure is open.

**2026-12-13 · Two orientations of a Paley cross-ratio.**
On four distinct labels from sets of sizes $m,n$ with
$\sqrt{mn}\ge p^{1/6+\gamma}$, [choosing an orientation](paley-two-orientations.md)
makes the mean absolute contribution of a prescribed block of at most
$p^{1/2+\sigma}$ Jacobi terms $O_\gamma(p^{-\sigma})$ for some
$\sigma>0$. The sets may intersect. The argument uses written
incidence estimates. Lean checks the reciprocal identity, weighting,
and collision bound for a mixture given the sampled estimates.
[Adding a random column](paley-reanchoring-cost.md) keeps the original
character as the dominant term. Cancellation in the remaining sum
is open.

**2026-12-13 · Exact higher moments above the expected sign-cell size.**
The [sign-cell theorem](paley-sign-cells.md) gives exact
inclusion probabilities on up to $d$ labels per side for
$m=\lceil p^\beta\rceil$, $\beta<1/(4d)$ and arbitrary
disjoint $n$-sets with $n/m\ge p^\eta$. The original sets may
occupy nearly the entire field. The $k$ sign-preserving poles
need only avoid the retained labels. Expected cell size
$n2^{-k}\ge m-c\sqrt{m\log p}$ suffices. The construction
is written. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCellMoments.lean)
checks moment transfer given the joint law. A finite probe
distinguishes the next moment. The arbitrary-set upper bound
remains open.

**2026-12-13 · Written half-rate list floor of 351,347,313.**
The [four grade tests](focused-grades.md) each use their own
cofactor witness while constraining a single irreducible equation.
The 55 remaining cases give safety through 351,347,312 errors on
any injective length-$2^{30}$ grid over primes at least the BLS
scalar prime, for any positive interleaving width. The exact first
failure and end-to-end Lean proof remain open.

**2026-12-13 · Lists after dividing out a common factor.**
The [fifth-order calculation](shortened-five.md) works at half
rate, any positive width, primes at least the BLS scalar prime,
549,453,865 hits and residual degree through 1,040,000. The proof
allows any affine dimension under this degree restriction.
For the [binary pole example](binary-pole-rank.md), the minimum
full-support rank is exactly 122 by a reciprocal coefficient
identity and a matching triangular minor.

**2026-12-13 · A smaller marking and a second MCA comparison.**
At length $2^{30}$, for every prime at least the BLS scalar prime,
all injective grids and all positive widths, the [list comparison](transfer-7224978.md)
gives a written first-failure floor of 351,244,025 by adjusting the
marking on 36 cases. The [55-case proof](combined-7224.md) reaches
351,341,825. An alternative
[balanced discriminant calculation](mca-balanced-discriminant.md)
gives 342,376,625 for MCA. The [two-chart bound](mca-local-charts.md)
below is stronger. Lean checks the chord inequalities,
population comparisons and [268 ladder charges](large-722.md).
The full geometric arguments and exact thresholds remain open in Lean.
The [split quarter-rate construction](quarter-split-anchor.md) and
[half-rate field intervals](mca-pole-intervals.md) refine failure
bounds on parts of the field range.

**2026-12-13 · Selected character sums on the original Paley rectangle.**
The [six-site estimate](paley-six-site-spectrum.md) and
[convolution of the row scalings](paley-scaling-convolution.md)
give a power saving for any sufficiently small block of frequencies,
including slightly more than the square root of the field size,
on disjoint equal-size sets above the one-fifth exponent in the stated
range. The [endpoint argument](paley-endpoint-symmetry.md) identifies
a common group structure forced by failure of this estimate at one fifth.
Lean proves the [square and convolution identities](paley-principal-square.md)
and the scaled collinear encoding. The incidence argument is written.
The contribution of all remaining frequencies together is unresolved.

**2026-12-13 · Affine dimension at the BLS half-rate construction.**
[Weighted plane incidences and repeated Taylor sections](weighted-plane-lists.md)
put every packed affine flat of dimension at most 24 under budget
even at 549,441,955 hits. This includes the known over-budget example
at 549,453,954, so its messages must span a larger space.
[Two explicit sublists](binary-pole-rank.md) at 549,453,955 hits
obstruct low-rank covers. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/BinarySupportRank.lean)
proves the rank recursion, the cover inequality and uniqueness for
one omitted block. The plane theorem, larger Hamming ball estimates
and constructions are written.

**2026-12-13 · Adaptive translated unions and exceptional generators.**
For two multiplicative sets with small doubling of sizes at least
$p^{3/8+\epsilon}$, the [matching-center formula](paley-translated-unions.md)
gives the signed mean and bounded-weight discrepancy on arbitrary
unions of translates up to a power error. For progressions of length
at least $p^{1/2-\sigma}$, $0<\sigma<1/8$, at most
$p^{(2+\tau)\sigma}$ generators need be excluded, uniformly
over the translating sets, for each fixed $0<\tau\le1$.
The [short progression count](paley-geometric-sumsets.md)
also improves to the optimal $O(1/K)$ exceptional fraction
of exponent quadruples. Written estimates with external inputs.

**2026-12-13 · Half-rate first-failure floor of 351,341,825.**
The [written proof at 722,400,000 agreements](combined-7224.md)
works for any injective grid of length $2^{30}$, any prime at least
the BLS scalar prime and any positive interleaving width.
It bounds the regular population for each of the
[55 remaining triples](primary-7224.md). The largest case
has weight nine and degree 24. The improvement is 100,000
errors. The exact threshold and full Lean formalization are open.

**2026-12-13 · Half-rate Grand MCA with two Taylor charts.**
The [two-chart determinant](mca-local-charts.md) raises the written
first-failure floor by **111,600** to **342,471,825** at length
$2^{30}$ for $p$ at least the BLS scalar prime, every injective
grid and every positive width at tolerance $2^{-128}$. A weaker
local Taylor relation makes the third derivative independent exactly
where the original equation loses an order. All surviving index-three
degrees through thirteen use one section. Lean checks the free
coefficient, the summed credit and the contradiction from the local
inequalities. The geometric inputs and production bound remain written.

**2026-12-13 · Exact sampling under several common inversions.**
For disjoint $n$-sets with $n\asymp p^\alpha$, $\alpha<1/8$,
the [sampling theorem](paley-pole-marginals.md) preserves
all retained edge signs and the exact inclusion probabilities
of up to two rows and two columns. It works through nearly
$\log_2(n/m)$ distinct poles on the same final $m$-sets, with
a sharp leading constant. Six [Lean lemmas](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPoleMarginals.lean)
prove the finite bias increment from the prescribed moments.
Construction of the law is written. This does not bound the
original bias from above.

**2026-12-12 · Half-rate first-failure floor of 351,241,825.**
The [written proof at 722,500,000 hits](combined-7225.md)
covers all injective grids of length $2^{30}$, primes at least
the BLS scalar prime and positive interleaving widths. After the
single-factor reduction, [one witness](primary-7225.md) gives
degree cutoffs without shrinking the residual list. All 36 cases
then fall below the necessary population. Lean checks simultaneous
orders, the blocked degree filtration given quotient ranks and the
three numerical inequalities in [the split exclusion](residual-synthesis.md).
The population proof and the exact threshold remain open in Lean.

**2026-12-12 · The discriminant of the separant at half rate.**
The [third-derivative coefficient](mca-separant-discriminant.md) gives
a written Grand MCA first-failure floor of **342,360,225** at length
$2^{30}$ for every prime at least the BLS scalar prime, any injective
grid and all positive widths at tolerance $2^{-128}$. This adds 84,351
safe errors. Distinct factors consume discriminant degree over the full
grid. Extra copies are bounded at the marked sites of each message.
The exact probes cover five interpolation stages, thirteen signed profiles
and 148 tensor comparisons. Lean checks the local determinant inequality
and selected arithmetic. The geometry and production implication remain
written.

**2026-12-12 · Second-prime quarter-rate MCA floor of 536,020,001.**
The [variance test for the surface correction](mca-quarter-variance.md)
improves the previous floor by 70,000 errors. The largest upper
charge is 2,145,525,669, below the second-prime budget by 1,957,979.
The argument applies on arbitrary injective grids at the named
parameters. The surface estimate is written and the integer checks
are external to Lean.

**2026-12-12 · A common list bound for both designated primes.**
The [symmetric contact matrix](symmetric-all.md) and
[repeated-factor charges](split-contact-weights.md) give first failure
at least 323,411,038, 555,017,149, 713,716,191 and 822,217,802 in
decreasing rate order. The leading derivative coefficient of a
quadratic is split by multiplicity. A local derivative identity and
division of the separant distinguish factors that divide the linear
coefficient from those that do not. The two calculations cover 795
quadratic cases including fifteen with site-dependent orders.
The proof bounds list sizes by the length
on every injective grid of size $2^{30}$ in characteristic zero or
above $2^{157}$. Lean checks the constant cofactor rank from a
factorization. The local construction of that factorization and the
global proof are written. Two calculations check the finite inequalities.

**2026-12-12 · Half-rate MCA fails by 369,098,752 errors on the second prime.**
[Six degree-seven pairs](septic-half-mca.md) give 2,164,260,867 bad
scalars, beating the budget by 16,777,219. This lowers the previous
ceiling by 11,184,811 errors. [Lean verifies the failure](../../../ArkLib/Research/ProximityGap/Frontier/SepticHalfFailure.lean)
on every smooth coset at every positive width in the second prime field.
The [determinant bound](septic-substitutions.md)
proves optimality for power substitutions and rational affine transforms
of this particular sextuple by a written proof with exact checks.
A [second proof](septic-six-heads.md) allows arbitrary pairs in
two specified quotient directions. [Sampling the labels](septic-all-heads.md)
removes the six-pair restriction. The two-term family has first
failure exactly 369,098,752, even if the quotient polynomials change
at every scalar. The unrestricted first failure is still open.

**2026-12-12 · Restrictions on the remaining MCA witnesses.**
At the first prime, [any number of scalar words](first-half-quotient16.md)
in the indicated 16-site family gives the same half-rate optimum
of 313,174,699. [Wronskians](first-prime-quotient-factors.md)
restrict the possible rational substitutions at half and quarter
rate. A [64-site rank transfer](pencil-rank64.md) treats three
partial fibers. At the second prime, [four-head incidences](quartet-quotients.md)
give a sharp quarter-rate bound and an eighth-rate bound one error
from the known construction, under a condition on the projective
triangle determinants. These are written arguments with finite checks.

**2026-12-12 · Simultaneous list and MCA thresholds on 128 sites.**
[Counting shared circuits](shared-circuit-price.md) bounds the number
of bad scalars on any injective grid. A circuit fitting the direction
belongs to at most $n-t+1$ witnesses at $t$ hits. A second bound
rounds the population separately at each $k$-set. This enlarges two
budget intervals where all eight first failures or all-safe outcomes
can be determined on one smooth grid. At the 242-bit example the
half-rate list and MCA crossings are 63 and 62 errors. At the 247-bit
example they are 64 and 63. The other list crossings are 97, 113 and
121, with all three remaining MCA rates safe through radius one.
The two primes were chosen strictly below the previous packing tests.

**2026-12-12 · Exact MCA counts for affine messages.**
At lengths 16 and 32, [successive pair deletion](affine-pair-deletion.md)
and explicit examples give exact first failures for budgets through
47 and 135, respectively, on every smooth coset at the prize tolerance.
At length 32 and twenty errors the maximum is 53 for fields of size
above 4,950. This case uses three families related by rotation.
Lean checks the pair recurrence, its application to the scalar bad
set, the numerical upper tests and a separate exclusion of 54 labels
in the rotation case. The [exact maximum of 107 at 24 errors](affine-core-prices.md)
uses a written proof with a separate integer calculation. The general
lower constructions are written.

**2026-12-12 · Exactly 21 six-hit cubics on sixteen sites.**
The [three-deletion census](six-hit-census.md) closes the interval from
21 to 43. Complementary minors and two short rows per six-set give
the exact maximum in characteristic zero or above $2^{80}$. This
completes the quarter-rate list boundary at this length at tolerance
$2^{-128}$ in that range. Lean checks
the 21-word witness in every admissible characteristic, the deletion
steps and the minimum size of the final union. The upper search and
the characteristic transfer remain external.

**2026-12-12 · Earlier list failures on both named primes.**
At rate $1/16$, [eight pairs of adjacent anchors](adjacent-anchors.md)
give 1,089,949,296 messages at 989,855,731 errors and 2,209,948,679
at 989,855,740 errors. This lowers the first-prime ceiling by three
errors and the second by one. Greedy coverage and a separate
multiplicity count agree for both selections. Lean checks the signed
labels and the lift from an integer census at every positive width.
The enumeration is external. The gains are also
[optimal in the larger dictionary](adjacent-anchor-limits.md) when
arbitrary mixtures of allocated hits are permitted.

**2026-12-12 · Bounds near capacity for arbitrary centres.**
For $p>2^{n/4}$ the [locator argument](dyadic-locator-jets.tex)
saves a factor $2^{\Omega(n^{1/7})}$ over the support count for lists
at $k+2$ agreements and $2^{\Omega(n^{1/10})}$ for MCA at $k+3$.
An alternative uses the degree of the primitive root over the prime field.
The proofs give adjacent crossings on specified budget intervals.
Lean checks the Wronskian estimates from their algebraic inputs.
The global argument remains written and does not narrow the named
length-$2^{30}$ intervals in the table.

**2026-12-12 · Ordinary sums with one common geometric progression.**
For any two fixed nonempty sets, [adding the first $H$ powers of
the same generator of the squares](paley-geometric-sumsets.md)
gives power cancellation for bounded vertex weights, simultaneously
for all $H\ge p^\epsilon$ outside a power-small fraction of
generators. The exceptional set can depend on the parents. A
[direct four-label count](paley-progression-shifts.md#a-stronger-exponent-on-the-full-sets)
also improves the nonzero rank-one shift estimate on the full
sets to any exponent below $\min(\epsilon/2,1/10)$. These are
written proofs. No cancellation on the original arbitrary
unshifted rectangle follows.

**2026-12-12 · One factor at 722 million agreements.**
At half rate the [single-factor reduction](residual-synthesis.md)
puts at least $146759943553630590310599705471681762236$ regular
messages on one irreducible equation in any over-budget list. The
[adjacent coefficient identity](adjacent-defect.md) helps remove
the [weight-nine quadratic](mixed-quadratic-layers.md) and
[weight-thirteen cubic](mixed-cubic-layers.md). Unequal powers of
two factors in the same interpolation space remove the 148 remaining
split tuples. Lean checks local order truncation and aggregation.
The 268 single-factor cases are open at this agreement count.

**2026-12-12 · Signed cancellation with nonzero rank-one shifts.**
For any two parent sets of sizes at least $p^\epsilon$, the
[progression estimate](paley-progression-shifts.md) gives a
written power saving for almost every generator of the squares,
simultaneously for all nonprincipal characters, common frequencies
and nonvanishing row and column factors. It averages over the
progression before taking absolute values on individual edges.
A genuine grid has unshifted bias of order $\sqrt{(\log p)/m}$
while satisfying the stronger shifted estimate. A weaker
power saving on the unshifted signed average remains open.

**2026-12-12 · An exact intersection test for Paley discrepancy.**
[Two fixed progressions of squares](paley-square-cover.md)
encode the squared sign sum by an ordinary intersection size.
A common inversion and deletion of conflicting rows give a full
rectangle of side $p^\beta$ for any $\beta<\min(\epsilon,1/6)$
without decreasing the absolute bias. A linear test uses a fixed comparison
set with adjustable length. Lean checks the finite intersection
identity and the digit lemmas. The selection is written and the
required one-sided intersection bound remains open.

**2026-12-12 · Sharp list size for noisy Paley products.**
For a connected $d$-slot pattern with $g$ side-preserving
automorphisms and an independent nonzero multiplier supported
on at most $m^D$ points, the [walk proof](paley-noisy-products.md)
gives an optimal list of $g(\lfloor D/d\rfloor+1)$ tuples with
power-small miss probability. There is a component formula for
disconnected graphs. Lean checks the finite deletion, pruning
and midpoint lemmas. The sharp theorem is written. Its constants
can be attained even with all products corrected into the squares.

**2026-12-12 · Sharing an equation raises the MCA floor by one.**
[Paired factor removal](mca-paired-removal.md) covers 342,275,873
errors at half rate and length $2^{30}$ on any injective prime-field
grid, at or above the BLS scalar prime and every positive width.
The written first-failure floor is **342,275,874**. Lean checks the
factor split and the four conditional cost bounds. Twelve signed
tests and the other arithmetic checks pass in the replay.

**2026-12-12 · One list support at 723 million agreements.**
[One interpolation support](one-support-below.md) handles 55 degree
triples. A single paired calculation now suffices to bring the
worst-case charge down from $1.4536\cdot10^{38}$ to
$1.1226\cdot10^{38}$. The [newer list bound](combined-7228.md) uses a different primary
argument. Lean checks the three margin comparisons from the moment and loss inputs.

**2026-12-12 · Paley fourth trace and projective representations.**
[Retaining the signed deficit](paley-signed-deficit.md) lowers the
limiting fourth trace to at most 0.613995 for $\liminf mn/p\ge1$
with both sizes diverging. For $2mn\le p$ a hypothetical strongly
biased rectangle must involve [many distinct representations](paley-active-pair-types.md)
in its four-cycle sum. [Restricting the sets](paley-principal-signs.md)
exhibits many positive and negative terms at once. Estimating the
remaining signed sum is still necessary.

**2026-12-12 · Half-rate list floor at 350,941,825.**
With $n=2^{30}$, any injective grid, prime $p\ge P_{\rm BLS}$
and positive width, [the written proof](combined-7228.md) now
covers 722,800,000 agreements. The [multiplicity-35 reduction](primary-7228.md)
leaves 61 triples. Only five use that exact hit count in the final
comparison. [Lower weight-eight degrees](eight-ranges.md),
[weight nine](nine-ranges.md), [weight ten](ten-ranges.md) and
[weights eleven through fifteen](higher-weights.md) have reusable
bounds at 722 million. This is a gain of 200,000 errors in the
written estimate. The full Lean proof remains open.

**2026-12-12 · Half-rate MCA via a colon ideal.**
The [degree-six argument](mca-colon-ideal.md) gives a linear
bound on bad labels for every fixed agreement fraction above
$\sqrt{65/2}-5$, on arbitrary injective prime-field grids in every
positive width. At length $2^{30}$ the written first-failure floors
include **320,404,561** at $p\ge2^{181}$ and **321,174,971** at
$p\ge2^{202}$. The ideal combines all ordinary denominator zeros
with the two extra orders at a hit. Lean checks the local power
identity, dimension inequalities and production prices. The
geometric steps remain written. The larger BLS floor is unchanged.

**2026-12-12 · A fourth degree cap for half-rate MCA.**
[Carrying the cap through the solution count](mca-four-caps.md)
raises the written first-failure floor to **342,275,873** at
$n=2^{30}$ on any injective grid over a prime field of size at least
the BLS scalar prime, for every positive width. Lean proves the finite
count identity and the price comparison from the mixed coefficients.
The geometric estimates and the final numerical evaluation remain written.

**2026-12-12 · Half-rate list interpolation.**
[Quotient interpolation](quadratic-adaptive.md#an-equation-outside-the-multiples-of-g)
now produces an actual equation outside the multiples of the initial
factor in Lean, subject to the margin and local hypotheses.
At 723,050,000 agreements, [one weighted section](one-quadratic-half.md)
reduces the residual weight-eight quadratic population bound by a factor
over 182 after the same initial filtration. This is a separate written
branch estimate. The [723-million proof](combined-below-half.md) gives
the stronger overall radius.

**2026-12-12 · Paley operator and fourth trace near the square-root scale.**
At $\liminf mn/p\ge1$ with both sizes diverging, the limiting upper
bounds are [0.7714635889 for the squared normalized operator norm](paley-two-profile.md)
and [0.614056 for the normalized fourth trace](paley-integrated-mean.md).
The latter uses [a signed-mean constraint](paley-prefix-mean.md).
The [small-template reduction](paley-cubic-covariance.md) and
[its independent version](paley-cubic-cross-gram.md) still require
cancellation in one direction. [Two pencil energies](paley-pencil-energy.md)
give a restricted result. Lean checks finite parts of these arguments.
The arbitrary-set power saving below this scale remains open.

**2026-12-12 · Half-rate list floor at 350,741,825.**
At $n=2^{30}$, [the 723-million proof](combined-below-half.md)
improves the written safety radius by 50,000 errors for every
injective grid, prime $p\ge P_{\rm BLS}$ and positive width.
A [frequency test](primary-below-half.md) covers the leading
coefficients at all quadratic weights left by the first cut.
[Four intervals and coefficient moments](terminal-below-half.md)
and [the linear weight-eight estimate](eight-linear.md) finish
the resulting 31 triples. The [squarefree layers](squarefree-layers-half.md)
include arbitrary repeated factors. The exact arithmetic replay
passed. This is a written proof, with the full Lean target still open.

**2026-12-12 · Recovering a labeled graph from one product.**
On a restriction preserving the mean up to a power error,
[the product of differences](paley-product-fibers.md) determines
all labeled edges outside $O(m^{d-1})$ ordered injective samples
of a fixed $d$-slot graph. This holds even with adaptive vertex
scalars and corrections from a fixed polynomial-size dictionary.
For a four-cycle it leaves a signed sum over $m^4/4+O(m^3)$
distinct values. Two correction choices can prescribe all signs.
Lean checks the finite sunflower, cover, recovery and numerical
lemmas. The selection and counting theorem are written proofs.

**2026-12-12 · Half-rate list floor at 350,691,825.**
For every injective grid of size $2^{30}$, prime $p\ge P_{\rm BLS}$
and positive interleaving width, [the written proof](combined-w-half.md)
now covers 723,050,000 agreements. The [primary reduction](primary-next-half.md)
leaves 32 triples. The [linear cases](linear-last-half.md),
[weight-nine comparison](nine-both-half.md) and
[quadratic leading factors](quadratic-factors-half.md) close them,
including [eight contact ranges](seventeen-ranges.md) for degree 17.
The exact replay checks the coverage and population charges.
This gain of 10,000 errors is not yet formalized in Lean.

**2026-12-12 · Unconditional square tests for polynomial-height lifts.**
[Recovering labels from anchors](paley-seed-compression.md) gives
$O(m)$ successful edges and $O(m^2)$ successful
ordered injective four-cycles on a bias-preserving restriction.
This uses Walsh's uniform rational-point theorem. The lifts, common
polynomial-degree field and arbitrary slot factors can be chosen
after selection. Lean checks the seed lemma and finite inequalities.
A signed bound for the remaining samples at the prime is still missing.

**2026-12-12 · Half-rate list floor up by another 15,000.**
At $n=2^{30}$ for any injective grid over a prime field with
$p\ge P_{\rm BLS}$ and any positive width, [short tuples](short-tuples-half.md)
give a written first-failure floor of **350,681,825**.
[One additional cofactor](primary-w-half.md) leaves a single
irreducible factor in 31 possible degree triples. The common
weight-nine certificate works at both last degrees. Lean checks the
spacing lemmas from the order formula. The remaining comparisons,
including [two linear families](linear-w-half.md), are written
with exact arithmetic checks.

At 722 million agreements [leading coefficients at misses](leading-misses.md)
cover every derivative weight. For a weight-twelve cubic,
[the separate discriminant calculation](cubic-layers-half.md)
handles leading ordinate degree through seventeen. The full threshold
remains open.

**2026-12-12 · Half-rate MCA with reciprocal jets.**
The [mixed graph calculation](mca-infinity-determinant.md) proves
first failure at least **342,275,872** at length $2^{30}$ on every
injective grid over primes at least the BLS scalar prime, for all
positive widths. The two sets of jet columns share the local chart.
Lean checks the degree drop and numerical implications. The geometry
remains written and a matching failure is open.

**2026-12-12 · Weighted quadratic ranks and restricted Paley cancellation.**
At half rate the [new sibling scores](oriented-stronger.md) give
Lean first-failure ceilings **524,287,996**, **524,287,975** and
**524,287,964** on smooth grids at the three field cutoffs.
[Discrete curvature](graded-curvature.md) and the
[quadratic contact proof](quadratic-adaptive.md) supply integer
orders simultaneously for tight hit sets and the actual local rank
sum at 723,145,000 agreements. The [hit-family theorem](quadratic-adaptive.md#factoring-the-leading-coefficient)
constructs the factorization and excludes at most fourteen words.
It requires the original nonzero coefficient with its degree bound,
primitive site witnesses, contact and tight hits. The general list safety
threshold remains open. A [quotient dimension argument](quadratic-adaptive.md#from-local-ranks-to-a-quotient-equation)
charges each enlargement once. At the second named prime a [negative
curve test](mca-nef-alternative.md) raises the written half-rate
MCA first-failure floor to **314,030,001**.
The [block obstruction](mca-block-obstruction.md) rules out a
particular way of lowering the local charge by selecting sparse slices.

For two polynomial-size sets with one side of bounded additive
doubling, the [rich-line argument](paley-rich-partner.md) gives
written Paley cancellation for size product at least
$p^{5/8-1/7500}$. Lean verifies the extraction of a partner subset
with few differences. [Comparing square-root charts](paley-root-charts.md)
explains why matched triangles return the original character.
[Different charts](paley-oblique-roots.md) give simultaneous
estimates on restricted products. [Pair mixing](paley-pair-mixing.md)
treats unions of images of a common template, including examples
with near-minimal additive energy. [Map collisions](paley-map-collisions.md)
give a deterministic example and limits of the averaged pair argument.
General sparse Paley discrepancy
remains open.

**2026-12-12 · Half-rate list floor up by 33,067.**
At $n=2^{30}$ on every injective grid in a prime field with
$p\ge P_{\rm BLS}$ and every positive width, the [larger primary
family](paired-prices-half.md) and [weight-nine moment](nine-moment-half.md)
give a written first-failure floor of **350,666,825**. The latter
covers 189 multiplicity patterns. The two signed schedules check
441 grades and 9,311 integer contacts. The count leaves a margin of
$2822567780243103054388787965577383227$ below the minimum list
budget. The exact crossing and formalization remain open.

**2026-12-12 · Paley cycles through a reversible walk.**
The [walk construction](paley-walk-witness.md) gives a conditional
$O(m^{-2+\eta})$ bound on four-distinct-label square tests on
a bias-preserving restriction, for any fixed $\eta>0$. It permits
arbitrary slot factors over a common polynomial-degree field. For
larger balanced even grids the leading term is explained by paired
samples. Lean checks eight finite estimates. The arithmetic argument
uses rational truncated Vojta. Cancellation on the complement of
these tests remains open.

**2026-12-12 · Repriced half-rate supports and contact losses.**
The [combined arithmetic](repriced-half.md) raises the written
half-rate first-failure floor by 36,933 to **350,633,758** at
$n=2^{30}$ on all injective prime-field grids with $p\ge P_{\rm BLS}$
and positive width. The other three intervals are unchanged.

At 722 million agreements the [active factors](active-products.md)
have last degree at most three in aggregate. Two separate refinements
are [deletions by weight](residual-deletions.md) and
[charging misses at high contact](mixed-contact-defect.md).
Lean checks the integer losses and the numerical implications given
the local and layer estimates. [Pairing Taylor generators](sixteen-base.md)
also lowers several isolated charges. At the opposite end of the gap,
[paired half-fibres](coupled-half-fibres.md) require at least 47
high-rank fibres for an overflow at 549,453,955 BLS agreements.
The unrestricted first failure remains open.

**2026-12-12 · One degree allowance for the half-rate MCA factors.**
At $n=2^{30}$ on any injective grid, $p\ge P_{\rm BLS}$ and every
positive width, [the rescaled second jet and shared degree bound](mca-pooled-degrees.md)
give a written first-failure floor of **342,275,866**, up by 4,041.
The mixed primary and all twelve signed comparisons pass at
731,465,959 agreements. Lean checks the algebra and final price
implications. The matching failure is open.

**2026-12-12 · Paley products in one field of polynomial degree.**
Under rational truncated Vojta, [packing disjoint configurations](paley-packed-fields.md)
gives $O(m^{-s})$ for $2s$ by $2t$ samples, $s\le t$, on a
bias-preserving restriction, uniformly over lifts, fields of any
fixed polynomial degree bound and sample-dependent corrections of
fixed polynomial squarefree part. [Marked paths](paley-marked-paths.md)
save an additional power on four distinct sites. Nine finite Lean
lemmas and an exhaustive boundary check support the written proof.
The original-prime discrepancy bound remains open.

**2026-12-12 · Second named quarter-rate list ceiling down by 361.**
A [six-anchor witness](quarter-six-anchors.md) gives 2,147,487,650
distinct words at **771,741,023** errors. All 15 pair counts and
the exact multiplicity distribution were checked by enumeration.
The pair bound alone falls short. The higher overlaps recover
188,845 words, crossing the budget by 4,002. Reallocating these
modes cannot improve the gain. The lower end is unchanged.

**2026-12-12 · New half-rate list bounds and second-prime MCA safety.**
At length $2^{30}$ the [Newton comparison](newton-prices-half.md)
gives an independent written list first-failure floor of **350,574,125** on all
injective sponsor prime-field grids. The signed quotient argument gives
a stronger written bound. The [contact proof](newton-half.md#formal-boundary)
checks the weight-eight inversion and the direct message estimate in Lean.
The [Sylvester argument](newton-sylvester.md) bounds local charges
from coefficient minima. The global count uses 393 partitions and 387,349 local states.
Lean checks the [limiting quintic row](newton-quintic.md) under the stated
contact, factorization and tightness hypotheses.
The [two orientations](oriented-list.md) give formal first-failure
ceilings **524,287,997**, **524,287,981** and **524,287,977** on smooth
domains in the full field range, below $2^{255}$ and at the BLS
scalar prime, respectively. The larger written family still gives
smaller ceilings. No adjacent crossing follows.

At the second prime [several ordinary orders](mca-half-layers.md)
and [two slope equations](mca-mixed-slopes.md) give 314,000,001.
[Interpolation modulo one factor](mca-factor-quotient.md) raises the
written half-rate MCA first-failure floor to **314,020,001**.
The worst bill has 5,197,627 labels to spare. At the first prime the
[simultaneous critical-point tests](half-private-critical.md)
restrict three private classes but leave the successor case open.

For Paley the [exceptional-map bound](paley-all-map-gain.md) saves
a factor of the larger set size. For polynomial-sized inputs with
larger size at least $p^{1/4+\epsilon}$, the written argument gives
simultaneous cancellation for all nonidentity affine changes at
almost every pole. The identity is the unresolved case. Lean checks
the arithmetic reduction. The [signed transfer](paley-signed-ratio-transfer.md)
and [two-sided test](paley-auxiliary-ratio.md) give conditional
single-prime estimates. See also the [random-set obstruction](paley-ratio-rank-obstruction.md)
and the [limits of scaling](paley-optimal-scale.md). The
[planted example](paley-planted-identity.md) explains why complete
sum estimates alone leave room for the exceptional identity.
[Iterating square roots](paley-iterated-roots.md) gives cancellation for
all nonempty proper subproducts of the new signs. The full product
recovers the original discrepancy.

**2026-12-12 · Intersecting two spaces of local representatives.**
At $\lceil0.70177n\rceil$ agreements, [the half-rate MCA proof](mca-block-intersection.md)
gives fewer than $2^{28}n$ bad labels on any injective prime-field
grid, at every positive width. At length $2^{30}$ it gives a first-failure
floor of **320,222,025** already for $p\ge2^{170}$. The new steps
are the intersection of two local images, a quartic invariant and
successive elimination on a squarefree product. Lean checks the
dimension and counting lemmas given the geometric inputs. The exact
threshold and the larger BLS floor are unchanged.

**2026-12-12 · Projection and the residual fourth-order population.**
At 722,000,000 half-rate agreements a [single lower-order equation](compressed-eliminant.md)
captures one alternative. Its solutions and the other
[exceptional populations](eliminant-population.md) use less than 5%
of the minimum sponsor budget. An overflow forces a single regular
fourth-order factor with more than $2.95\cdot10^{37}$ residual
solutions. Lean checks the eliminant prices and aggregation from
degree estimates. [Moving tangent spaces](varying-secants.md) give
order obstructions at all four rates. The [half-rate quotient](quotient-escape.md)
has exact optima at three primes in its specified family. The
unrestricted first-failure intervals are unchanged.

**2026-12-12 · Signed cuts at half rate.**
For $n=2^{30}$, any injective grid over a prime field $p\ge P_{\rm BLS}$
and every positive width, [signed quotient cuts](signed-half.md)
and [a tighter local slope bound](weighted-curvature.md) raise the
written first-failure floor by 25,000 to **350,596,825**.
All 161 linear and 218 quadratic comparisons pass at 723,145,000
agreements. The exact threshold and formal proof remain open.

**2026-12-12 · Degree layers and signed quotients.**
The [sixteenth-rate tilted support](tilted-sixteenth.md) increases
the written first-failure floor to 869,444,372 for $n=2^{30}$ on all
injective prime-field grids with $p\ge P_{\rm BLS}$ and positive width.
At half rate [counting degree layers](hermite-layers.md) reduces the
common-factor caps from $(82,46,10)$ to $(60,24,6)$ for all
height-bounded multiplicity-40 list equations at the stated cutoff.
Lean checks the degree accounting and final numerical implications.
The full threshold and end-to-end Lean proof remain open.

**2026-12-12 · Signed cancellation past the correction threshold.**
The [global divisor list argument](paley-divisor-lists.md) uses
truncated Vojta and Dirichlet nonvanishing at the specified prime.
For arbitrary fixed lifts, a polynomial-degree field and a fixed
twist, it bounds the signed four-cycle contribution for every
fixed squarefree correction exponent below $24/5$. The counting
threshold is $4$. Longer cycles give restricted equidistribution.
The [finite Lean file](../../../ArkLib/Research/ProximityGap/Frontier/PaleyDivisorLists.lean)
checks the inversion and exponent arithmetic. The geometric and
analytic argument is written and conditional. Large corrections
still leave the unrestricted Paley problem open.

**2026-12-12 · One quotient for three local degrees.**
The [shared tangent quotient](half-slope-quotient.md) raises the
half-successor requirement outside four values to **29,826,145**
ramification units per triangle. Its discriminant argument rules out a
common quadratic identity. The written proof leaves the case of
dispersed ramification open. Lean checks algebra and counting steps.

**2026-12-12 · Moving spaces in list interpolation.**
The [secant proof](moving-secants.md) excludes simultaneous contact
equations of every multiplicity through orders 51, 90, 126 and 279
on explicit words on the dyadic sponsor grid. Lean checks the final
elimination and cutoff arithmetic given the geometric inputs.
[Counting the actual list on fibres](fibre-difference-rank.md)
forces rank at least two on 44 of 128 fibres for BLS half-rate
overflow at 549,453,955 agreements. For all injective grids
at $p\ge P_{\rm BLS}$ and positive width, the written first-failure
floors increase to [599,660,971 at quarter](grade-refund-quarter.md)
and [763,069,667 at eighth](hermite-eighth.md).
The exact crossings remain open.

**2026-12-12 · Exact sizes and a limit on reallocating sites.**
The [quarter-rate selections](quarter-locator-reweighting.md) give
1,074,017,513 and 2,147,714,487 distinct words at the same error
counts. Both minimum gains are optimal even after redistributing
sites and keeping any over-budget subfamily of those selections.
The new counts use all triple and quadruple overlaps. The
[Lean argument](../../../ArkLib/Research/ProximityGap/Frontier/QuarterExactUnion.lean)
checks the identities and allocation bound given the finite census
and exclusivity assumptions. The full list thresholds remain open.

**2026-12-12 · Ramification outside four target values.**
At the first-prime half-rate successor, every required triangle pencil
has [at least five branch values](half-branch-escape.md). At least
25,565,277 units of ramification lie outside any four values, and
their fibers contain at least 156,587,343 unramified sites. The proof
is written with Lean checks of coefficient and counting steps.
The case of many distinct branch values remains open.

**2026-12-12 · A degree-24 comparison at quarter rate.**
Counting the [omitted ordinate powers](grade-refund-quarter.md)
raises the written first-failure lower bound to 599,660,336
at $n=2^{30}$ over any injective prime-field grid with
$p\ge P_{\rm BLS}$ and positive width. The exact verifier covers
49 grades, 37 contact values, 87,828 cofactor checks and 670
population cases. The crossing and complete Lean proof remain open.

**2026-12-12 · Two more Hermite list bounds.**
At length $2^{30}$ and prime $p\ge P_{\rm BLS}$, arbitrary injective
grids and positive widths, the written first-failure floors rise to
[763,069,666 at eighth](hermite-eighth.md) and
[869,444,365 at sixteenth](hermite-sixteenth.md).
The direct verifiers check 2,573 and 9,516 terminal cases respectively.
The multiplicities on trajectories away from the removed factors
survive without dividing the local order estimate by those factors.
Neither exact crossing has been established.

**2026-12-12 · Short progressions at more offsets.**
A [character on principal units](paley-principal-units.md) removes
the denominator loss from the conditional Paley operator estimate.
For $p^\epsilon\le H\le p^{1/4}$ this treats order $H^{3-2\kappa}$
offsets at slope one, for fixed $0<\kappa<1/2$. It also gives a
family of center pairs that work simultaneously for every slope
above length $p^{1/6+\epsilon}$. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPrincipalUnits.lean)
checks the finite character identities and the balance inequality.
The analytic step uses external Dirichlet nonvanishing.

**2026-12-12 · Keeping free contact in Hermite interpolation.**
The [determinant estimate](hermite-trajectory-rank.md) gives small
independent equations with multiplicity on the actual list while
retaining the local contact used after division. At length $2^{30}$
on injective prime-field grids with $p\ge P_{\rm BLS}$ and positive
width, the written first-failure lower bounds rise to
[350,571,825 at half](hermite-half.md) and
[599,645,325 at quarter](priced-quarter.md). The latter uses an extra
order bound on a cubic coefficient. Exact replays passed. Lean checks
the complementary minor identity, derivative count and numerical
implications with supplied inputs. The full proof and the exact
crossings remain open.

**2026-12-12 · Critical points and Fourier minors at the first prime.**
[Counting the private grid sites](half-successor-critical-points.md)
raises the required total off zero and infinity to 268,435,441 distinct
critical points per half-rate triangle. [Four Fourier columns](split-pencil-gram.md)
give an index sum at most 93,359,999 at half and quarter rate, and a
plane Wronskian requires 89,478,478 distinct off-grid critical points
away from the boundary at quarter rate. The arguments are written.
Lean checks component inequalities. Both existence tests remain open.

**2026-12-12 · Correction threshold for arbitrary rational lifts.**
Under external truncated Vojta, [all rational grids](paley-correction-budget.md)
of minimum side $m$ satisfy a field-degree obstruction. For even sample
lengths $h,k\ge2$, explaining a fixed proportion by one twist and
one number field needs degree larger than any fixed power of $m$,
even with sample-dependent corrections of squarefree part $\le m^C$
for fixed $C<hk$. At $C=hk$ degree one can suffice. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCorrectionBudget.lean)
checks amplification and five related finite steps. The geometric
deduction is written. The original modular sign still needs cancellation.

**2026-12-12 · Sharp four-site concentration for rational Paley lifts.**
On a bias-preserving restriction of size $m$ per side, at most $46/m$
of ordered four-cycles can have squarefree part at most $m^C$ after
a common rational twist. The [sparse graph argument](paley-four-odd.md)
uses external truncated Vojta and takes $C$ fixed before restriction.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyFourOdd.lean)
checks eight finite steps. The probe checked all 4,194,258 cluster
choices. The upper bound for the prescribed Legendre sign stays open.

**2026-12-12 · Sextic moments, moving pencils and trace coefficients.**
The [December arithmetic assessment](december-arithmetic-transfer.md)
gives conditional cancellation for prescribed Paley libraries over
fields of bounded degree. The [uniform twist proof](paley-uniform-twist-grid.md)
uses degree six at every moment order. Independent [changes of lift](paley-lift-obstruction.md)
explain why a single exceptional prime remains a problem.
Lean checks the finite projection count and the integer moment expansion
under explicit inputs. Separate [exceptional pole bounds](paley-projective-poles.md)
work at a fixed prime. The [five-point proof](paley-joint-endpoints.md)
lowers the exponent for a strict signed Hasse gap from $7/20$ to
$9/28$ with a logarithmic factor. The trace argument is written.
It allows full bias when the other side is $o(\sqrt p)$.

At the first prime the [quarter](quarter-static-velocities.md) and
[half](half-quartet-velocities.md) successor pencils require predictor
degree plus errors at least 33,554,431 and 134,217,721, respectively.
Lean checks the polynomial kernel used in both arguments.
At half rate [the tangent map](half-critical-count.md) also forces
at least 134,217,717 distinct critical points outside the grid and
the two boundary sites.
[Projected supports](quarter-projected-packing.md) give a separate
restriction. The [two-anchor construction](mca-dual-prime.md) reduces
the half-rate failure ceiling to 520,092,587 outside fewer than
$2^{120}$ primes in its stated range. The
[quarter-rate interval](quarter-interval.md) extends an existing
construction. The endpoint arguments are written.

[Trace reconstruction](trace-half.md) gives an independent half-rate
list bound with formal local contact and second-moment steps.
Lean also checks [all six length bands](trace-bands.md) on the
polynomial blocks used in the stronger simultaneous schedule.
The [sharp asymptotic](general-extra-agreements-sharp.md) covers
bounded-index grids, outside the designated large-prime range.
The exact list and MCA crossings remain open.

**2026-12-12 · Intersecting Paley progressions at a single prime.**
Under the external all-modulus Dirichlet nonvanishing input, a
[common Fourier frequency](paley-common-frequency.md) gives power
savings for arbitrary steps at lengths $m,n\ge p^\epsilon$ when
$mn\min(m,n)\ge p^{1/2+\epsilon}$, with arbitrary vertex weights
in the operator estimate. For polynomial phases of fixed degree
$mn\ge p^{1/4+\epsilon}$ suffices. Both conclusions require a common
point. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCommonFrequency.lean)
checks seven finite steps. The analytic proof is written.

**2026-12-12 · Simultaneous list interpolation and two-fibre constructions.**
The [release review](december-list-transfer.md) led to counting
conditions on the same hit set. [All nineteen grades](priced-half.md)
give a written first failure of at least **350,543,836** at half
rate, up 8,609. [Splitting the common roots](named-two-fibres.md)
gives written half-rate ceilings **494,925,579** and **494,927,053**
on the two named primes. The [entropy calculation](entropy-jets.md)
determines the leading constant for the local test. With
[discounted derivative weights](discounted-jets.md) a common
equation exists even at 549,453,955 agreements. Lean checks the
moment averaging and thin-column inequalities. The asymptotics,
rank calculations and numerical improvements are written proofs.
The unrestricted crossing remains open.

**2026-12-12 · Both half-rate pencils must be indecomposable.**
At the first prime and 268,435,457 errors, the [moving fourth set of
contacts](half-successor-log-tangent.md) rules out outer degrees three
and five for every triangle with distinct overlaps. The proof works over
the algebraic closure. It leaves the indecomposable pair case open.
Lean checks eight component lemmas. The field and ramification arguments
are written, with finite controls for all three overlap patterns.

**2026-12-12 · A degree obstruction for lifting Paley squares.**
Using the external truncated Vojta inequality, [odd valuations](paley-odd-boundary.md)
give a sharp $O(m^{-t})$ concentration estimate on a bias-preserving
restriction of every polynomial-size rectangle, for every choice of
rational representatives. Even allowing small rational factors, lifting
a fixed proportion of the modular square products into one number
field requires degree $\gg m^t$. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyOddBoundary.lean)
checks seven finite steps. The geometric argument is conditional.
Cancellation for the specified quadratic character remains open.

**2026-12-12 · Direct failure throughout the prime window.**
Using one more polynomial than the budget in the padded divided difference
gives [four MCA failure counts](prime-window-transfer.md) at length $2^{30}$
for every smooth domain, every positive interleaving width and every
finite field of size at most $2^{181}$. In rate order from half through
sixteenth they are 486,539,265, 780,140,545, 914,358,273 and 994,050,049.
The quarter, eighth and sixteenth bounds extend respectively to
$2^{223}$, $2^{192}$ and $2^{210}$. At inclusive degree $2^{27}$ the
extra dimension buys the final site of the reserved fiber. The resulting
threshold bound is $109/128$ without any exceptions or analytic input. The two named benchmarks are below the cutoff but already have
[stronger individual bounds](full-prize-review.md#earlier-joint-lean-bracket-and-named-benchmark-fields).
The BLS scalar field and larger sponsor fields exceed the cutoff.

**2026-12-12 · Counting exceptional primes and correcting jet packets.**
[Prime windows](prime-window-transfer.md) gives an unconditional Lean
bound on exceptional primes. With two explicit theta estimates, over 90%
of splitting primes in $[2^{180},2^{181}]$ have MCA threshold at most
$55/64$ for degree at most $2^{27}$ and tolerance $2^{-128}$. A uniform
psi estimate also suffices for the near-capacity family. Both analytic
routes remain external. Separately, the [syndrome test](syndrome-depth.md#exact-width-and-robustness-over-any-finite-field)
works over all finite fields when $m+n-k\ge2e$, for positive list budget
and $e<n-k$. The new Lean decoder tolerates unknown packet damage under
its dimension and depth conditions.

**2026-12-12 · Half-rate MCA with more local multiples.**
[Enlarging the multiplier space](mca-packet-projection.md) before
projection gives $M<2^{35}n$ at 70.2444% agreement on every injective
prime-field grid at every positive width. At length $2^{30}$ the
written first-failure floors are **319,498,323**, **319,509,919** and
**319,510,080** for primes at least $2^{178},2^{195},2^{201}$ respectively.
Two probes check the arithmetic. Lean checks the projection inequality
and the changes to the row counts given the layer dimensions.

**2026-12-12 · Joint hit orders and a smaller Hankel charge.**
The [half-rate written proof](simultaneous-half.md) gives first failure
at least 350,535,227 and the [quarter-rate proof](base-point-quarter.md)
gives at least 599,597,625. Both cover all injective grids of length
$2^{30}$, positive widths and primes at least $P_{\rm BLS}$.
Lean checks [joint order arithmetic](../../../ArkLib/Research/ProximityGap/Frontier/JointHitOrders.lean)
and the [stopped comparison](../../../ArkLib/Research/ProximityGap/Frontier/BandedQuotient.lean)
for supplied inputs. The geometric and numerical arguments are written.
[Shared anchor roots](list-pair-tails.md) give a separate restriction
on over-budget lists. The exact boundaries remain open.

**2026-12-12 · Two quarter-rate MCA bounds.**
At the second prime, [dividing each translated coefficient](mca-center-layers.md)
and testing common factors at several orders raises the written first-failure
floor to **535,950,001** for any injective grid and every positive width.
The integer replay covers 1,628 intervals. At the first prime a
[joint dyadic norm](dyadic-joint-norm.md) bounds the sum of ramification
indices at zero and infinity by **98,539,602** for a putative successor
pencil. Lean checks the translated row count, the norm comparison and
the first-prime arithmetic. Both general thresholds remain open.

**2026-12-12 · A direct Lean test for oversized lists.**
[`SyndromeDepth.production`](../../../ArkLib/Research/ProximityGap/Frontier/SyndromeList.lean)
characterizes failure of the $2^{-128}$ budget at each error count
$e<n-k$ on every injective grid of length $2^{30}$ over every
finite field of size at least $2^{128}$, at all positive widths.
Count [minimal supports on short intersections](syndrome-depth.md)
of at most $2e-r+1$ spans with $r=n-k$. The formal proof does
not calculate the production maximum.

[Averaging punctures](shift-half.md) raises the written first-failure
floor to 350,504,916 at half rate and reduces the next test to
3,376 supports. [Contact-dependent orders](refined-eighth.md) raise the written
first-failure floor to 763,069,245 at eighth rate. [Pair products](list-pair-products.md)
give necessary growth bounds at the four common construction
agreement counts. None of the four crossings is determined.

**2026-12-12 · Recovering a partition of the three fibres.**
At the first-prime quarter-rate successor, for a fixed union of
805,306,362 sites, [Lean proves uniqueness](quarter-partition-interpolation.md)
if the two scaled Wronskians have a common factor leaving degree
at most **178,956,969** on each side. The [tangent argument](quarter-cubic-tangent.md)
needs only 345,131,296 units of common ramification. The [Cauchy test](quarter-cauchy-ramification.md)
and [Frobenius level](quarter-union-level.md) give further restrictions.
The latter arguments are written. The existence of a qualifying
union and pencil is still open.

**2026-12-12 · List sizes near dimension and Paley products.**
For all four rates and positive widths, [six-error descent](six-error-descent.md)
bounds the list at $k+3$ by $O(P(\log(n)/n^3+1/p^2))$ for $4\mid n$
and $n\mid p-1$, where $P=\binom n{k+1}/n$. A [pencil argument](general-extra-agreements.md)
gives the leading constant at $k+d$ when $d\ge2$ is fixed,
$n=o(p)$ and $p^{d-1/2}=o(n^d)$. These are written estimates.
For arbitrary polynomial-size Paley sets, [isolated product equalities](paley-isolated-products.md)
retain an excess forced by any subpower bias. The [sixth moment](paley-product-upper.md)
has a Lean convolution proof given the incidence input. The quadratic
character at small scales remains uncontrolled.

**2026-12-12 · Half-rate linear Grand MCA at 70.245% agreement.**
[Removing a single solution graph](mca-residual-quotient.md) gives a
weighted hit inequality for every witness. On any injective prime-field
grid, $k\le n/2$, at every positive width, the written bound is
$M<2^{35}n$ at $\lceil14049n/20000\rceil$ hits. At $n=2^{30}$ and
$p\ge2^{178}$ this gives first failure at least **319,491,880**.
Lean checks the summation, degree-six comparison and budget implications.
The geometry remains written. Two programs check the finite inequalities.

**2026-12-12 · Paley matrices on rational templates of exponential height.**
Using the December 12 Vojta and Dedekind zeta results as external inputs,
[the square-product estimate](paley-square-fibers.md) gives a power
saving for $P^\lambda$ prescribed pairs of sizes at least $P^\epsilon$
and heights up to $\exp(P^\alpha)$ whenever
$\lambda+\alpha<1/2$. It allows a power-saving exceptional set of
primes in $[P,2P]$. Lean checks seven finite steps. The geometric
and analytic arguments remain written, and the result is conditional.

**2026-12-12 · A fixed gap for signed rectangles at area $0.4p$.**
[Counting projectivities](paley-rich-projectivities.md) removes the
logarithm in the four-site trace estimate below. For any sets of sizes
$m\sim\sqrt p/5$, $n\sim2\sqrt p$ and both vertex signings the written
argument gives $\limsup\Delta<0.99966$. More generally the cross-ratio
collision count is at most $265m^6$ for $m\le\sqrt p$. Lean checks
finite steps including the summation from the rich-map estimate.
The curve argument and trace distribution remain external. The general
Paley conjecture remains open.

**2026-12-12 · A gap below full signed bias.**
For arbitrary $p^{7/20+\epsilon}\le m\le\sqrt p$ rows, the
[four-site trace estimate](paley-trace-endpoints.md) gives
$n\Delta^4\le\sqrt p(2-c(m^2/(p\log p))^{2/3})$ with an absolute
$c>0$. This rules out full bias for $m\sim\sqrt p/5$ and
$n=\lfloor2\sqrt p\rfloor$ even with both vertex signings.
Lean checks the finite normalization and transfer inequalities.
The elliptic and incidence inputs are external. The bound permits
full bias for two smaller sets.

**2026-12-12 · Short intersections and three tighter list bounds.**
At $n=2^{30}$ over prime fields $p\ge P_{\rm BLS}$ the new written
first-failure floors are [350,504,290](short-half.md),
[599,590,325](twenty-nine-quarter.md) and [869,444,254](dual-sixteenth.md)
at half, quarter and sixteenth rate. They apply to every injective grid
and every positive width. The [eighth-rate result](stopped-eighth.md)
remains 763,053,026. All four exact crossings are open.

[Short syndrome intersections](syndrome-depth.md) give a decision
test with Lean proofs of the abstract rank and separation steps.
At the next half-rate integer the written test needs at most 72,741
spans. The [terminal-plane estimate](short-syndrome-plane.md)
and [compatible deformations](list-deformation-line.md) give
separate reductions to lines. [Polynomial Pell equations](list-square-classes.md)
bound the sizes of individual square classes, with a
[sharp BLS coset result](list-square-fifteen.md).

**2026-12-12 · Two extra agreements and partial fibers.**
At all four rates on cosets of order $n\mid p-1$, the written
[list bound at $k+2$](four-error-degree-descent.md) is
$O(P(n^{-5/3}+1/p))$ at every width, where $P=\binom n{k+1}/n$.
The product and sum construction matches it up to constants for
$p\le n^{5/3}$. Lean checks the arithmetic of the curve iteration.
For first-prime quarter-rate MCA, the
[partial-fiber restriction](quarter-partial-concentration.md)
excludes three branch values for the required rational map at
**447,392,428 through 449,088,962** errors.
[Outer degrees five and six](quarter-partial-monodromy.md) impose
alternating or symmetric monodromy after dividing out the specified
inner symmetries. Lean checks the numerical and support inequalities.
The geometric implications are written, and these restrictions leave
the unrestricted thresholds open.

**2026-12-12 · Signed Paley bounds on participating rows.**
[Mixed energy](paley-mixed-participation.md) bounds the original
signed matrix on rows with many shared differences. The overlap
inequality is proved in Lean. At near square-root size,
[all nonzero paired-ratio shifts](paley-all-shifts.md) reduce to
a short list of [quadratic rules](paley-ratio-rules.md).
These written reductions leave arbitrary-set cancellation open.

**2026-12-12 · A mixed bound on second and third jets at quarter rate.**
The [new Taylor calculation](mca-quarter-mixed.md) raises the written
Grand MCA first-failure lower bound from **588,088,325** to **588,098,623**
at length $2^{30}$ over prime fields of order at least the BLS scalar
prime. The comparison uses the maximum of $2j+3\ell$ on the factor
itself. Two integer calculations agree on the limiting numerator and its
sign change at one fewer agreement. This does not decide the next error.

**2026-12-12 · Half-rate Grand MCA failures and scalar curves.**
At length $2^{30}$ and every positive width [Lean verifies the weighted
pole construction](mca-pole.md) on smooth domains. The half-rate first
failure is at most **520,093,680** for $q<2^{256}$, **520,093,656** for
$q\le2^{255}$ and **520,093,649** for $q\le P_{\rm BLS}$. The finer
sorted bounds remain written. A [weighted hit count](mca-signed-hits.md)
gives a sharp bound on strict assignments in the stated coefficient class.
[Constant covers](mca-constant-cover.md) and [Euler characteristics of
fibres](mca-surface-rows.md) give a written bound linear in value degree
per unit total degree. At BLS the latter excludes equations through
degree **5,551,489,667,142,660,843** covering $B+1$ bad labels. Lean
checks the counting inequalities. The geometric proof and the problem of
forcing an equation are separate from the half-rate failure theorem.

**2026-12-12 · Three more list bounds at length $2^{30}$.**
For every positive width on injective grids over $p\ge P_{\rm BLS}$,
the written first-failure floors are
[599,498,970 at quarter rate](thirty-quarter.md),
[763,053,026 at eighth rate](stopped-eighth.md) and
[869,434,278 at sixteenth rate](retained-sixteenth.md). The
[stopped comparison](stopped-quotient.md) has Lean lemmas for the
finite contact range and the endpoint envelope, with ranks and
numerical tests supplied separately.

[Multiplicative power classes](list-power-classes.md) give necessary
conditions one agreement beyond each construction. At sixteenth
rate on BLS the [order-512 Laurent families](bls-laurent-512.md)
have a restricted cutoff of 1,002,438,657 errors. The unrestricted
crossing remains open.

**2026-12-12 · List decoding at all widths and the second-prime MCA count.**
[Staircase interpolation](staircase-lists.md) raises the four
length-$2^{30}$ list floors for $P_{\rm BLS}\le p<2^{255}$ to
**344,871,287**, **591,291,302**, **753,992,956** and **860,761,349**.
The second set of profiles covers $2^{255}\le p<2^{256}$.
The [scalar-to-width theorem](smooth-width-all-rates.md) applies to
every smooth length when $q\le 2^{340\cdot 2^{120}}$.
At the second designated prime the [moving-center argument](mca-moving-center.md)
raises the written quarter-rate MCA first-failure floor to **535,900,001**.
Lean checks its deficient-head count. The tangent geometry remains written.

**2026-12-12 · Split pencils and Paley character tests.**
A [ramification count](quarter-branch-concentration.md) rules out
three branch values at the first-prime quarter-rate candidate. At least
**8,350,693** units of ramification must lie outside any three values.
The [Paley pencil comparison](paley-pencil-twists.md) identifies the
square classes that can sustain a signed correlation under polynomial
twists. A [prediction bound](paley-pencil-prediction.md) also charges
for identifying the incident neighbors. Lean checks the cycle arithmetic and the box energy calculation.
The curve argument and character estimates are written proofs. Existence
of the split pencil and general Paley cancellation remain open.

**2026-12-12 · More budgets at one extra agreement.**
[Dyadic stabilizer descent](dyadic-stabilizer-punctures.md) proves the
first failing list count is $n-k-1$ at each of the four rates for
$P2^{-c l^2/\log_2 l}\le B<P$ where $P=\binom n{k+1}/n$,
$l=\log_2 n$, $c>0$ is sufficiently small and $n$ sufficiently large.
The proof covers every received word at every positive width over
admissible prime fields. A [variant for smaller fields](dyadic-stabilizer-all-fields.md)
gives a weaker list estimate. Lean verifies the counting recurrence.
The geometric argument and the threshold application remain written.
This interval misses the designated $2^{30}$ benchmarks.

**2026-12-12 · Stopped comparisons and a second discriminant coefficient.**
On every injective grid of length $2^{30}$ at every positive width
over primes $p\ge P_{\rm BLS}$, the written first-failure floors are
[350,504,070 at half rate](stopped-half.md) and
[599,468,200 at quarter rate](second-trace.md).
At half rate three comparisons retain exact local ranks.
At quarter rate the second coefficient forces divisibility of a
discriminant by the fifth power of the residual ordinate product.
The replay covers 543 terminal cases including fifteen special cases.
The unrestricted threshold remains open at each rate.

**2026-12-12 · Half-rate contact and restricted constructions.**
The [written half-rate floor](stronger-linear-half.md) is **350,496,588**
for every positive width and injective grid of length $2^{30}$ over
$p\ge P_{\rm BLS}$. A two-preimage bound replaces a failed injection.
The [stopped comparison](stopped-quotient.md) separately keeps the last
local rank and has a Lean proof of the dimension implication.
[Two weight-thirteen cubics](top-cubic-hit.md) admit a common
quarter-rate contact bound.

At the BLS scalar prime, the [fixed half-rate pole family](bls-opposite-separation.md)
has optimal gain 131, and the [order-256 Laurent family](bls-laurent-256.md)
at eighth rate first fails at 931,135,489 errors under the stated
parameter restrictions. Neither determines an unrestricted crossing.
[Moving poles](moving-poles.md) and [separated cosets](separated-cosets.md)
constrain proposed descriptions of large lists.

**2026-12-12 · Quadratic Taylor graphs at quarter rate.**
The [written first-failure floor](quadratic-trace.md) is **599,408,703**
on injective grids of length $2^{30}$ at every positive width for
$p\ge P_{\rm BLS}$. The arithmetic replay covers 604 terminal cases.
[HankelMultiplicity.shifted](../../../ArkLib/Research/ProximityGap/Frontier/HankelMultiplicity.lean)
proves the recurrence-to-ideal-power implication in Lean. The
[nonvanishing test](amplified-hankel.md) and the count with separate
pole orders remain written proofs. The exact threshold is open.

**2026-12-12 · Eliminating the last derivative in Grand MCA.**
At quarter rate the [written first-failure floor](mca-quarter-cleared.md)
reaches **588,088,325** for length $2^{30}$ on injective grids over
primes at least the BLS scalar prime, at every positive width.
Eliminating the third derivative on the regular locus permits 25 times
the local interpolation order for two degree-eleven cases. The certificate
covers 64,360 triples and 579 signed orders. The threshold remains open.

**2026-12-12 · Two extra budgets at rate one eighth and an odd-exponent boundary.**
At length $2^{30}$ the [saturated two-head count](saturated-all-dimensions.md)
gives first failure **581,610,156** at both **1,163,220,312** and
**1,163,220,313**. The [even-exponent proof](saturated-dyadic-supplement.md)
extends the count through the stated interval for every dimension from two
to $(n+2)/3$. At odd exponents the [first budget](margin-one.md)
depends on split locators, and the [second budget](margin-one-second.md)
has first failure $(5n+20)/12$ at quarter rate. A
[projective test](margin-one-projective.md) treats the smaller rates.
Lean verifies the occupancy, tight-pair and intersection arguments.
The extraction and operational applications are written proofs.

**2026-12-12 · Restrictions on list and Paley counterexamples.**
The [short annihilator argument](short-apolar-lists.md) and its
[height refinement](short-apolar-height-transfer.md) give a restricted
threshold at two extra agreements in a large-characteristic window.
[Resampling](short-apolar-resampling.md) extends the result to degree
$n^\beta$ for each fixed $0<\beta<2/9$.
For Paley, [pencils in the pair plane](paley-pencil-variance.md) turn
persistent bias into two approximate eigenvectors on a large subrectangle
above exponent $1/3$. Lean verifies the signed variance and local transfer
lemmas. The [resampling estimates](paley-pencil-resampling.md) leave
cancellation at the original center open.

**2026-12-12 · Projected coefficients at quarter rate.**
At length $2^{30}$, the [written list first-failure floor](long-quarter.md)
is **599,398,454** on all injective grids at every positive width
over primes at least the BLS scalar prime. The joint replay includes
6,190 [Newton calculations](newton-quarter.md) at lengths four
through nine. [Graded site orders](graded-hit-orders.md) use a
second moment of 0.1953 for the selected high-contact words.
The exact list threshold is open.

**2026-12-12 · Quarter-rate heights.**
Changing the heights in [the joint interval proof](mca-quarter-intervals.md)
adds 8,000 errors to the written lower bound, now **588,084,825**.
For the degree-eleven corner the same note excludes every jet-degree cap
and nonnegative integer slope at 485,655,000 agreements when the height is
at least 185,665 and the other caps and offset stay fixed.

**2026-12-12 · Leading coefficients and four Taylor graph caps.**
At length $2^{30}$ over primes at least the BLS scalar prime, the
[half-rate](height-half.md) and [quarter-rate](graph-quarter.md) written
first-failure floors reach **350,492,500** and **599,397,699** on
injective grids at every positive width. The former uses two slopes
for extra interpolation orders. The latter keeps a quadratic of low
graded degree. [A cubic coefficient](cubic-hit-moment.md) separately
bounds solutions of high contact. [Coset moments](sixteenth-coset-moments.md)
bound a single class at sixteenth rate under centre restrictions.
The exact thresholds remain open.

**2026-12-12 · Two interval caps at quarter rate.**
The [joint Taylor calculation](mca-quarter-intervals.md) raises the
written first-failure floor to **588,076,825** on injective grids of
length $2^{30}$ over primes at least the BLS scalar prime, at every
positive width and tolerance $2^{-128}$. It separates two possible
degrees in the last pair of jet variables. The checks cover 64,360
triples, 578 signed orders and two fixed choices of caps where all
nonnegative integer slopes fail.

**2026-12-12 · The second scalar derivative.**
For any degree-$j$ integral plane curve of value degree $d\ge2$,
[the curvature argument](mca-scalar-curvature.md) bounds the number
of polynomial witnesses at $k+\gamma n$ agreements by $O(d^2j/\gamma)$
in the stated characteristic range. A quarter-rate example gives $2j$
nonjoint witnesses already at $d=3$. The written proof and exact tests
give necessary ranks at all four BLS test points. Forcing a small
covering equation there remains open.

**2026-12-12 · Concentrated hits at quarter rate.**
The [written first-failure floor](vertical-quarter.md) reaches
**599,397,269** at length $2^{30}$ on injective grids at every
positive width over primes at least the BLS scalar prime. At low
graded degree, high contact forces a large second moment of the
agreement probabilities. Lean checks the numerical inequalities
given the contact estimates. [A separate half-rate argument](linear-hit-moment.md)
bounds the population of one linear factor with its stated
regularity and degree hypotheses.

**2026-12-12 · Vertical factors and minimum-norm orders.**
The [half-rate certificate](vertical-half.md) raises the written
first-failure floor to **350,471,933** at length $2^{30}$ over
primes at least the BLS scalar prime. At quarter rate,
[third-order interpolation](third-moment-orders.md) bounds a
population with concentrated hits. Its squarefree application uses
a Lean bound given two contact inequalities and a discriminant
budget. A [Laurent obstruction](common-laurent-lists.md) bounds
patterns shared by 31 primes in all four rows.

**2026-12-12 · Triangular contact at order three in Lean.**
At length $2^{30}$ on every injective grid over a prime field with
$p\ge P_{\rm BLS}$, [all-width list bounds](triangular-three.md)
raise the four first-failure floors to **344,852,781**, **591,253,866**,
**753,963,567** and **860,726,178**. At $p\ge2^{255}$ they reach
**344,919,094**, **591,345,957**, **754,031,694** and **860,784,865**.
For $p<2^{256}$ the [operational interval](../../../ArkLib/Research/ProximityGap/Frontier/TriangularListBracket.lean)
combines the applicable bounds with existing failures on the same smooth grid.
The [order-four local and stacked rank bounds](triangular-rank.md)
are also in Lean. Applying the sharper order-four geometry globally
remains separate work.

**2026-12-12 · Plane curves and quarter-rate degree splits.**
A [plane curve through bad labels and message values](mca-plane-population.md)
either admits a derivative cut or comes from a family of polynomials.
For equations quadratic in the value, the discriminant also bounds
how many labels make a polynomial square. Separately, the [quarter-rate
comparison](mca-quarter-slopes.md) gains 145,000 errors at length
$2^{30}$, through **587,941,824** on injective grids over primes at
least the BLS scalar prime at every positive width and tolerance
$2^{-128}$. Both proofs are written, with exact computational checks.

**2026-12-12 · Grand list bounds using two multiplicities.**
The [half-rate written proof](mixed-half.md) raises the first
failure floor to **350,468,087** for injective grids of length
$2^{30}$ over primes at least the BLS scalar prime, at every
positive width. The local two-scale estimate and the global shift
are Lean checked given the valuation identities and degree budget.
The [separate quadratic population bound](tight-quadratics.md)
uses a Lean lemma for rounding a minimum-norm distribution on hits.
[Compatible exchanges](compatible-exchanges.md) enlarge the exact
first-failure intervals at lengths 64 and 128. The exact sponsor
crossing remains open.

**2026-12-12 · Keeping the interval bound through division.**
At $n=2^{30}$ and rate $1/16$, [bounding the two highest jet exponents](mca-sixteenth-interval.md)
already at the primary stage proves written MCA safety through
**859,957,824** errors. This improves the previous bound by 425,000
on any injective grid over a prime at least the BLS scalar prime,
at positive width and tolerance $2^{-128}$. A separate summation
checks all 19,986 distinct removal counts. The proof also records
why testing just the two extreme jet degrees can miss an obstruction.

**2026-12-12 · Smooth MCA deformations and conditional Paley partners.**
A [smooth-grid construction](mca-smooth-line.md) realizes one line
of compatible degree-at-most-$k$ deformations on $B+1$ rows at all
four rates through $k+64$ hits for the specified dyadic lifts. It
does not supply an MCA safety theorem.
The [adaptive Paley estimate](paley-dictionary.md) uses a finite
set of candidates for the conditional law of the second anchor.
For a [uniformly random common partner set](paley-common-posteriors.md)
of size $p^{α+o(1)}$, $1/3<α<1/2$, with high probability every
$o(p)$ such candidates give mean error tending to one for every
disjoint anchor set of the same size. Lean checks finite moment
and collision inequalities. The asymptotic arguments are written.

**2026-12-12 · Four generators at quarter rate.**
At $n=2^{30}$ a [weighted filtration of the terminal equations](mca-fourth-filtration.md)
improves written Grand MCA safety to **587,796,824** errors on all
injective grids over primes at least the BLS scalar prime, at positive
width and tolerance $2^{-128}$. The key degree estimate uses 42,616
simple points for the most expensive case. The arithmetic verifier
covers 74,847 possible triples. The estimate and the reduction to
these cases are written proofs.

**2026-12-12 · Grand list bounds from shifted discriminants.**
The [written quarter-rate floor](shifted-quarter.md) on injective
grids of length $2^{30}$ over primes at least the BLS scalar prime
reaches **599,396,684**. Lean verifies the two shifted sums and
the price comparison under their valuation, height and rank inputs.
The [reciprocal series calculation](reciprocal-top.md) gives a
general description of top column relations. Separately the
[order-512 exclusion](named-cubic-stabilizer.md) bounds the shift
stabilizer of nonfibre messages at the two named cubic centres.

**2026-12-12 · An extra exponent bound at eighth rate.**
The [interval rank calculation](taylor-intervals.md) supplies an
integral pivot for a third-order Taylor image with six simultaneous
bounds. At length $2^{30}$ the [signed comparison](mca-interval-minor.md)
uses separate auxiliary bounds for the two possible maxima of $j+2l$.
It proves safety through **751,506,824** errors, up 30,000, for any
injective grid over a prime at least the BLS scalar prime, positive
width and tolerance $2^{-128}$. This is a written proof with exact
arithmetic checks. The first failed formula and a counterexample
appear in the rank calculation.

**2026-12-12 · Counting singular witnesses and using both pole fibres at half rate.**
For $n=2^{30}$ and tolerance $2^{-128}$, a [small third-order equation
on exceptional surfaces](mca-small-surfaces.md) proves safety through
**342,271,824** errors on injective grids over primes at least the BLS
scalar prime. The verification includes 247,108 choices of factor
degrees. At BLS itself, [using both cancelled poles](mca-pole-derivative.md)
gives failure by **520,091,245** errors on every smooth grid of that
length. A single phase provides enough labels after 1,710 shifts at
each pole. Both written bounds apply to every positive width. The gap
between them is open.

**2026-12-12 · Grand list cubics and restricted lists.**
At eighth rate the [written first-failure floor](final-eighth.md)
reaches **763,031,255** on injective grids of length $2^{30}$ over
primes at least the BLS scalar prime. A separate [population test](occupied-sites.md)
uses a common separant factor. Lean checks its integer inequalities
under explicit contact and moment bounds. On the multiplicative
subgroup the [rational centre calculation](extra-root-centres.md)
gives exact maxima of 3, 5, 3 and 1 at the stated thresholds.
The [finite-field estimates](finite-field-punctures.md) include a
3,142,144-site bound for projectivities outside the two scaling families.

**2026-12-12 · Two scalar heights for the same remaining MCA equation.**
At length $2^{30}$, every positive width and tolerance $2^{-128}$,
the [eighth-rate](mca-eighth-minor.md) and
[sixteenth-rate](mca-sixteenth-minor.md) proofs give safety through
**751,476,824** and **859,532,824** errors on every injective grid over
a prime field at least as large as the BLS scalar field. They use
ordinary evaluations in the determinant and reserve the degree of the
last factor before charging previous removals. The verifiers include
cases where either fixed height fails on its own. The geometry and
both endpoints are written results.

**2026-12-12 · Two Grand list bounds and a finite-field inverse.**
At length $2^{30}$ over primes at least the BLS scalar prime the
written floors on injective grids reach **350,453,407** at
[half rate](reduced-half.md) and **599,372,404** at
[quarter rate](weighted-quarter.md). Lean verifies inequalities for
discriminant valuations and local rank costs under their stated
inputs. The global arguments are written. Separately, at the two
named primes the [cubic inverse](named-cubic-inverse.md) proves the
maximum within the order-128 fibre construction.

**2026-12-12 · MCA determinants and list-width reductions.**
Lean verifies a [simultaneous degree and rank bound](forced-vandermonde.md)
for all label pairs under MCA safety. At one word over budget it also
checks a [degree test for polynomial determinants](mca-staircase.md).
The written extension forces a curve containing many rows over the
function field. The case of one line remains possible.
The [locator](mca-locator-dimension.md)
and [multiplication kernel](mca-syzygy.md) constraints are written arguments.
At 476,241,586 errors and BLS half rate, a hypothetical safe list of
$B+46{,}276{,}840$ forces a [single squarefree external product](mca-disjoint.md)
on $2^{30}$ anchors and over $3\cdot 2^{104}$ neighbors.
A [split-pole test](mca-split-poles.md) separates one exceptional row
in a finite example. These conditions leave the exact threshold open.

For any linear code over a finite field, Lean reduces all list
widths of at least two to [width two](scalar-projection-list.md)
whenever the budget is smaller than the field. At tolerance $2^{-128}$,
[the Reed–Solomon theorem](../../../ArkLib/Research/ProximityGap/Frontier/FourBudgetProjection.lean)
also gives equivalence with scalar lists at every radius on every
injective grid of redundancy at most $4\cdot2^{128}-3$. The sharper
mixed-subset count beyond this range is a written argument.

**2026-12-12 · Shifted products below the cube-root scale.**
[Moving the shift by shared powers](paley-common-powers.md) gives
a power saving at minimum size $p^{5/16+\epsilon}$ for proper
generalized geometric progressions of bounded rank at distinct
centers with a linear phase on each side. This includes two
multiplicative cosets of unrelated orders. The ordinary mean on
the prescribed-product list and MCA families now has grid threshold
$p^{5/32+\epsilon}$ for unrelated off-grid points. Lean proves the
mixed trace inequality on finite abelian groups. The character and
incidence estimates are written. Arbitrary sets remain open.

**2026-12-12 · Filling the last site of a reserved MCA fiber.**
[Reciprocal pairs](paley-reciprocal-fiber.md) give $(t+1)m$
agreements for at least $0.49h^2$ distinct bad scalars on both
named primes with $h=2^{30}$ quotient sites and $m$ sites per
fiber. This improves one family by one agreement. The overall
failure bounds are unchanged. At distinct centers the normalized
Paley operator norm is below $0.81$ on the paired support laws.
Lean verifies the polynomial identities. The estimates are written.

**2026-12-12 · Padded MCA and deleted evaluation points.**
The [Paley estimate on overlapping grids](paley-deleted-center.md)
allows a pole on a reserved fiber. It applies to the entire
bad-scalar sets of the specified padded family at distinct centers
over the two named primes. The normalized operator gaps exceed
$2^{-40}$ and $2^{-41}$ respectively. Six finite inequalities are
in Lean, with the incidence and character arguments written.

**2026-12-12 · Consecutive Paley moments for arbitrary sets.**
[Testing two orders together](paley-consecutive-moments.md) gives
normalized discrepancy at most $(\sqrt{\sqrt3-1}+o(1))p^{-1/12}$
for sizes asymptotic to $p^{1/3}$ and $p^{5/6}$, including arbitrary
real weights bounded by one on the first side. At $0.1\sqrt p$ and
$50\sqrt p$ the limiting upper bound is below $0.3973$. These are
written constant improvements with seven finite Lean lemmas. The
power-saving problem below the square root remains open.

**2026-12-12 · Moving columns with an auxiliary label.**
For arbitrary disjoint sets of size $n$ with $n^{20}\le p$,
[each moved Paley matrix](paley-affine-helper.md) has a power-saving
normalized norm at typical centers, yet a sampling rule keeping every
pair independent can reproduce any prescribed sign table exactly.
The asymptotic result is written. Lean checks the field and cube
identities. Two explicit sampling rules over $\mathbb F_{100003}$
give means $1/8$ and $1$ with the same pair marginals.

**2026-12-12 · Deletions and distinct labels at both named primes.**
For different affine centers, [the refined estimate](paley-distinct-transfer.md)
gives normalized operator norm **below $0.68$** under uniform support
sampling, even after deleting up to $2^{16}$ arbitrary grid sites.
Counting each distinct locator label once gives a smaller gap from
one, exceeding $2^{-40}$ and $2^{-41}$ respectively. These are finite
bounds for the prescribed-product families. The proof is written
with six Lean inequalities and a rational check of the constants.

**2026-12-12 · Cost of sharing a Paley multiplier.**
[Moving the two centers apart](paley-reciprocal-swap.md) preserves
a general rectangle's signs with a shared multiplier. Independent
copies have a power-saving mean at most centers. Lean verifies
the two-preimage calculation and exact second-moment bound for
the remaining pairs. A four-site locator example over
$\mathbb F_{43}$ drops from mean one to zero on selected lifts.
A second one over $\mathbb F_{89}$ does so on **all** lifts.
For polynomial sizes $m\le p^{1/2-\epsilon}$ with one uniform
marginal, the [higher moment](paley-reciprocal-swap.md#where-the-bias-must-come-from)
leaves only identical or simultaneously negated lifts capable
of carrying a large bias at typical centers. Lean verifies the
exceptional pairs and the transfer of nonnegative statistics.
The character bounds and asymptotic conclusion are written.

**2026-12-12 · Pointwise Paley estimate at both named primes.**
At grid order $2^{30}$, [splitting the grid](paley-grid-partition.md)
gives normalized Paley operator norm **below $3/4$** for every
pair of prescribed-product locator laws with distinct affine centers,
counting support multiplicities. All nonzero off-grid points are
allowed. The two uniform lower bounds on the number of distinct values
exceed $1.16\cdot10^{18}$ and $1.20\cdot10^{18}$, respectively.
The proof is written. Lean checks seven finite steps and an exact
verifier checks the constants, divisor lists and 32 smaller splitting
laws. These results concern the specified list and MCA families.
The unrestricted conjecture remains open.

**2026-12-12 · Weighted traces and periodic locator values.**
The [rectangular trace](paley-rectangular-trace.md) lowers the
sufficient length for shifted geometric progressions to
$p^{17/52+\epsilon}$ with arbitrary bounded first weight and a
linear phase in the second exponent. For prescribed-product list
and MCA labels at distinct centers, the ordinary Paley mean saves
a power for grid order $h\ge p^{17/104+\epsilon}$, uniformly in the
evaluation points. Lean checks five finite steps, including the
trace inequality. The probe checks 58 level sets. The analytic
arguments and subgroup alternative are written.

**2026-12-12 · Full locator sets on both named fields.**
At $h=2^{30}$, [more than 99% of nonzero off-grid points](paley-locator-shifts.md)
give **exactly $p-1$ bad scalars** for the unpadded prescribed-product
MCA pair on both named primes. The good points work simultaneously
for every prescribed product and $h/16\le t\le15h/16$. On every
allowed point and every prime $p\ge h^2$ supporting this grid, there
are at least **38,430,716,820,228,233** distinct locator values, even
after one site deletion. The estimates are written with exact rational
checks. Lean verifies the root comparison, collision and exceptional
counts given their inputs, and final arithmetic. The first-failure
intervals are unchanged.

**2026-12-12 · Paley estimates for actual list and MCA families.**
[Exchanging four agreement sites](paley-locator-exchange.md) gives
a Paley operator saving between two prescribed-product families
with distinct affine centers for grid order $h\ge p^{1/6+\epsilon}$.
At $h=2^{30}$ and $p\ge h^2$, at every nonzero off-grid point the
four rates give at least 245,302,447,788,691 distinct labels for
$t=k+1$ list hits or $t=k+2$ MCA hits. This leaves first-failure
intervals unchanged. Lean checks ten finite steps. Independent
interpolation verifies 997 entire bad-scalar sets. The asymptotic
and Fourier estimates are written.

**2026-12-12 · Shifted geometric progressions below the cube root.**
The [shifted-ratio bound](paley-ratio-compression.md) gives a power
saving in the Paley mean between geometric progressions with distinct
additive centers at lengths at least $p^{35/106+\epsilon}$, or
$p^{5/16+\epsilon}$ for a common generator. One weight is arbitrary
bounded and the other is a linear phase in the exponent. Lean checks
four finite steps and a probe checks 24 examples. The incidence,
spectral and asymptotic arguments are written. The unrestricted
conjecture remains open.

**2026-12-12 · Concentration in Paley projection averages.**
For source dimension $D-1$, $2r>D$ and $r\ge D-2$, the
[written estimate](paley-projection-closure.md) reduces the
hyperplane term to $p^{t-1}\rho^r$. Lean checks the two-pass
implication and exponent arithmetic. The rank computation tests
the closure condition on 242 arrangements. The result averages
over the projection coefficient.

**2026-12-12 · Paley rectangles at distinct multiplicative centers.**
The [shifted energy estimate](paley-shifted-energy.md) gives a power
saving in normalized operator norm above $p^{1/3+\epsilon}$ on both
sides for sets with sufficiently small multiplicative doubling about
distinct centers. It also covers a mixed additive and multiplicative
case. Lean checks the ratio population comparison. The character and
incidence estimates are combined in writing. The unstructured case
remains open.

**2026-12-12 · A counting test for uniform Paley discrepancy.**
In the [projective walk](paley-involution-walk.md), a written estimate
separates the determinant contribution to the probability of return
to the identity, with arbitrarily small power error at sufficiently
large fixed depth. At every fixed polynomial size scale a sharp upper
bound for that count would suffice. The bound remains open. Lean
checks the chart identities. Exact arithmetic tests cover 209,376 walks.

**2026-12-12 · Independence in the paired Paley test.**
The [weighted surface estimate](paley-masked-surface.md) gives
power-saving operator bounds for sampled involutions on the original
sets when $n\ge p^{1/5+\epsilon}$. A [bounded change of probability](paley-paired-marginals.md)
preserves every three-label distribution while making the four-corner
sign always positive. Lean checks the example at $p=17$. The asymptotic
arguments are written. The sign under independent sampling remains open.

**2026-12-12 · Paley ratio classes and paired products.**
Lean proves [the affine collision identity and the transfer
from energy to many biased ratios](paley-ratio-dispersion.md).
The incidence bounds, [mixing estimates](paley-affine-mixing.md),
[geometric four-target limit](paley-four-target-rigidity.md) and
[paired product test](paley-paired-products.md) are written work.
For disjoint sets of size $n\le\sqrt p$, deleting any $T$ product
labels separately for every pair costs at most $384\sqrt T/n$ in
normalized mass. The prescribed character on arbitrary sets
still needs a power saving.

**2026-12-12 · Counting components and splitting the weighted degree in Grand MCA.**
For injective grids of length $2^{30}$, primes at least the BLS scalar
prime, all positive widths and tolerance $2^{-128}$, two written
first-failure lower bounds improve. At half rate, [counting entire
graphs in a common intersection](mca-graph-components.md) gives
**342,220,825**. At quarter rate, [selecting the scalar height by the
degree of the remaining equation](mca-quarter-minor.md) gives
**587,386,125**. Both have integer verifiers. The geometric arguments
and exact thresholds remain outside these checks.

**2026-12-12 · Grand list crossings for large fields and two obstructions.**
[Dyadic punctures](dyadic-punctures.md) give exact crossings in
asymptotic budget intervals far above the 256-bit regime at the
production length. The [largest cubic path class](cubic-path-maximum.md)
at order 128 has 1,257,484,486 supports. Lean checks a family of
$\binom{k}{s}$ [regular trajectories](trajectory-obstruction.md)
of a single order-$s$ equation. The high-agreement bound remains open.

**2026-12-12 · Weighted contact and two quartic graphs for Grand lists.**
At $n=2^{30}$, $p\ge P_{\rm BLS}$ on injective grids the written
first-failure lower bounds rise to **350,450,764** at
[half rate](stronger-half.md) and **869,432,576** at
[one sixteenth](graph-sixteenth.md). The [local coefficient estimate](top-jet-contact.md)
works at arbitrary derivative order. Lean checks the finite sum,
promotion and divisibility steps. The rank input, geometric estimates
and full numerical profiles remain written arguments.

**2026-12-12 · Varying local orders and degrees in Grand lists.**
On length-$2^{30}$ injective grids at primes at least the BLS
scalar prime the written lower bounds on first failure increase
to **350,431,266** at [half rate](adaptive-order.md),
**599,359,430** at [quarter rate](tilted-quarter.md) and
**763,031,254** at [eighth rate](strict-graph.md). Lean checks
how to combine two contact estimates and cancel ranks with
signed width differences. The geometric population bounds
and numerical profiles remain outside Lean.

**2026-12-12 · Three Grand MCA lower bounds.**
At length $2^{30}$ and tolerance $2^{-128}$, on every injective grid
over a prime field at least as large as the BLS scalar field, the
written first-failure bounds reach **342,041,825** at half rate,
**751,431,426** at eighth rate and **859,410,625** at sixteenth rate.
[The half-rate proof](mca-mixed-orders.md) uses order two to prove
independence and order three to compute derivatives on the same graph.
[The two lower rates](mca-signed-minor.md) use a common determinant
for the surviving factors and their tangent tests. The exact arithmetic
has been checked separately from the written geometric arguments.

**2026-12-12 · Simultaneous contacts and a third graph degree.**
On injective grids of length $2^{30}$ at primes at least the BLS
scalar prime, the written first-failure lower bounds rise to
**350,424,895** at [half rate](volume-half.md) and **763,031,249**
at [eighth rate](strict-graph.md). Lean verifies the centered
hit-frequency inequality. The repeated-root argument, the graph
degrees and the arithmetic profiles are separate written work.

**2026-12-12 · A decreasing degree cap at eighth rate.**
At length $2^{30}$ and primes at least the BLS scalar prime,
[tracking the positive-slot degree](decreasing-cap.md) raises the
written first-failure lower bound to **763,030,973**. The proof
counts two low-degree cases separately and checks all 2,557 other
terminal triples with exact arithmetic.

**2026-12-12 · Half-rate Taylor base points and cubic discriminants.**
At length $2^{30}$ for primes at least the BLS scalar prime the
written first-failure lower bound increases to **350,423,826**.
[Two perturbations](two-perturbations.md) give 3,035 simple base
points at degree fifteen. A [discriminant bound](cubic-discriminant.md)
on the cubic variation handles all thirty multiplicity partitions
of nine. The arithmetic is checked separately from the geometric proof.

**2026-12-12 · Half-rate Grand MCA with common zeros over a pole.**
At length $2^{30}$ and tolerance $2^{-128}$, [sorted signed patterns](mca-pole.md)
give written first-failure ceilings of **520,093,677** for $q<2^{256}$ and
**520,093,638** for $q\le2^{255}$. At the BLS scalar prime,
[pole derivatives and an integer lattice search](mca-pole-derivative.md)
give **520,091,409**. The construction reuses each polynomial with 1,833
different labels on disjoint groups of sites. These are written
certificates for all smooth cosets and positive widths.

**2026-12-12 · A finite Taylor graph for Grand list decoding.**
At length $2^{30}$ over primes at least the BLS scalar prime, the
written first-failure lower bounds increase to **763,010,403** at
[eighth rate](finite-taylor-graph.md) and **869,430,823** at
[sixteenth rate](finite-sixteenth.md). Retaining the differentiated
equations as linear coordinates lets the proof subtract a common
base locus while counting all regular trajectories. Lean proves the
local vanishing recurrence and the separate
[cubic contact lemma](cubic-variation.md). The global counts remain
computer-assisted written proofs.

**2026-12-12 · A cubic variation in Grand list decoding.**
At length $2^{30}$ for primes at least the BLS scalar prime, the
written [half-rate first-failure bound](cubic-variation.md#half-rate-application)
increases to **350,400,442**. The new contact proof covers every
multiplicity pattern of the degree-ten leading coefficient.
The remaining limiting comparison for the chosen supports is now
linear in the last jet, of total degree fifteen and weight eight.

**2026-12-12 · Single-size Paley tests.**
[One upper bound on the cubic score at a single size](paley-fixed-size.md)
controls all larger rectangles in both prime classes. Lean also proves
[deterministic compression of a biased cut](paley-threshold-compression.md).
The [random-sign results](paley-fixed-support.md) and their
[biased-sign extension](paley-heat-threshold.md) are written arguments.
Uniform cancellation on the fixed-size sets remains open.

**2026-12-12 · Differential cuts in Grand list decoding.**
At length $2^{30}$ for primes at least the BLS scalar prime,
[differentiating the trajectory equations](differential-cuts.md)
raises the written first-failure lower bounds to
**350,394,307** at [half rate](half-cuts.md),
**599,233,688** at [quarter rate](quarter-cuts.md),
**762,953,210** at [eighth rate](eighth-cuts.md) and
**869,393,942** at [sixteenth rate](sixteenth-cuts.md).
Lean checks the local length and derivative lemmas, the existence
of a simultaneous cut, Taylor telescoping and the stable-prime
criterion at infinity. The global degree and list bounds remain
computer-assisted written proofs.

**2026-12-12 · Capped third derivatives in Grand MCA.**
[Capping the last exponent](mca-capped-rank.md) raises the written
quarter-, eighth- and sixteenth-rate first-failure lower bounds to
**587,319,601**, **751,405,825** and **859,351,825** at length $2^{30}$
for primes at least the BLS scalar prime. Lean verifies the elimination
of the two band variables and the final arithmetic on supplied costs.

**2026-12-12 · Common factors in Grand list decoding.**
At length $2^{30}$ for primes at least the BLS scalar prime the
written first-failure bounds rise to **350,393,141** at [half rate](graded-bases.md),
**762,934,509** at [eighth rate](eighth-ladder.md) and **869,328,491**
at [sixteenth rate](shared-weight.md). Lean proves the
[successive derivative identities](separant-ladder.md) and
[local ideal-power estimate](primary-multiplicity.md).
The global incidence counts remain written. A
[multiaffine interpolation test](multiaffine-contact.md) fails
even in the presence of just two words.

**2026-12-12 · One degree in two half-rate estimates.**
[Using the same jet degree](mca-shared-clip.md) in the graph and every
division raises the written Grand MCA first-failure lower bound to
**341,936,475** at length $2^{30}$ for primes at least the BLS scalar prime.
Lean checks the weight and volume arithmetic. The note also gives a
smooth divisor where the three terminal pole orders add in the product.

**2026-12-12 · Single factors in Grand MCA.**
[Individual intersections and a quadratic separant](mca-separant.md)
raise the written eighth- and sixteenth-rate first-failure bounds
to **751,258,314** and **859,141,825** for primes at least the BLS
scalar prime. Lean checks the scaled derivative identity and the
independence argument for the new graph. Its degree estimate and
the final application remain written.

**2026-12-12 · Multiplicity after common division in Grand list decoding.**
For a supplied factorization, Lean proves [multiplicity of the quotient](contact-division.md)
from the original support, Taylor contact and a nonzero polynomial
variation on each solved regular factor. The written bounds on the
first failure rise to **350,295,947** at [half rate](taylor-base-points.md),
**599,192,516** at [quarter rate](joint-quarter.md) and
**869,116,569** at [sixteenth rate](primary-cylinder.md). These apply
at length $2^{30}$ on every injective grid in prime fields at least as
large as the BLS scalar field, for every positive interleaving width.
The [four thresholds](grand-list-experiments.md#what-still-needs-a-proof)
remain open.

**2026-12-12 · Half-rate Grand MCA.**
[Clipping the residual monomials](mca-clipped-volume.md) gives a written
first-failure lower bound of **341,935,319** on every injective grid of
length $2^{30}$ over primes at least the BLS scalar prime. The verifier
covers 1,375,550 triples and integrates the 330 remaining cases. Lean
checks the local replacement counts and several arithmetic steps.

**2026-12-12 · Threshold bounds and tests on subsets.**
At length $2^{30}$, [capping the output rows](last-jet-output.md) raises
the Lean lower bounds for the first list failure by **167,934 / 138,556 /
92,374 / 52,991** errors at the four rates for $p\ge P_{\rm BLS}$.
There are [four more certified bounds](last-jet-output.md) from $2^{255}$.
The [triangular basis](triangular-contact.md) and
[eight polytope counts](triangular-count.md) reproduce four stronger
written profiles. Lean checks the decomposition into integer regions.
The count and its global application remain external.

The [transfer theorem](puncture-transfer.md) carries MCA safety to a
closed list at the same integer number of errors after any one deletion.
At $k+r<n\le2^{30}$ and $2^{128}\le q\le2^{229}$ the original
budget is preserved. For larger fields below $2^{256}$ a loss remains.
[Abstract tables](sparse-transfer-obstruction.md) exhibit the limit of
pair counting even with sparse linear constraints.

The [one-set Paley test](paley-one-set.md) uses just one residue class
of the complete cubic sum on distinct triples. Lean verifies the graph
and tournament score identities, both conditional rectangle bounds and
the [factor-five estimate](paley-regular-residues.md).
The fixed-size equivalence is a written deduction. The power saving on
this statistic is open. [Regular cuts](paley-regular-cut.md) give a
second reduction, and [modular examples](paley-modular-jets.md) test
which properties of the quadratic character those arguments need.

**2026-12-12 · Degrees of auxiliary intersections for Grand MCA.**
[Two Hilbert differences and a smaller index-five chart](mca-hilbert-cuts.md)
raise the written first-failure bounds at quarter, eighth and sixteenth
rate to **587,310,762 / 750,811,725 / 858,932,314** for primes at least
the BLS scalar prime. Lean proves the linear algebra and checks the
supplied final charges. The geometric argument remains written.

**2026-12-12 · Polynomial variations and Taylor gradients.**
The [saturated contact inequality](saturated-contact.md) and a variable
Taylor centre give a four-equation count of isolated solutions. The
[half-rate](isolated-half.md) and [quarter-rate](clipped-tangent.md)
written first-failure bounds rise to **350,270,001** and **598,226,845**.
[Counting on individual factors](isolated-low.md) raises the two lower
rates to **762,685,442** and **868,973,105**. These results cover prime
fields of order at least the BLS scalar prime on arbitrary injective
grids of length $2^{30}$ at every positive width. All four intervals
remain open.

**2026-12-12 · Six agreements for cubics.**
[Triple intersections on the original sixteen sites](cubic-neighbors.md)
give $21\le L(6)\le43$ in characteristic zero or above $2^{124}$.
The new upper bound is a computer-assisted written proof.

**2026-12-12 · Uncovered sites in Grand MCA.**
[Interpolation outside the rich cores](mca-uncovered.md) raises
the written second-prime first-failure floors at half and quarter
rate to **313,969,030** and **535,829,461**. The integer verifier
checks 588 intervals including 785,450 endpoints. Lean checks the
weighted miss count and the final algebraic allocation. The graph
geometry and its application to the event remain written.

**2026-12-12 · List thresholds on short grids.**
[Exchanging three marked hits](exchanged-hits.md) gives exact first
failures at all four rates on larger prime-field budget intervals at
lengths 64 and 128. Lean proves the count given the neighbor bound,
and the finite verifier checks the ratio products. Lean also proves
[the six-crossings lemma](six-crossings.md) directly from the eleven
marked sets at length sixteen.

**2026-12-12 · Tangent ranks at the second prime.**
[Two slope graphs and weighted row selection](mca-tangent-rank.md)
raise the written MCA first-failure floors at half and quarter rate
to **313,906,004** and **535,637,032** on every injective grid of
length $2^{30}$ over the second named prime. Lean checks the greedy
selection and rank inequalities. The geometry and the application to
MCA remain written, with 563,856 endpoint checks in the integer verifier.

**2026-12-12 · Exact four-agreement lists at length sixteen.**
[TenSmoothLines](../../../ArkLib/Research/ProximityGap/Frontier/TenSmoothLines.lean)
proves first failure at twelve errors for dimension two and budgets
six through nine over all admissible finite fields at positive width.
[Six crossings](six-crossings.md) and the [two anchor searches](disjoint-lines.md)
prove $L(4)=10$ in characteristic zero or above $2^{77}$, completing the
first-failure table at this length and dimension. The upper census
remains external to Lean.

**2026-12-12 · Tangential multiplicity and regular factors.**
At length $2^{30}$ on arbitrary injective grids over primes
$p\ge P_{\rm BLS}$ and positive width, [graded degree](graded-tilt.md)
and the [separant graph](separant-caps.md) give written first-failure
lower bounds **349,847,039 / 598,215,732 / 761,381,775 / 867,746,855**
in rate order. Lean verifies the [tangent descent and refunds](tangent-caps.md)
from their explicit hypotheses, plus the earlier two low-rate
profiles on supplied counts. The [finer opposite-fibre phase](named-cubic-opposite.md)
also lowers the half-rate ceiling for the second named prime to
494,927,055 errors. The full production thresholds remain open.

**2026-12-12 · Finite bounds in both prize problems.**
[Column-dependent scalar degrees](column-budget-mca.md) and the
[exact half-rate budget](../../../ArkLib/Research/ProximityGap/Frontier/ExactHalfSlots.lean)
improve all four Lean safety bounds for line MCA at $n=2^{30}$ for every
prime at least the BLS scalar prime. The [physical anchor construction](mca-anchor-lift.md)
and the [odd block list construction](sponsor-list-lift.md) lower the
half-rate failure ceilings. See the [intervals](full-prize-review.md#specific-domain-bounds)
for both problems. A [rank inequality for lists](quotient-rank-lists.md)
allows arbitrary centres, shared hits and masked sites. It still requires
sufficiently many complete agreement fibres.

**2026-12-12 · Signed Paley tests.**
The [spectral inverse theorem](paley-spectral-core.md) gives diffuse
signed weights with exact marginals and a relative bound on centered
correlations for every biased rectangle.
A [test on distinct quadruples](paley-distinct-positive.md) gives two
implications with polynomial losses. [Complete cubic sums modulo eight](paley-distinct-tournament.md)
recover every entry and every rectangle sum at every odd prime. Neither
the reconstruction nor the complete second moment bounds the required
bias on arbitrary sparse sets. A [mixed Wronskian example](paley-stepanov-transfer.md#adjacent-exponents-can-spend-the-entire-degree)
rules out a universal positive slack estimate even with distinct sites.

**2026-12-12 · Site-dependent interpolation for Grand MCA.**
[Local orders adapted to factor contact](mca-adaptive-contact.md)
raise the written first-failure floors to **587,310,557 / 750,578,046 /
858,930,610** at rates 1/4, 1/8 and 1/16 on every injective grid of
length $2^{30}$ over primes at least the BLS scalar prime. The
[Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/McaAdaptiveContact.lean)
covers the truncation sum, the quotient argument with varying image spaces
and final integer budgets. The degree counts and transfer to MCA remain
written results with external arithmetic checks.

**2026-12-12 · Taylor ranks and the last factor in a list.**
[Clipping the support](clipped-terminal.md), [sharing exceptional
weight](conditional-eighth.md) and [keeping the last degree](last-degree-caps.md)
raise the written first-failure lower bounds at rates $1/2,1/4,1/8,1/16$
to **349,837,400 / 598,215,364 / 761,207,165 / 867,549,592** on every
injective grid of length $2^{30}$ for primes $p\ge P_{\rm BLS}$ and
positive width. A [determinant proof](all-order-taylor.md) gives the
local Taylor rank at arbitrary derivative order. Lean proves a
[simultaneous rank inequality](simultaneous-rank.md) from coefficient
constraints and checks arithmetic on supplied inputs for the
[half and quarter profiles](clipped-terminal.md) and earlier
[low-rate profiles](discriminant-caps.md). Deriving the input ranks,
losses and incidence estimates in Lean remains open.

**2026-12-12 · Choosing supports for list decoding.**
[Product-dependent supports](product-caps.md) raise the written
first-failure floors to **349,663,887 / 598,100,512 / 760,891,128 /
866,859,885** in rate order on arbitrary injective grids of length
$2^{30}$ for primes $p\ge P_{\rm BLS}$ and positive width. Lean
verifies the quadratic coefficient deletion lemma and checks seven
terminal inequalities on supplied inputs. The rank and incidence
proofs and the case search remain external.

**2026-12-12 · Exact list boundaries at length sixteen.**
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ShortListExtension.lean)
proves the rate-eighth maximum at five hits is six on all smooth
domains of length sixteen, at every positive width. The first failure
is eleven errors for budgets three through five and twelve errors for
budgets six and seven. At quarter rate the [finite search after
shortening](quadratic-neighbors.md) gives a six-hit maximum of at most
50 for $p>2^{124}$, settling budgets 50 through 52 at eleven errors.

**2026-12-12 · Exact local Taylor ranks for list decoding.**
[Integer pivots](taylor-compression.md) and
[cone sums](brion-bands.md) give the rank of the enlarged fourth-order
local interpolation space. The [production calculation](compressed-contact.md)
raises the first failure to at least **349,560,881 / 597,989,851 /
760,748,736 / 866,819,656** for $n=2^{30}$ on arbitrary injective
grids at all positive widths over primes $p\ge P_{\rm BLS}$. Lean
verifies the fiber endpoint and cutoff equivalences and final
inequalities. The pivot and cone arguments, geometric deductions and
maximizations are written proofs with executable checks. The exact
first failures remain open.

**2026-12-12 · Grand list decoding.** At $n=2^{30}$ on arbitrary
injective grids over primes $p\ge P_{\rm BLS}$ and every positive
width, [counting every Taylor band](monge-planes.md) and using
[shared derivative contacts](shared-contact.md) give first failure
at least **349,436,234 / 597,841,908 / 760,587,193 / 866,606,009**
in rate order. Lean proves the degree alternative from the derivative
bounds and checks the terminal inequalities. The geometric proof,
rank calculations and case maxima remain external. At sixteen sites
the [quadratic design exclusion](quadratic-neighbors.md) also gives
first failure at eleven errors for budgets 53 through 55 at quarter
rate when $p>2^{124}$.

**2026-12-12 · Adjusted MCA profiles and named list witnesses.**
At $n=2^{30}$ [reweighting exact local ranks](mca-multiplicity-transfer.md)
and using jet degree 22 at the quarter-rate transition raise the written
MCA first-failure floors to **586,716,908 / 749,244,802 / 857,795,087**
at rates 1/4, 1/8 and 1/16 for primes at least the BLS scalar prime.
On the two smaller named fields, [signed opposite values](named-cubic-opposite.md)
lower the half-rate list ceilings by 2,293 and 817, and the eighth-rate
ceilings by 25 and 8. Lean checks numerical implications from supplied
counts, plus allocation in the list proof. Independent [degree-band
calculations](list-multiplicity-transfer.md) extend the quadratic test to
weight ten with the earlier rank inputs. The all-band bounds are stronger.

**2026-12-12 · Prescribed Paley sets.** [Weighted character sums](paley-large-libraries.md)
give operator savings for prescribed rational pairs over almost all primes.
The [pencil and projectivity estimates](paley-surface-transfer.md) reduce
the number of bad transformations. Neither estimate controls the identity
for arbitrary sets at every prime. Lean verifies the finite four-row reduction.

**2026-12-12 · Improved production list bounds.** Using
[degree constraints on surviving planes](plane-cap.md), the
first failure is at least **349,248,331 / 597,595,818 /
760,074,126 / 866,091,032** at the four rates for $n=2^{30}$ and
prime $p\ge P_{\rm BLS}$. These bounds apply on arbitrary injective
grids at every positive width. Lean checks terminal inequalities for
the supplied inputs. The geometric and rank arguments remain external.

**2026-12-12 · Exact three-hit line list.** At length 16 and rate
$1/8$ the [three-hit maximum](three-line-agreements.md) is **35**
at every positive width in characteristic zero or $p>2^{77}$. The
computer-assisted proof includes an [exclusion of four ordinary-line
stars](line-stars.md). The first failure is thirteen errors at budgets
16 through 34 and fourteen errors at budgets 35 through 119.

**2026-12-12 · Eight cubics and an adjacent prize boundary.** At
$n=16,k=4$ the [seven-hit maximum](seven-cubic-agreements.md) is
**eight** in characteristic zero or $p>2^{124}$ by a finite census.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/CubicFourToSeven.lean)
proves first failure at nine errors for budgets four through seven
in every admissible finite field and at every positive width.
[Two quotient families](lifted-cubics.md) also give failure bounds on
all grids of length $16s$ that are multiplicative cosets.
At six agreements the [quadratic reduction](quadratic-neighbors.md)
gives **21 to 50** in the large-characteristic range, leaving the
exact first failure open for budgets 21 through 49.

**2026-12-12 · Production list safety.** The
[refinement by groups of planes](plane-margin.md) raises the first
failing error counts to at least **349,248,287 / 597,595,805 /
760,074,097 / 866,089,164** for $n=2^{30}$ on any injective grid
over a prime field with $p\ge P_{\rm BLS}$. The geometric and rank
arguments are written. Lean checks the four final budget computations
at the supplied inputs.

**2026-12-12 · Two exact list results.** At length 16 and quarter rate
the [five-agreement maximum](five-cubic-agreements.md) is 273 in
characteristic zero or $p>2^{124}$. All other centres outside the
product family give at most 228. At length 32 and half rate the
[budget-four first failure](lifted-septics.md) is ten errors. The
same construction covers budgets three through twelve on longer grids.

**2026-12-12 · Sixteenth-rate list bound.** At production length,
[grading the primary exceptional locus](graded-primary.md) raises
the first-failure lower endpoint to **866,089,155** for primes at
least as large as the BLS scalar prime. This includes 30,635 more
safe errors than the coupled estimate below.

**2026-12-12 · Grand list decoding at $n=2^{30}$.** For $p\ge P_{\rm BLS}$,
[sharing the factor degree budget](coupled-incidence.md) raises the
four lower bounds on the first failing error count to **349,248,286 /
597,595,804 / 760,074,090 / 866,058,520**. The rank and degree
calculations are reproducible. Lean checks the budget arithmetic on
the supplied inputs. The matching first failures remain open.

**2026-12-12 · Exact length-16 half-rate list boundary.** At six errors
the largest list of septics is [exactly 13](thirteen-septics.md) in
characteristic zero or $p>2^{84}$ at every positive width. Together with
the preceding and following radii, the written proof gives the first
failure for every prime-field budget at this length and rate. The
upper bound uses an exhaustive finite-field calculation and a separate
argument preserving distinct messages across characteristics.

**2026-12-12 · Grand list decoding.** At $n=2^{30}$ and $p\ge P_{\rm BLS}$,
[trimming the auxiliary layers](filtered-incidence.md#count-only-useful-layers)
raises the four written lower endpoints to **349,240,128 / 597,553,846 /
760,070,386 / 866,054,533**. The first-failure intervals remain open.
[One exceptional deletion](punctured-product-lists.md) gives the exact maximum
at $k+1$ hits for dyadic $n\ge64d^2$ at rate $1/d$ and $p>43n/7$,
with additional ranges for larger primes. Lean checks the budget
comparisons on supplied inputs and the one-step puncture count.

**2026-12-12 · Simultaneous degree bounds.** At $n=2^{30}$ and $p\ge P_{\rm BLS}$ the written first-failure lower bounds are **349,229,115 / 597,545,786 / 760,058,969 / 866,041,363**. [Proof and verifier](filtered-incidence.md) · [Current list intervals](grand-list-experiments.md) · [Lean comparison with the prize budget](../../../ArkLib/Research/ProximityGap/Frontier/FilteredIncidence.lean) · [Lean quarter-rate failure at 794,820,609 for smooth domains of this length with $q<2^{256}$](../../../ArkLib/Research/ProximityGap/Frontier/CubicPrizeFailure.lean)

**2026-12-12 · Hit frequencies.** At $n=2^{30}$ and $P_{\rm BLS}\le p<2^{256}$ the written first-failure lower bounds are now **349,103,924 / 597,322,332 / 759,918,810 / 865,862,007**. [Hit and miss proof](hit-miss-contact.md) · [Updated list intervals](grand-list-experiments.md) · [Characteristic-zero inverse and finite counterexample](cubic-inverse.md)

**2026-12-12 · Grand list decoding.** At length $2^{30}$ for primes $P_{\rm BLS}\le p<2^{256}$, [separate degree estimates](separate-degrees.md) raise the written first-failure lower bounds to **349,036,455 / 597,211,700 / 759,836,780 / 865,861,445**. The [two named primes](new-quotient.md#the-two-named-prime-fields) both fail by **494,927,873** errors at half rate and **918,552,577** at eighth rate. The first prime fails by **763,363,329** at quarter rate. These are written improvements checked by integer recurrences. The exact thresholds remain open.

**2026-12-11 · Grand list decoding.** At $n=2^{30}$ for $P_{\rm BLS}\le p<2^{256}$ the new written first-failure lower bounds are **348,856,092 / 596,916,331 / 759,479,621 / 865,284,117**. Half-rate failure is by **524,287,967** throughout this range and **524,287,870** for the BLS scalar field. A cubic denominator gives a quarter-rate failure by **794,820,609**. Lean verifies the [quarter-rate list construction](../../../ArkLib/Research/ProximityGap/Frontier/CubicSynthesis.lean) through the joint error count and checks parts of the safety argument. The new safety bounds and half-rate ceilings rely on written proofs and exact arithmetic. At $k+1$ agreements a separate written inverse theorem gives the exact maximum $\binom n{k+1}/n$ at all four rates when $n\ge2^{24}$ is dyadic and $p>256n$. The general list thresholds remain open. [Research log and current intervals](grand-list-experiments.md) · [Cancelling local ranks](telescoping-quotient.md) · [Cubic construction](new-quotient.md) · [Combined estimate](cross-order-lists.md) · [Next-error test](contact-relations.md) · [Taylor prefixes](pinned-incidence.md) · [Mixed derivatives and Frobenius coefficients](frobenius-jet-lists.md) · [Order-four obstruction](codimension-two-jets.md) · [Interpolation](taylor-hilbert-lists.md) · [Construction](pole-palette.md) · [Inverse theorem](average-involution-list.md) · [Width reduction](scalar-projection-list.md)

The universal rank formula now determines the operational MCA and list cutoffs on every supplied smooth prize code. Evaluating it at large dimensions can be impractical. The table records numerical values and bounds with their verification status. Dated entries preserve intermediate results. [Current reviewer guide](full-prize-review.md) · [November 21 integration assessment](integration-assessment-2026-11-21.md)

**December 12, 2026 · Grand MCA.** [Higher variations](mca-higher-variation.md)
give first failure at least **587,141,825**, **750,371,825** and
**858,791,825** at rates $1/4,1/8,1/16$, respectively, for length
$2^{30}$ over primes at least as large as the BLS12-381 scalar
prime. The first nonzero variation handles multiple solutions. The
Hilbert function of the graph bounds the final regular count.
The independent arithmetic replay covered 589,887 triples. Lean
checks the critical-site and radical consequences, rank-tail and
strip inequalities, and terminal comparisons given the computed
moments and maxima. The geometry, exhaustive calculations and MCA
assembly remain external.

**December 12, 2026 · Grand MCA.** [Two rank drops](mca-two-rank-drops.md)
give failure by **380,283,563** and **553,648,128** errors at half and
quarter rate on the second named prime, respectively. Both ceilings
decrease by one error. The guaranteed label counts are 2,152,089,088
and 2,180,820,992. Lean checks the collision bounds and union counts.
The schedules and their assembly are written proofs with an exact
cyclotomic verifier.

**December 12, 2026 · Grand MCA.** [The length-16 quarter-rate calculation](sixteen-mca-seven.md) gives exactly **16** bad labels at seven errors in characteristic at least 449. At eight errors two heads give at least 18 labels. The first failure is therefore **eight** for budgets 16 and 17, including over extension fields. Lean checks the overlap and partition inequalities. The cubic list analysis and cyclotomic computation are external.

**December 12, 2026 · Grand MCA.** [Exact third-order contact ranks](mca-third-flags.md) and [two auxiliary sizes](mca-two-stage.md) raise the written first-failure floors at rates $1/4,1/8,1/16$ to **586,491,825**, **749,191,825** and **857,591,825** at length $2^{30}$ for prime fields at least as large as the BLS12-381 scalar field. The two-stage argument uses a smaller embedding after the first removals and solves for the highest derivative on the last low-index factor. Lean checks the replacement recursion, a polynomial identity for the rank proof, the contact inequality and numerical comparisons on supplied inputs. The full geometry, rank and MCA assembly remain outside Lean.

**December 12, 2026 · Grand MCA.** [Third-order interpolation](mca-third-quotient.md) raises the written first-failure floors at length $2^{30}$ to **748,541,825** at rate $1/8$ and **856,741,825** at rate $1/16$ over primes at least the BLS12-381 scalar prime. A degree-24 cover tracks the cost of four derivatives on the remaining product. The arithmetic verifier checks 4,862 and 9,156 degree pairs. Lean checks the polynomial commutator consequences, the reduction to one height per pair and the budget arithmetic on supplied moments and maxima. The geometry, rank counts and assembly into an MCA theorem remain outside Lean.

**December 12, 2026.** The new [MCA bounds](full-prize-review.md#mca-progress-at-length-230) narrow all four first-failure intervals in the sponsor range. [Interpolation modulo the remaining factors](mca-quotient.md) raises the written first-failure floors to **341,875,303**, **585,549,578**, **747,404,977** and **854,533,174** at rates $1/2$ through $1/16$. Two fixed four-dimensional volumes bound all intermediate quotient spaces. Lean checks the linear-algebra lemma and the numerical budget comparisons given the input moments. The geometric argument and local rank calculation remain external. Taking a [divided difference before the power lift](padded-deep-mca.md) leaves room for a nearly full fiber of common roots. Including the two-anchor half-rate count, the written upper endpoints are **520,093,690**, **792,723,457**, **926,941,185** and **1,000,341,505**. Using the exact BLS scalar-field budget lowers its half-rate ceiling to **520,093,646**. The arithmetic probes pass. A [second unconditional division fails](padded-deep-mca.md#control-and-obstruction-to-a-second-division). The new bounds leave nonempty intervals at every rate.

For every prime $P_{\rm BLS}\le p<2^{256}$ and smooth domain of length $2^{30}$, [Lean bounds the first MCA failure](../../../ArkLib/Research/ProximityGap/Frontier/SponsorTieredMca.lean) from below by **332,963,472, 572,154,167, 735,539,096 and 844,696,438** in descending rate order. This gains 40,591, 1,728,822, 1,535,895 and 1,641,333 errors. The half-rate certificate counts interpolation slots exactly. At the lower rates the number of second-order stages is at most half the allowed derivative weight. The Lake build of the combined theorem reported only the three standard axioms.

Lean now establishes [first failure at or before 520,093,697, 792,723,457, 926,941,185 and 1,000,341,505](../../../ArkLib/Research/ProximityGap/Frontier/SponsorPaddedDeepMca.lean) for all smooth domains of length $2^{30}$ in fields of size below $2^{256}$, at every positive width. The [general padded transfer](../../../ArkLib/Research/ProximityGap/Frontier/PaddedDeepMca.lean) and [half-rate cubic uniqueness](../../../ArkLib/Research/ProximityGap/Frontier/HalfQuartetCubicUniqueness.lean) pass Lean with only the three standard axioms. A [projected support test](mca-projected-supports.md) removes field-label assignments from the universal MCA test. Lean checks the equivalence to the scalar tolerance for $2^{128}\le q<2^{256}$. Exhaustive controls verify the decisions within the proved budget range and refute unrestricted use of the raw count.

For **every** smooth prize domain with $B=\lfloor q/2^{128}\rfloor\le4$, the first failing count equals $B$ at every prize rate and positive width. The missing length-16 half-rate case follows from a [written cubic-pencil classification](sixteen-mca-cubics.md) with an exhaustive modular verifier. Only characteristics 17 and 31 admit five hits at three errors there, and neither admits budget four.

At half rate for $n=4h$ with $h=3l+2$ and $l\ge4$, a [single zero of the syndrome section](apolar-degree-one.md) rules out an extra bad scalar at $h-1$ errors. This gives the exact first failure $\min(B,h)$ through budget $2h+1$ on any injective domain. The written argument covers every odd exponent $n=2^{2s+1}$ from $2^7$ onward. At $2^{30}$ the analogous section has no zero in the outstanding predecessor case.

The [length-16 rate-sixteenth cutoff](sixteen-mca-constants.md) is determined for every field budget. At 13 errors the maximum is 45 for large fields of size congruent to two modulo three and 46 for the other large fields. This is a written proof with a packing and projective-incidence verifier. For $0\le B\le9$ the [four-rate formula](sixteen-mca-cubics.md#extending-the-budget-range) gives first failure at $\min(B,\lceil(n-k)/2\rceil)$ on every smooth domain of length at least 16, including the [last case at length 32](mca-quartic-triangles.md).

[The complete table through budget fifteen](mca-budget-fifteen.md#all-intermediate-budgets) now covers every smooth dyadic domain of length at least 16, all four rates and every positive width. At length 16 and half rate, [the eleven-scalar exclusion](mca-eleven.md) gives exactly ten bad scalars at four errors for $10\le B\le14$. Thus the first failing count is five for $10\le B\le15$. This combines a written proof and an exhaustive cyclotomic computation. Lean verifies the [second-moment step](../../../ArkLib/Research/ProximityGap/Frontier/McaElevenIncidence.lean).

The [secant bound](mca-secant-list.md) controls the number of bad labels by the larger of $e+1$ and the joint list size at doubled radius. Lean checks the bound directly on the MCA bad set. Two smooth examples show that the affine exception is necessary and that reducing the radius by even one site can fail. At length 32, [connected supports](mca-double-cover.md) force [two triangles sharing one edge](mca-quartic-triangles.md). In the final integer check 64 pairs survive disjointness and none retain the two required common sites. Thus at $k=16,B=8$ the maximum at seven errors is eight and the first failing count is eight. This is a written proof with an exhaustive integer verifier.

A [39-support reconstruction](mca-small-sample.md) gives a new written reduction at the half-rate predecessor for $n=2^{30}$. If a line has at least 268,435,457 bad scalars, **some** sample of at most 39 error sets determines the syndrome line with no field labels. The finite-field probe passed 1,728 reconstructions. Searching all such samples remains impractical.

At 268,435,455 errors in the half-rate code, [unlabeled reconstruction](mca-apolar-reconstruction.md) shows that any 89,478,488 of the error sets of a family exceeding 268,435,456 labels determine its syndrome line. With one marked syndrome given, 19 further supports suffice. When all supports are known, intersecting the spans of their pairwise unions recovers the line. The written result applies to arbitrary grids, and the control recovers all 18 hits on the 64-site example. Existence at production length on a smooth domain remains open.

Separate [three-rate](linear-mca-occupancy.md) and [quarter-rate](quarter-linear-mca-occupancy.md) written arguments bound the number of bad challenges linearly in length at specific radii beyond Johnson. At the two smaller named primes the five unknown MCA integers remain open. Lean verifies [uniqueness in a cleared cubic](../../../ArkLib/Research/ProximityGap/Frontier/HalfQuartetCubicUniqueness.lean) at the first field size. The [mark-only eigenline test](half-quartet-exceptional-ratios.md#a-linear-test-using-only-the-marks) and [eighth-rate restrictions](eighth-planar-progress.md) are written or computational.

In the sponsor range the list floors rise again and the rate-1/2 ceiling falls. For every prime $P_{\mathrm{BLS}}\le p<2^{256}$, every smooth domain of order $2^{30}$ and every width, the first failing list counts are at least **344,324,637 / 590,526,858 / 753,349,118 / 859,955,370** at rates 1/2, 1/4, 1/8, 1/16. The method is order-three interpolation on capped and truncated partition supports with a tiered separant charge; one order-four stage provably exceeds the budget. For $p<2^{255}$ both rate-1/2 ceilings are now **524,287,992**, by a two-anchor locator lift. At the second prime the kernel-checked MCA floors are now **310,289,902** at half rate and **529,979,156** at quarter rate, against written floors 313,250,001 and 534,425,001. The list inverse theorem is proved at agreement $k+1$ in characteristic zero: the product class is the unique maximal list for $n\ge64$ at rate 1/2, with a sharp stability gap. A fourth transfer-wall attempt refuted the three candidate separating inputs. It reduced the production pencil exclusions to one-ratio parity statements; these are kernel-checked, but they are a stronger sufficient hypothesis, not a new bound. [Sponsor bracket](../../../ArkLib/Research/ProximityGap/Frontier/SponsorRegimeBracketV4.lean) · [List floors](fourth-order-list-bounds.md) · [Rate-1/2 ceiling](sponsor-regime-ceilings.md) · [Second-prime floors](second-prime-kernel-floors.md) · [Inverse theorem](surveys/2026-11-29-list-inverse-theorem.md) · [Transfer inputs](surveys/2026-11-29-transfer-separating-inputs.md)

Three open benchmark cells now reduce, in Lean, to sharply stated algebraic questions. At first-prime half rate, failure on the first 17,605,043 counts of the MCA window is kernel-checked equivalent to a four-head allocation test, and every overrun yields four polynomials of degree at most $2^{29}-2$ splitting exactly $3+1$ at nearly every site. Safety at 268,435,457 therefore follows from bounding the number of such sites by $n-11$; a written classification lowers this to $n-9$. At second-prime eighth rate, every planar quartet near the lower end yields six interlocking twisted two-full pencils with twists of total degree at most 40, and the transverse family is excluded at 671,088,640. An exact computation over $\mathbb C$ finds no saturated planar quartet of degree 7 on $\mu_{64}$. At half rate, the beyond-Johnson primary equations of both written list chains are kernel-checked, and the written first-prime floor 319,373,769 follows on either prime from one per-factor hypothesis about 200 times weaker than the written per-factor bound. The characteristic-zero cubic benefit study is complete for this pass: its pointwise score form is refuted on every grid of at least 32 sites, and its MCA forms hold on every quotient tested. [First-prime half rate](p1-mca-half-four-word.md) · [Second-prime eighth rate](p2-mca-eighth-window.md) · [Half-rate list floors](half-list-kernel-floors.md) · [Cubic benefit](surveys/2026-11-29-cubic-benefit-char0.md)

The rate-$1/8$ list ceilings **920,649,729** (first prime) and **921,814,814** (second prime) are now kernel-checked on every smooth domain of order $2^{30}$ in every finite field, at every width: the first kernel-checked rate-$1/8$ ceilings below 922,746,881, and below the written values 920,811,049 and 921,826,181 that they replace. Each listed word agrees with the centre on 17 full fibres of the order-128 quotient, sixteen reserved anchor fibres and assigned sites; a kernel-evaluated dynamic program bounds the pairwise overlaps. The result refutes the rate-$1/8$ integers predicted by the structured-profile Conjecture E. The proof previously exhausted 18 GB because the kernel re-evaluated closed arithmetic; a statement-preserving restructuring now checks in 35 seconds. `CarbonMCAGenCurveIntervals` also compiles after a one-lemma repair and discharges the residual `CodingTheory.bchks25_rs_epsCA_item2_residual`; its $N=8192$ safe radii are dominated on prime fields by `ScaledSquarefreeSafety`. [Rate-1/8 theorem](../../../ArkLib/Research/ProximityGap/Frontier/ListCongruenceEighthR16.lean) · [Note](list-congruence-upper-bounds.md) · [Curve intervals](carbon-mcagen-curve-intervals.md) · [Kernel pitfalls](../../wiki/kernel-certificates.md)

In the sponsor's range ($P_{\mathrm{BLS}}\le p<2^{256}$, smooth domain of order $2^{30}$, every width) one kernel-checked theorem brackets both challenges at all four rates: lists in [343,717,678; 524,288,001], [589,792,335; 796,917,761], [752,465,496; 931,135,489], [858,958,761; 1,002,438,657], MCA in [332,922,881; 524,288,001], [570,425,345; 796,917,761], [734,003,201; 931,135,489], [843,055,105; 1,002,438,657]. New inputs are the order-three hidden-derivative rank bound (list floors up 4.8 to 8.5 million errors over order two), a signed one-anchor half-rate list failure at 524,288,001 errors for every field below $2^{256}$, and its MCA transfer. Separately, three independent attempts to transfer the characteristic-zero split-pencil classification to the named primes all end in sharp obstructions (characteristic-free identities, norm size, point counting), confirmed by a referee; explicit $\mathbb F_p$ pencils at the production shapes exist for $p>n$ at lengths 32 and 64. Two conjecture studies predict that every open benchmark cell equals its current upper endpoint and name the missing theorems (a cubic benefit bound for MCA, an inverse theorem for lists). [Bracket theorem](../../../ArkLib/Research/ProximityGap/Frontier/SponsorRegimeBracketV2.lean) · [Theory overview and conjectured answers](grand-challenge-theory.md#8-conjectured-answers-and-the-precise-missing-theorems) · [Transfer verdict](surveys/2026-11-28-transfer-wall-verdict.md) · [Endpoint audits](audits/README.md)

On every smooth domain of length $n=2^\nu\ge2^{30}$ over **every finite field**, at tolerance $2^{-128}$ and every positive width, the first failing MCA count at rates $1/4,1/8,1/16$ is **$\min(B,\max((n-k)/2,\lfloor B/2\rfloor))$** for every budget $B\le2(n-k-\lfloor(n-1)/3\rfloor)+1$; the only length-specific input of the $2^{30}$ proof, a characteristic bound, is replaced by a lemma valid for all dyadic lengths. On the second named field the kernel-checked MCA floors rise to **309,812,501** at half rate and **529,407,001** at quarter rate, from a guarded polar per-component price and a new two-surface assembly; the method saturates near these values, below the written endpoints 313,250,001 and 534,425,001. On the first named field at quarter rate, Lean reduces the first failure on $[447{,}392{,}428,\,459{,}815{,}893]$ to the maximal three-head root score of a coprime pair on the subgroup. Lean also refutes the draft polynomial MCA conjecture `mcaConjecture` with binary-field codes at slack $1/n$; this does not bear on either grand challenge. [Uniform two-head threshold](uniform-two-head-threshold.md) · [Second-prime polar floors](second-prime-polar-safety.md) · [Root-score reduction](carbon-mcap1-quarter-cubic-interval.md) · [Conjecture refutation](carbon-mcagen-conjecture-resolution.md) · [Status of every benchmark cell](grand-challenge-theory.md#the-benchmark-cells-n--230)

Thirteen modules from the stalled swarm branches are now on main after recompilation against current sources and an axiom audit; their notes were corrected to say exactly what Lean proves. At rate $1/16$, on every injective domain of length $n=16k\ge2^{30}$ in characteristic above $3n^2$, the first failing MCA count is **$\max(5n/8,\lfloor B/3\rfloor)$** for every budget from about $1.46n$ to $2n$: the three-head law and the five-eighths plateau, previously written results, are kernel-checked at every such length. On the second named field the eighth-rate lower endpoint **671,088,640** is kernel-checked end to end, and the kernel-checked half- and quarter-rate floors are 306,780,001 and 525,150,001. The polar per-component price behind the written half- and quarter-rate floors is now a Lean theorem; assembling it into those floors remains to be done. The remaining modules are building blocks or arithmetic certificates for written arguments; no other benchmark interval changes. [Theory overview and integration status](grand-challenge-theory.md) · [Uniform three-head threshold](../../../ArkLib/Research/ProximityGap/Frontier/UniformThreeHeadThreshold.lean) · [Second-prime kernel floors](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeUnconditionalSafety.lean) · [Polar component price](../../../ArkLib/Research/ProximityGap/Frontier/PolarNonlinearComponentCap.lean)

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

For the single 130-bit field $\mathbb F_{5700000067^4}$ on sixteen sites, both challenges now have exact numerical answers at **all four rates**. In rate order $1/2,1/4,1/8,1/16$, MCA first fails at **3, 3, 3, 3** errors and list decoding first fails at **6, 8, 11, 12**. Four explicit cubics realize the quarter-rate boundary over every field with a sixteenth root of unity. The same thresholds hold for every budget-three field whose subfield generated by a primitive sixteenth root has extension index at most three. [All four proofs, characteristic range and field verification](sixteen-all-rate-thresholds.md) · [Pair-minor norm certificate](mu16-pair-rank-transfer.md)

For the first named quarter-rate MCA problem, the optimum among attacks whose scalar differences come from the 32-site power quotient after removal of a common locator is **480,946,859 errors**, even allowing arbitrarily many collinear scalar multipliers. An earlier unrestricted witness would require a different family. [Exact quotient-family result](quarter-four-heads-32-fibers.md) A separate proof covers the three collision fibers of the cross ratio of four scaled monomials with arbitrary exponents on the full subgroup. Their three-head score is at most $9n/16$. [Monomial cross-ratio bound](quarter-monomial-cross-ratio.md)

For the first-prime quarter-rate MCA problem, three arbitrary targets of a cross ratio of four scaled monomials cannot improve the known three-head witness on normalized quotients of **64 sites or at least 512 sites**. The subsequent [128- and 256-site census](quarter-monomial-all-targets.md) covers the two intermediate sizes. On 128 sites, independently, a projectivity agreeing with a power at five sites must be a scaling or reciprocal scaling. [64-site census](quarter-monomial-mu64.md) · [512 through the full grid](quarter-monomial-moderate-quotients.md)

For the first named field, a cross ratio of four scaled monomials of reduced degree below $N/4$ sends fewer than $9N/16$ sites into any three target values on every normalized dyadic quotient of size $262144\le N\le2^{30}$. This excludes arbitrary choices of the three target values at those sizes. [Proof and computational controls](quarter-monomial-target-compression.md)

An earlier step in the complex classification restricted the possible odd parts to **1, 3 or 5**. A reflection identity excludes degree nine; the two remaining minority-pair patterns exclude degree seven. The individual named 128-site and common labeled 256-site transfers also apply to these exclusions. [Degree-nine proof](dyadic-nine-fiber-descent.md) · [Degree-seven proof](dyadic-seven-fiber-descent.md)

On a complex grid of power-of-two roots of unity, a rational function with three disjoint fibers of $d$ distinct grid sites must have **odd part of $d$ at most nine**. This rules out all three production successor degrees in characteristic zero. It also applies on each named 128-site subgroup and to common labeled configurations on the two 256-site subgroups. Whether such fibers exist on the full named $2^{30}$-site grids remains open. [Dyadic descent and limits of finite-field transfer](dyadic-three-fiber-descent.md)

At the first named quarter rate, the [fourth-word reduction](quarter-fourth-word.md) gives an exact decision by three or four collinear heads through **474,924,268 errors**. If the unrestricted first failure precedes the [four-head first failure](quarter-mca-four-collinear.md), it does so by one error, requires a three-head score of **4 modulo 6** and has only one additional scalar. The proof gives a rank test for that scalar. Lean verifies the cancellation, overlap and numerical implications. The classification and reconstruction are written arguments, and the production rank search remains open.

On the 128-site subgroups of the named fields, two disjoint fully split septics have no third fiber of size five. For sextics, a third fiber containing five sites must have six and be antipodal. Four sextics have at most **33** useful coincidences. Attainment would require a fourth word to meet each of three cubics in $X^2$ on five distinct sites. [Five-site enumeration and checked incidence pattern](mu128-five-site-pencils.md)

At length $2^{30}$, the **first and second designated fields** are respectively safe through **705,448,378 and 708,669,603 errors at eighth rate**, and **818,728,140 and 819,265,011 errors at sixteenth rate**. The bounds cover all centers and positive widths. The first eighth-rate proof combines a bound on words outside the differential equation with logarithmic cofactors. The other three budgets follow from degree bounds on the remaining factors. [Four proofs and exact verifier](low-rate-named-adaptive-cofactors.md)

On the 128-site subgroups of both named fields, a cyclic orbit of four septic words has at most **32 useful coincidences**. A direct calculation in each prime field treats all four scalar twists and all 620 possible opposite-root triples up to rotation. Any four-word list at 87 errors on this grid would have to come from another class. [Cyclic exclusion](mu128-cyclic-septic-diagonals.md)

On the first named eighth-rate code all centers are safe through **707,327,426 errors**. The contact orders of two solution graphs at a singular point control how many independent residue rows that point can contribute. A preceding slope-count argument already gives 706,522,120. [Contact-order proof](eighth-list-resonant-collisions.md) · [Slope-count proof](eighth-list-collision-multiplicities.md)

On the first named eighth-rate code every received word is now safe through **705,985,249 errors**, a gain of 536,871. A quartic discriminant bounds each candidate outside the main differential equation. For candidates on the equation, the same mean agreement controls both terms of the cofactor rank bound. [Proof and exact verifier](eighth-list-coupled-cofactor.md)

At half rate, **4391/6250 agreement** suffices for a list cap of **1,800,021** at every length in characteristic zero or above 20,000. The first named field is safe through **319,373,768 errors**. The proof uses the joint vanishing of two pole factors and the integer orders four and five in the local interpolation bound. [Proof and reproducible comparisons](half-list-cubic-primary.md#a-half-rate-bound-at-43916250-agreement)

At half rate, **703/1000 agreement** gives a uniform list cap of **1,800,019** in characteristic zero or above 20,000. The first designated field is safe through **318,901,321 errors**. On the second field a separate proof gives safety through **321,048,805 errors**. It bounds completely split fibers of a degree-two first integral by comparing square classes at its two branch values. [Uniform proof](half-list-cubic-primary.md#an-additional-resultant-gives-7031000-agreement) · [Second-prime proof](half-list-second-darboux.md)

At half rate, agreement on $88n/125$ sites leaves at most **1,800,018** words for every length and every injective grid in characteristic zero or above 20,000. Both designated half-rate codes are safe through **317,827,579 errors**. At quarter rate the second designated code is safe through **549,755,813 errors**. A quartic primary and a pole count prove the second bound. [Half-rate proof](half-list-cubic-primary.md) · [Quarter-rate proof](quarter-list-second-quartic-darboux.md)

On the 16-site half-rate subgroup in characteristic zero or above $2^{109}$, the exact worst list at five errors is **three**. On eligible fields of budget three in this characteristic range, MCA first fails at **three** errors and list decoding at **six**. The proof transfers the complete five-site support census using determinant norms. [Proof, census and witnesses](mu16-septic-list-large-characteristic.md)

On the 64-site subgroups of both designated primes, the maximum number of useful pair coincidences among four cubic words is exactly **16**. On 128 sites, three disjoint six-site fibers of a sextic pencil force all three supports to be antipodal. The resulting four-word bounds are 34 useful coincidences in degree six and 38 in degree seven. [Proof and independent prime-field evaluations](mu128-split-sextics.md)

At the second named sixteenth-rate MCA boundary, a four-word list built from a common multiplier and a power quotient would require a quotient of at least 256 sites. The 128-site exclusion enumerates 48,446 test orbits and verifies the surviving locator ratios at both primes. At 86 errors on those 128 sites the worst list is exactly three. [Septic pencil proof and verifier](mu128-septic-six-site-fibers.md)

On the second designated prime at quarter rate, the first list failure is at least **547,807,173**, an increase of **3,936,258 errors**. An over-budget list would force a degree-at-most-two first integral, whose differential equation has at most two poles counted with multiplicity. The only surviving factor gives at least three. [Second-prime proof and integer verifier](quarter-list-second-darboux.md)

On the 16,384-site subgroup of $\mathbb F_{8191^{10}}$ at rate $1/16$, **MCA first fails at 3 errors and list decoding at 10,754**. Six disjoint fibers of a new degree-1,023 polynomial pencil give four words with 5,631, 5,631, 5,630 and 5,630 agreements. Pair counting proves safety at the preceding count. Independent coefficient and projective evaluations agree at all 16,384 sites. [Complete proof and polynomial verifier](two-norm-cosets-list.md)

On the first designated prime at quarter rate, safety extends through **539,340,518 errors**. An oversized list would force at least 1,797,283 independent relations among polynomial cofactors and a first integral of ordinate degree at most 597. A moving branch permits at most 37,019 completely split fibers, fewer than the relations require. The proof uses tame good reduction for covers with distinct branch points. At the second-prime sixteenth-rate MCA pivot, a separate computation excludes all 46 tested elliptic support templates for a fourth list word under every projective relabelling of the 128-site quotient. [Cofactor proof and certificate](quarter-list-darboux-cofactors.md) · [Support-template exclusion and exact scope](septic-elliptic-lift.md)

At rate $1/16$ on the 8,192-site subgroup of the 130-bit field $\mathbb F_{8191^{10}}$, both challenges have exact first failures at tolerance $2^{-128}$ and every positive width. **MCA first fails at 3 errors and list decoding at 5,378.** Six disjoint 511-point fibers give four explicit words. A center attains 2,814 or more hits on each of them, while pair counting excludes four words at the preceding count. Two evaluation methods agree on all four words at every physical site. At length 64 the corresponding exact counts on the specified budget-three field are **3 and 44**. [Length 8,192 construction and verifier](norm-one-elliptic-list.md) · [Length 64 proof](cubic-list-padding.md)

At half rate, **1411/2000 agreement** gives a length-independent list cap of **1,200,018** over every injective grid and every positive width in characteristic zero or $p>20000$. Both named primes are safe through **316,216,967 errors**. The extra 536,871 errors follow from the order-seven quartic discriminant at order-four contact and separate constraints on repeated quartic factors. [Full proof and exact comparisons](half-list-joint-occupancy.md#a-stronger-agreement-bound-from-the-quartic-denominator)

At half rate, agreement on **353/500** of the sites leaves at most **1,000,016** words, at every positive length on any injective grid and at every positive width, in characteristic zero or $p>20000$. At both named primes this proves safety through **315,680,096 errors**, an increase of 288,396. The proof uses two successive homogeneous terms of a quadratic jet equation and keeps each site's possible contact orders and agreement weights together in the numerical bound. [Proof and rational certificate](half-list-joint-occupancy.md) · [Lean coefficient identities](../../../ArkLib/Research/ProximityGap/Frontier/PrimeHDSyzygyResultant.lean)

At rate $1/16$ on both designated length-$2^{30}$ domains, the maximum closed list has **exactly three** words at every positive width for each error count from **654,311,425 through 704,643,073**. At length 64 on the specified field with budget three, **44 errors** is the exact first failure. [Cubic constructions and matching upper bounds](cubic-list-padding.md)

At quarter rate, agreement on **249/500** of the sites leaves at most **510,014 words** at every positive length, on any injective grid and at every positive width, in characteristic zero or $p>\max(50000,1000n)$. At the designated length this raises the first-prime first-failure floor to **539,018,396**. For the first-prime half-rate MCA witness at 313,174,699 errors, the smallest positive number of physical sites at which a competing quartet of the permitted degree breaks a prescribed pair equality is exactly **134,217,730**. The construction realizes every chosen set of that size within thirteen identified quotient fibers. Across the first 17,895,697 unresolved errors, any MCA overrun would actually have to break at least 201,326,594 prescribed sites. [Quarter-rate theorem and verifier](quarter-list-four-term-uniform.md) · [Sharp MCA deformation distance](half-septic-deformation-distance.md)

At **538,870,914 quarter-rate errors**, the worst-case list on either named field has at most **510,014** words. Normalizing six distinct sections of the harmonic quotient gives a four-term equation in rational functions with common zero and pole support. Its height bound is incompatible with the number of odd valuations of the branch discriminant. [Proof and exact certificate](quarter-list-four-term-units.md)

The quarter-rate proof completes a length-independent list bound beyond Johnson at **all four prize rates**. In characteristic zero or $p>\max(10^6,1000n)$, agreement on $499999n/1000000$ sites leaves at most **60,000,015** words on every injective grid at every positive width. On the harmonic quotient, both $v_f$ and $1-v_f$ have zeros and poles in one small set. Their bounded heights contradict the branch height forced by the clean fibers. The finite comparisons run in exact arithmetic and Lean checks the orbit and cross-ratio identities. [Quarter-rate theorem](quarter-list-uniform-length.md) · [Orbit and height proof](quarter-list-orbit-units.md) · [All four rates](full-prize-review.md)

At quarter rate on the first named field, every received word at every positive width has at most $2^{30}$ list words through **538,870,914 errors**. Interpolating the rational section determined by the quartic Hessian gives a common finite pole set of at most 106,567,523 points. This raises the lower endpoint for first failure by 550,000 errors. [Midpoint proof and exact verifier](quarter-list-rational-midpoint.md)

At rates $1/8$ and $1/16$, every positive length and every injective grid in characteristic zero or greater than 425 satisfy list caps of **50,000** and **79,999** at agreement fractions **3533/10000** and **2499/10000**. At the first-prime MCA candidates, arbitrary half- and quarter-rate pencil triples must lose at least **17,895,697** and **17,895,696** sites in two successive rotations of orders at least eight and sixteen, respectively. [Length-independent list proofs](low-rate-uniform-lists.md) · [MCA rotation bounds](successor-fiber-rotation-distance.md)

At every positive length on every injective grid in characteristic zero or greater than 425, at most **19,999** polynomials of degree at most half the length can agree with one center on **181/256** of the sites. At first-prime quarter rate, the harmonic involution confines a logarithmic derivative to at most 113,875,580 finite poles, proving all-center safety through **538,320,914 errors**. [Length-independent half-rate proof](half-list-uniform-length.md) · [Quarter-rate safety proof](quarter-list-harmonic-logarithm.md)

Every half-rate ball through **315,391,700 errors** on either prime contains at most **1,800,015 words**. A quartic discriminant proves first-prime eighth-rate safety through **704,116,763 errors**. At rate $1/16$ the explicit first-prime list at 989,855,734 errors now contains at least **1,084,262,272 words**. [Half-rate second moment](half-list-quadratic-variance.md) · [Eighth-rate proof](eighth-list-quartic-discriminant.md) · [Sixteenth-rate construction](odd-product-sixteenth-locators.md)

At the first-prime MCA candidates of **268,435,457** half-rate errors and **447,392,428** quarter-rate errors, three complete fibers in a required pencil cannot be successive images under one Möbius map. The mixed derivative gives a ramification bound even for asymmetric triples. [Proof and finite controls](quarter-successor-mobius-progressions.md)

At half rate, every ball through **314,991,700 errors** on either named field contains at most **108,015 words**. At first-prime quarter rate, the polynomial solutions on any remaining differential equation would specialize a rational function to height at most 11,322. A nonzero determinant bounds their number and proves safety through **536,871,004 errors**. This puts every one of the eight named list endpoints strictly beyond Johnson at its actual field budget. [Half-rate proof](half-list-coefficient-derivatives.md) · [Quarter-rate proof](quarter-first-rational-observable.md)

At quarter rate, centers with **1,073,978,526** and **2,147,640,054** codewords exceed the first and second named budgets at **771,728,657** and **771,741,384** errors respectively. On a separate, explicit prime field, second-order interpolation gives simultaneous four-rate safety bounds at the literal 128-bit budget. [Quarter-rate witnesses](quarter-locator-reweighting.md) · [Four-rate common-field theorem](second-order-linear-jet-board.md#literal-128-bit-budgets-on-smooth-prime-fields)

The cubic primary interpolation gives all-center list safety through **816,806,371** and **697,616,763** errors at rates $1/16$ and $1/8$ on the first prime. On the second prime it gives **705,616,763** and **543,870,914** at rates $1/8$ and $1/4$. [Four proofs and exact comparisons](joint-list-contact-boards.md)

At the second-prime half-rate MCA pivot of **314,491,699 errors**, an overrun would place at least **466,186,464 bad fold scalars** on the fixed surfaces of derivative degree at most two or on regular nonintegrable projected equations of ordinate degree at least three. The scalar count for every irreducible quadratic projected equation is independent of its degree in the evaluation variable. [MCA reduction](folded-radial-mca.md) · [Quadratic section bound](quadratic-projected-sections.md)

On the second prime, the all-center first-failure floors at rates $1/4$ and $1/16$ are now **537,870,915** and **818,306,369**. At eighth rate explicit centers exceed the first and second prime budgets at **920,811,049** and **921,826,181 errors**. Their certified list sizes are 1,078,794,742 and 2,158,985,328 respectively. [Quarter-rate exterior-word proof](quarter-list-exterior-contact.md) · [Sixteenth-rate joint proof](sixteenth-list-joint-quotient.md) · [Eighth-rate construction](staggered-locator-anchors.md)

Plane intersection multiplicities now give all-center safety through **806,056,371 errors** at rate $1/16$ on the first prime and **695,116,763 errors** at rate $1/8$ on both primes. The eighth-rate proof bounds the entire list by fewer than $n$ words on either field. [Proof and exact certificate](linear-contact-quotient.md)

At rate $1/16$ on the second named prime, every center has at most $2n$ words through **810,406,368 errors**. A second interpolation on each candidate differential equation first gives 805,531,368. Assigning multiplicities from agreement counts at each site gives the stronger bound. On the first named prime at rate $1/8$, an explicit center exceeds its budget at **921,069,147 errors**. [Uniform proof](sixteenth-list-quotient-jets.md) · [Adaptive proof and certificate](sixteenth-list-adaptive-quotient.md) · [Explicit eighth-rate witness](antipodal-locator-backup.md)

Exploiting the pole-free degree-2 clearing polynomial $X(X - a)$ (`deg_shiftResidual` $\le r$), Lean cuts (`CarbonBGKM4ConfluentStepanovAndMoments`) graded shift-Stepanov condition counts to $DA + D(D - 1)/2$ (`shift_stepanov_count_many_graded`, `coset_shift_rectangular_many`), sharpening the $n = 2^{30}$ ($p > 2^{41}$) single-coset shift cap from $3{,}143{,}679$ down to $2{,}495{,}902 < 2^{22}$ (`production_coset_shift_count`, $20.6\%$ tighter) and bounding simultaneous shifts into any $4$ target cosets by $6{,}291{,}183$ (`production_fourCoset_shift_count`). Combined with exact difference-autocorrelation recursion (`rEnergy_succ_eq_diffCount_autocorr`), this establishes an unconditional $r$-fold additive-energy and $2r$-th Gauss-sum moment ladder $E_r(\mu_{2^{30}}) \le 2{,}495{,}903 \cdot 2^{30(2r - 2)}$ for all $r \ge 2$ (`production_moment_ladder_unconditional`, $430\times$ below $n^{2r-1}$), arbitrary-subcoset non-antipodal sextuple bounds (`production_crossCoset_sextuples_le`), unconditional sum-product expansion $|G + G| \ge 461{,}925{,}605{,}526 > 430\,|G|$ (`production_sumset_expansion_unconditional`), real-spectrum symmetry (`eta_eq_star_and_im_zero_of_neg_closed`), and unconditional exclusion of $1 \to 2$ Newton/Wick midpoint resonance on both designated primes $P_1, P_2$ (`firstPrime_midpoint_and_no_firstStep_defect`, `secondPrime_midpoint_and_no_firstStep_defect`). [Confluent Stepanov & moment ladder note](carbon-bgk-m4-confluent-stepanov-and-moments.md) · [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/CarbonBGKM4ConfluentStepanovAndMoments.lean) · [Arithmetic probe](../../../scripts/probes/probe_carbon_bgk_m4_stepanov_moments.py)

For four further length-$2^{30}$ smooth prime-field codes, the all-center list budgets sufficient at error fractions $1215/4096,2089/4096,2695/4096,3116/4096$ are $89n,59n,35n,22n$ in rate order. These improve the previous $407n,341n,263n,222n$ bounds at the same radii. The field examples have literal integer budgets matching the new bounds. [Differential families, isolated sections and prime certificates](first-order-integral-families.md)

Normalizing the differential curve lowers the sufficient budgets to $81n,53n,32n,20n$ while increasing the four safe error counts to **318,582,739, 547,807,172, 706,542,381 and 816,890,638**. Each budget occurs on an explicit smooth prime field. [Normalized-curve proof and the eight finite checks](first-order-normalized-curve.md)

Lean transports (`CarbonSYZMasterAuditAndF2Refutation`) `FirstPrimeSepticCores.over_budget` at $313{,}174{,}699 / 2^{30}$ via `epsMCA_mono` to the rate-$1/2$ SYZ strip predecessor $357{,}913{,}940 / 2^{30} < 1/3$ on `PrizeShapePrimeP30.P`, unconditionally refuting `SYZ66.StripSyzygyControlledCeiling` (F2) and the `SYZ46`–`SYZ66` census chain (`not_stripSyzygyControlledCeiling`, `not_badCountCeiling`, `not_countingDictionary`, `not_stripCensusBound`, `exists_stripPredecessor_overBudget_syzygy_stack`). The same module proves structural vacuity of `SYZ40.StripMasterHypothesis` (and `'`/`''`) at $U_{\mathrm{card}} = n$, refutes literal `SYZ40.UniformSylvesterInjective`, and constructs an explicit on-domain $4$-coset floor-attained constant-syzygy witness ($\delta_1 = d = \max(d,d,d)$) realizing `RegionSyzygyRealizable` $\cap$ `StrictBandCores` at $n = 2^{30}$ over both `ZMod PrizeShapePrimeP30.P` and `ZMod PrizeShapePrimeP30Second.P` with $\iota = 2^{27}$ and nontrivial in-budget Sylvester kernel (`firstPrime_strip_fourCoset_witness`, `secondPrime_strip_fourCoset_witness`). [Master audit & F2 refutation note](carbon-syz-master-audit-and-f2-refutation.md) · [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/CarbonSYZMasterAuditAndF2Refutation.lean) · [Verification probe](../../../scripts/probes/probe_carbon_syz_master_audit.py)

On the first prime, half-rate MCA failure through 286,331,153 errors reduces to four scalar polynomials and 15 equality counts. At the first unresolved quarter-rate list test, seven masks exclude the binary hyperplane construction under every reindexing. At eighth rate a list over budget would force at least 112,491,470 inequivalent rational functions with three split fibers on common prescribed sets. [MCA equivalence](four-head-partition-allocation.md) · [Quarter-rate obstruction](fano-mask-list-rigidity.md) · [Eighth-rate split fibers](first-eighth-split-neighbors.md)

Lean formalizes (`CarbonListSmoothFoldedRigidity`) exact $m$-way power-fiber coset folding (`sum_foldSlice_comp`, `eval_eq_on_fiber_iff_folded`) and truncated fiber multi-error excess accounting (`hammingDist_add_fiberExcess_eq`), proving defect-sensitive list descent on regularly fibered and smooth domains (`folded_family_card_le_base_lambda`, `smooth_folded_low_error_lambda_le`), together with algebraic common-$(k - 1)$-core star caps (`common_core_star_bound`) and saturated pairwise-$(k - 1)$ triangle / $K_4$ clique reductions (`saturated_triangle_three_split_pencil`, `saturated_four_clique_forces_three_split_pencil`) forcing positive-degree three-split monic locator pencils. It also proves the all-$k$, all-$s$ rate-$1/16$ pure-inclusion slack identity (`rate_sixteenth_inclusion_family_gap`) and explicit $n = 2^{30}$ all-field, all-domain, all-width list bounds at `J + 2` and `J + 3` (`rate_eighth_johnson_plus_two` $\le 8{,}589{,}934{,}703$, `rate_eighth_johnson_plus_three` $\le 58{,}139{,}264{,}338$, `rate_sixteenth_johnson_plus_two` $\le 17{,}179{,}869{,}712$, `rate_sixteenth_johnson_plus_three` $\le 68{,}719{,}480{,}960$, improving pure omission by $2.65\times$–$15.57\times$). [Smooth folded rigidity note](carbon-list-smooth-folded-rigidity.md) · [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/CarbonListSmoothFoldedRigidity.lean) · [Arithmetic probe](../../../scripts/probes/probe_carbon_list_smooth_folded_rigidity.py)

For odd subset sizes $k$ on subgroups of odd-order or $2$-power structure without $2$, Lean proves (`CarbonBGKCoreOrbitAndPeriodLaws`) free $G$-orbit divisibility $|G| \mid N_k(0)$, exact subset-sum Parseval identities and positive-excess lower bounds, kernel-checked `decide +kernel` disjointness of the $32$ cyclotomic cosets $\{1,\dots,32\}\cdot \mu_{2^{30}}$ and $992$ signed small-rational exclusions $\pm a/b \notin \mu_{2^{30}}$ ($1 \le a \ne b \le 32$) at both designated primes $P_1$ and $P_2$, the exact $32$-step harmonic period ladder $\sum_{h=1}^{32} \|\eta_{hc}\|^2 \le P_i - 2^{30}$, and the $|G|$-fold tightened per-frequency period bound $|G|\cdot \|\eta_b\|^{2r} \le |F|\cdot (2r-1)!!\cdot |G|^r$ under explicit `DCEnergyBound G r`. [Orbit & period note](carbon-bgk-core-orbit-and-period-laws.md) · [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/CarbonBGKCoreOrbitAndPeriodLaws.lean) · [Arithmetic probe](../../../scripts/probes/probe_carbon_bgk_core_orbit_period.py)

Lean formalizes (`CarbonBGKSixthMomentAndRecurrence`) the exact quotient-coset decomposition $E_3(H) = |H|\sum_u N(u)^2$ and divisibility $|H| \mid E_3(H)$, equivalence `DCEnergyBound H 3` $\leftrightarrow E_3(H) \le 15 n^3$ for $n^5 < q$, punctured norm-bin occupancy lower bounds ($\ge 192{,}153{,}582{,}490{,}528{,}435$ occupied bins on $\mu_{2^{30}}$ under explicit $E_3(H) \le 15 n^3$, $2.5\times$ above $76{,}861{,}433{,}640{,}456{,}466$) and finite-window polynomial-coefficient holonomic recurrence lower bounds ($r \ge 192{,}153{,}582{,}490{,}528{,}434$ over $p > 2^{60}$), together with the cross-coset $(2,2,2)$ Sidon-pair sextuple cap $\le 2m^3$ on $\mu_4$-cosets, $|K| \ge 5$ occupancy on $\mu_{65536}$, $n$-fold coset-reduced sixth-moment period cap, and specialized $P_1/P_2$ packages. [Sixth-moment & recurrence note](carbon-bgk-sixth-moment-and-recurrence.md) · [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/CarbonBGKSixthMomentAndRecurrence.lean) · [Arithmetic probe](../../../scripts/probes/probe_carbon_bgk_sixth_moment.py)

On the second named field the quarter-rate list first fails at **536,870,934 errors or later**. A shared double agreement consumes two degrees of a polynomial parameter difference. Weighted incidence on the exceptional sites together with the cubic deficit trace extends the all-center proof by fourteen errors beyond the reverse-contact bound, on every injective domain at every positive width. [Weighted coordinates](quarter-list-residual-jets.md) · [Final endpoint and exact verifier](quarter-list-weighted-deficit.md) · [Lean multiplicity bound](../../../ArkLib/Research/ProximityGap/Frontier/ComplementaryListPencil.lean)

Lean proves (`CarbonSYZMultiplicityThreeHrank`) that every injective-scalar G87 twisted syzygy $\sum L_i = \sum \gamma_i L_i = 0$ of $S_i$-anchored functionals is confined strictly to the multiplicity-$\ge 3$ locus $\mathcal{M}_3(S)$, so Lagrange interpolation eliminates any leaf witness with $|S_a \cap \mathcal{M}_3(S)| \le k$ without `SYZ56` pairwise overlap chaining. Consequently every 3-witness family with $|S_0 \cap S_1 \cap S_2| \le k$ has full G87 bridge rank, every peeled tight cover discharges `SYZ43`'s `hrank` ($2(|U| - k)$) and `RealizabilityCore` (instantiated at $n = 2^{30}, k = 2^{29}, t = 715{,}827{,}884$ both on the $K_4$ tight cover $|U| = 894{,}784{,}856$ and on a 4-witness family whose pairwise overlaps $477{,}218{,}590$ all lie strictly below $k$), whereas full-domain covers $|U| = n$ provably cannot realize $2(n - k)$ on non-codeword stacks. [Multiplicity-3 `hrank` note](carbon-syz-multiplicity-three-hrank.md) · [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/CarbonSYZMultiplicityThreeHrank.lean) · [Finite-field probe](../../../scripts/probes/probe_carbon_syz_mult3_hrank.py)

For any pairwise-coprime triple $(W_{AB}, W_{AC}, W_{BC})$ satisfying `BandStack a b c t k` and minimal syzygy product-degree $\delta_1$, Lean proves (`CarbonSYZMiddleSlotLiftGate`) that G172 interior slack kills the second $\mu$-basis ramp identically so the in-budget syzygy window has exact dimension $(k - t) - \delta_1$, and embeds the quotient of locally degree-$< k$ 3-core glued words modulo $\mathrm{RS}[\Omega, k]$ injectively into that window. Combined with a universal syndrome-rank-1 collapse lemma ($\dim_F M \le 1 \implies \mathrm{mcaBadCount} \le 1$ over every finite field and radius), every 3-core pair-degenerate stack lift on the PR #528 middle-band family $(d, d, d, d - 2, 2d - 1, d + 1)$ satisfies `SylvesterInjective` and $\mathrm{mcaBadCount} = 0$, while every $(6, 6, 6, 2, 10, 7)$ first-middle-slot witness (including `SYZ72` over $\mathbb{F}_{41}$) has $\mathrm{mcaBadCount} \le 1 < 19$ over **every** finite field; multi-scalar 3-core lifts require $(k - t) - \delta_1 \ge 2$. [Stack-lift gate note](carbon-syz-middle-slot-lift-gate.md) · [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/CarbonSYZMiddleSlotLiftGate.lean) · [Verification probe](../../../scripts/probes/probe_carbon_syz_middle_lift_gate.py)

Using the derivative-capped first-order mixed-volume bound at $\tau = 2K - 3$, Lean proves a uniform-in-$b$ scaling law (`CarbonListTightFirstOrder`) over every field of characteristic zero or $\ge n$ and every interleaving width, cutting all twelve published `128b` and `4096b` linear list-size constants by **$4.94\times$ to $8.88\times$** and adding low-budget ($M = 3$, constants $222n$–$407n$) and ultra-fine `65536b` certificates ($20314/65536$, $34801/65536$, $44611/65536$, $51226/65536$ with constants $< 2^{31}n$). On every smooth length-$2^{30}$ evaluation domain over $\mathbb{F}_p$ with $2^{189} \le p < 2^{256}$ (including `FourRateListPrime246.K`, BLS12-381 scalar, and Pasta), this upgrades the two-sided 128-bit `RankReview.listAnswer` brackets to $[332{,}824{,}577,\, 528{,}482{,}305]$, $[570{,}179{,}585,\, 796{,}917{,}761]$, $[730{,}906{,}625,\, 931{,}135{,}489]$, and $[839{,}286{,}785,\, 1{,}002{,}438{,}657]$ (`+18.33M` to `+36.79M` errors above Johnson). [Tight first-order note](carbon-list-tight-first-order.md) · [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/CarbonListTightFirstOrder.lean) · [Arithmetic probe](../../../scripts/probes/probe_carbon_list_tight_first_order.py)

At quarter rate on the second named field, every closed list ball through **536,870,919 errors** has at most $2^{31}$ words on every injective grid and at every positive width. A second contact estimate bounds the number of polynomial sections outside one irreducible differential equation. For general lengths satisfying $n\ge2^{46}(j+1)^4$, the budget $2n$ holds with $\lfloor\sqrt{n(k-1)}\rfloor-j$ required agreements at all four integral prize rates in characteristic above $2n$. [Production proof](quarter-list-reverse-contacts.md) · [Length-uniform argument](quarter-list-moving-jets.md#a-length-uniform-window-beyond-the-quarter-rate-johnson-radius)

On the `(n - k)`-dimensional syndrome quotient $V$ of any linear code $\ker H$, Lean proves the normalized spectral incidence bridge (`#(s_1^\perp) \cdot |F| = |V|` for $s_1 \ne 0$, bounding far-coset MCA bad-scalar deviation from $|F|\,|S|/|V|$ by $(1 - |F|/|V|) B$ with zero $|F|$-loss) together with a Parseval lower bound $|S|(|V| - |S|) \le (|V| - 1) B^2$ excluding phase-forgetting $O(n)$ uniform bounds in codimension $\ge 2$. The same module unconditionally refutes the unguarded workbench residual `WorstCaseIncidenceBound` ($H \ne 0, b \ge 1, B < |F|$) and `_PrizeFloorOfBGK`'s linear-budget BGK-to-above-Johnson MCA upgrade across all four rates on the first designated prime and at rates $1/8, 1/16$ across all smooth length-$2^{30}$ codes with $\lfloor |F|/2^{128}\rfloor \le 1{,}163{,}220{,}311$ (covering the $[2^{158}, 2^{158}+2^{144}]$ Wick sixth-moment split-prime window), while certifying an explicit above-Johnson separation at **694,116,763 errors** on the second prime at rate $1/8$ where worst-case list decoding stays within budget ($\le 1{,}660{,}990{,}722 \le 2^{31}$) and MCA fails. [Bridge resolution note](carbon-bgk-prize-bridge-resolution.md) · [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/CarbonBGKPrizeBridgeResolution.lean) · [Arithmetic probe](../../../scripts/probes/probe_carbon_bgk_lint_and_bridge.py)

On the second named length-$2^{30}$ field the all-center list first-failure floors at rates $1/2,1/8,1/16$ are now **314,491,713**, **694,116,792** and **805,306,404**. These are gains of 13, 28 and 33 errors. At quarter rate, every center is safe at 536,870,914 errors by the [moving-section proof](quarter-list-moving-jets.md). [Support-matrix bound](spectral-deficit-list.md) · [Quarter-rate pencil](complementary-list-pencil.md)

On every injective domain of the same length over the second named prime, MCA is safe through **313,250,000** half-rate errors and **534,425,000** quarter-rate errors. At the first-prime quarter-rate successor, fixing the first fiber and the uncovered sites leaves at most two completions. The union of the three fibers must also pass a supersingular elliptic-curve test. [MCA safety proof](core-multiplicity-mca.md) · [Fiber and union tests](split-pencil-square-completions.md)

In any characteristic-zero field and at every dyadic order $2^m$ with no height hypothesis, every nonsingular trace-zero projectivity exchanging four disjoint pairs of $2^m$-th roots of unity is either negation $x\mapsto -x$ or a reciprocal map $x\mapsto t/x$. Lean now checks this packaged characteristic-zero and complex statement directly from the seven-site projectivity rigidity theorem and the four-pair minor reduction, closing the all-orders complex formalization noted in `dyadic-involution-pairs.md`; transfer to prime fields continues to require $12^{\varphi(2^m)}<p^2$. A companion audit isolates `NonlinearComponentCap` and height-one branch regularity (`regularOnPlaneBranches`) as the exact remaining geometric inputs behind the written second-prime MCA safety bounds. [Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/CarbonAlgDyadicComplexDihedral.lean) · [Written-geometry audit](carbon-alg-written-geometry-map.md) · [Background note](dyadic-involution-pairs.md)

At the two second-prime Johnson pivots on length-$2^{30}$ codes (**314,491,699** half-rate errors, $t^2-nd=1{,}082{,}833{,}961$, and **536,870,913** quarter-rate errors, $t^2-nd=1$), Lean proves an exact prefix-sum room obstruction (`CarbonMCAP2PivotRank`): an ordinary uniform-order mixed-Hasse shape $(r,v,s)$ has no dimension surplus whenever $v\le r$ or $4r^2\delta+d^2+4rd^2\le 4rdt$. Any positive-surplus interpolant therefore requires $r>110{,}255{,}990$ at half rate and $r>72{,}057{,}593{,}769{,}492{,}479$ at quarter rate, with $v>r$. Under the constructibility bound $r\le s+1$, a single quarter-rate surface already has scalar degree $s>2^{31}$ and any two half-rate surfaces have single-resultant allowance $s_1 v_2>2^{31}$, exceeding the 128-bit budget $2^{31}$; thus ordinary two-surface mixed-Hasse interpolation and value resultants cannot cross either Johnson pivot. [Pivot rank room](carbon-mcap2-pivot-rank.md) · [Lean no-go](../../../ArkLib/Research/ProximityGap/Frontier/CarbonMCAP2PivotRank.lean) · [Integer probe](../../../scripts/probes/probe_carbon_mcap2_pivot_rank.py)

On every injective length-$2^{30}$ domain over the second named prime, MCA is safe through **313,234,000** errors at half rate and **534,325,000** at quarter rate, at every positive width. Removing shared factors from both interpolation surfaces bounds the bad-scalar counts by **2,145,566,228** and **2,146,821,341**, respectively, against a budget of **2,147,483,648**. Lean checks the interpolation and degree allocations. The argument for the Gauss map and its dual curve is written. [Proof](shared-factor-degrees.md) · [Lean certificates](../../../ArkLib/Research/ProximityGap/Frontier/SharedFactorDegrees.lean)

At the first-prime quarter-rate successor **447,392,428 errors** (and across `[447,392,428, 480,946,858]`), replacing Corvaja–Zannier Prop. 2 with a large-characteristic Wronskian GCD bound raises the sheet-stabilizer subdegree floor $4.92\times$ from **9,085,508 to 44,739,240**, cuts permutation rank from **31 to at most 8**, eliminates inner degrees **19,173,961** and **38,347,922** (leaving only `2` and `134,217,727`), forces whole-pencil excess $E_R \ge 268{,}435{,}414/671{,}088{,}649 > 0.399999932$, proves Kummer height floors $H \ge 108/4/3$ and non-dihedral degree floors $12{,}463{,}075$ / $19{,}173{,}962$, and eliminates **100% of degree-$2^{25}$ dihedral reflection pullbacks on $\mu_{64}$** on both designated primes (`28,336` odd and `47,251` even orbits exhausted at $m=101, 103$, zero degree-7 hits, plus pure-integer norm bounds $< 2^{156}$). Lean certifies the valuation/Wronskian algebra, Kummer determinant bounds, and dihedral reduction; the curve-theoretic Kummer/Wronskian lifts are written proofs. [Wronskian suborbits](quarter-split-wronskian-suborbits.md) · [Interval pullbacks](quarter-interval-wronskian-pullbacks.md) · [$\mu_{64}$ dihedral exclusion](quarter-mu64-dihedral-exclusion.md)

At **671,088,640 errors** at rate $1/8$ on the second prime, Lean extends power-slope exclusions from exact saturation `(1,1,1,1)` to **all five open noncollinear four-head profiles `(1,1,1,1)` through `(1,1,1,5)`** (`0 ≤ s ≤ 4`), refutes all six boundary power triples unconditionally via polynomial coset sparsity, and unifies the one-power companion degree floor **$B \ge 7{,}479{,}697$** across all five profiles. [Near-saturated powers proof](eighth-near-saturated-powers.md) · [Lean formalization](../../../ArkLib/Research/ProximityGap/Frontier/EighthNearSaturatedPowers.lean)

For beyond-Johnson interleaved list decoding on arbitrary injective domains and positive widths, Lean proves degree-2/3 Hahn dual-eigenvalue bounds, simultaneous `(s, r)` inclusion–omission bounds, higher-erasure fiber rigidity (`|E| ≤ s·k`), and division-free Kopparty–Sha thin-shell bounds. At $n=2^{30}$, rate-$1/16$ `J+1` drops to $4.00n$ (`4,294,967,340`), rate-$1/4$ `J+1` drops $5.33\times$ (`6.44B`), rate-$1/8$ `J+2` drops $3.96\times$ (`5.74B`), explicit sub-$2^{61}$ bounds extend $+4{,}799 / +8{,}192 / +10{,}592 / +12{,}288$ errors past Johnson, and any over-budget designated-prime `J+1`/`J+2` ball has every codeword confined to a thin shell of width $+15{,}050..+47{,}064$ above $A_J$. [List bounds doc](cubic-hahn-list-bounds.md) · [Cubic Hahn](../../../ArkLib/Research/ProximityGap/Frontier/CubicHahnJohnson.lean) · [Mixed inclusion–omission](../../../ArkLib/Research/ProximityGap/Frontier/MixedInclusionOmissionJohnson.lean) · [Hint boundary shell](../../../ArkLib/Research/ProximityGap/Frontier/HintBoundaryShell.lean)

For Paley discrepancy on smooth subgroups, Lean formalizes general-degree triangular Stepanov–Weil character-sum bounds (exact deg-3/4/6 tight constants), all-order $2r$-th shifted Paley moments, an **18-bit improvement** on production transversal discrepancy ($|A| \ge 2^{59}$ on both $p_1, p_2$, vs $2^{77}$ previously), exact dyadic-tower antipodal descent, and Mellin–Jacobi coset elliptic trace cancellation $|\sum_{\lambda \in aH} L(\lambda)| \le q$ without Deligne. [Paley moments & dyadic tower](paley-higher-moments-and-dyadic-tower.md) · [Hyperelliptic Stepanov](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean) · [Subgroup higher moments](../../../ArkLib/Research/ProximityGap/Frontier/PaleySubgroupHigherMoment.lean) · [Mellin–Jacobi](../../../ArkLib/Research/ProximityGap/Frontier/PaleyMellinJacobi.lean)

At quarter rate on the second named prime, the first MCA failure is between **533,150,001 and 553,648,129 errors**. At the predecessor the two interpolation surfaces leave one resultant for all noncommon factors. Sharing the companion degree across all common nonlinear factors bounds the total at **2,128,352,044** bad scalars, with **19,131,604** below budget. The Gauss-graph and tangent duality arguments are written proofs. Lean checks the surfaces, shared resultant, arithmetic conditions and population sum. [Proof and certificate](quarter-common-factor-degrees.md)

At half rate on the second named prime, first MCA failure lies between **312,800,001 and 387,740,104 errors** on the designated subgroup. Every injective domain is safe at the predecessor. Sparse surface polars and a shared companion degree bound the count by **2,115,023,520** bad scalars, with **32,460,128** to spare. The intersection arguments are written. Lean checks both surfaces and the allocation. [Half-rate proof and verification](half-sparse-gauss-window.md)

At quarter rate on the second named prime, the first failing MCA count is in **[529,940,001, 553,648,129]**. The new safety proof charges every rational tangent outside the common line to its missing regular agreements and denominator degree. A weighted interpolant supplies the third degree constraint. All 9,880 residual inequalities fit, including scalar-only factors, with **1,238,985 labels** to spare. The surface construction and finite inequalities have Lean certificates. The logarithmic height and polar intersection steps are written arguments. [Transverse tangent bound](quarter-transverse-tangents.md)

At the first quarter-rate successor, **447,392,428 errors**, every potential over-budget pencil has combined ramification index at zero and infinity at most **100,527,252**. Its lowest-degree nonzero polynomial has degree at least **167,908,203**. Equal power sums at odd frequencies and at twice-odd frequencies force two of the three fibers to consist of whole four-point blocks, contrary to their required size, whenever the index bound is exceeded. For a pencil factoring through squaring the combined index is at most **97,129,336**. Candidates with smaller ramification remain open. [Proof and exact arithmetic](quarter-successor-split-pencil.md#ramification-at-zero-and-infinity)

Any first-prime quarter-successor pencil has an indecomposable rational factor of degree **at least 19,173,961** whose geometric monodromy is the full alternating or symmetric group on its sheets. The whole pencil has that alternating group as a composition factor. A squarefree-degree classification and a finite order test leave two classical point actions, and both violate the published genus-zero bound. This excludes solvable monodromy even for pencils with a quadratic inner map. Existence with the required large monodromy remains open. [Proof and verification scope](quarter-split-pencil-pullbacks.md#a-primitive-factor-must-have-alternating-or-symmetric-monodromy)

Every sheet-stabilizer orbit of a hypothetical first-prime quarter-successor pencil has size one or at least **9,085,508**. Its geometric permutation rank is at most **31**. An optimized two-parameter subgroup estimate forces a genus of at least **87,102,540,359,181** for the ordered-pair curve of its large primitive stage. At prefix degree **19,173,961**, the primitive stage has at least four branch points. The whole pencil excludes inertia signatures $(2,3,b)$ with $b\le10$. [Subdegree proof, six Lean checks and numerical bounds](quarter-split-suborbits.md)

The large primitive stage of a quarter-successor pencil cannot be a **$(2,3,7)$ triangle cover** at any of the four possible prefix degrees. At prefix degree **19,173,961**, no three-branch stage has an inertia generator of order two. At **38,347,922** a $(2,4,c)$ triangle requires $c\ge228$. A variance bound on the genus of the ordered-pair curve and a subgroup torsion estimate give an explicit inequality for every branch signature, including either quadratic source involution. [Proof and four numerical bounds](quarter-split-branch-orders.md)

At quarter rate on the second named prime, every injective length-$2^{30}$ domain is safe through **525,150,000 errors** at every positive width. A third interpolant lowers its jet order at sites belonging to any of three rich cores. It contains every remaining polynomial witness and bounds the total bad-scalar count by **2,081,389,015**, including scalar-only factors. This extends the earlier tangent-height estimate by **450,000 errors**. The tangent determinant bound reaches **529,350,000 errors** at this rate. Lean checks the interpolants and count. The nonlinear estimate uses the written tangent-height argument. [Proof and verification scope](quarter-core-weighted-jets.md)

At rate one eighth on the second named prime, every injective length-$2^{30}$ domain is safe through **671,088,639 errors** at every positive width. On the named subgroup the first failure is in **[671,088,640, 679,477,248]**. The safety proof bounds all 3,370 factor allocations and uses one constant projective involution to control the only saturated four-head case. Lean checks the two interpolants, finite degree allocations, deficit arithmetic and the constant-form identity. The nonlinear tangent estimate uses a written geometric argument; independently, the safety statement is a Lean theorem end to end through the logarithmic per-component price (2026-11-29). [Safety proof and verification scope](eighth-rich-head-safety.md) · [Kernel-checked safety](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeUnconditionalSafety.lean) · [Kernel-checked failure witness](../../../ArkLib/Research/ProximityGap/Frontier/EighthTransverseAttack.lean)

At **671,088,640 errors** on that field, an overrun requires four rich heads with no three collinear and sorted fresh-site deficits $(1,1,1,q)$ with $q\le5$. All three opposite-direction pairings obey a common polynomial relation of degree at most $q-1$, singular at no more than eight evaluation sites. Existence of an overrun at this count remains open. [Quartet reduction and interpolation obstruction](eighth-rich-head-safety.md#at-exactly-five-eighths) The primary surface of value degree 16 and total degree 335 is optimal in total degree among all positive-surplus mixed-Hasse shapes of value degree at most 16. The smallest attainable value degree is 14, requiring total degree 511,305,640. [All five feasible families](eighth-rich-head-safety.md#minimum-value-degree-of-a-mixed-hasse-interpolant)

In the saturated eighth-rate profile $(1,1,1,1)$, three Möbius transforms of powers cannot realize the six required coincidence sets. With one power slope the larger arbitrary companion has degree at least **7,479,698**. At the quarter-rate seam two power slopes in an overrun have combined degree at most **46,340**. [Proof by counting multiplicative translates](saturated-power-translations.md)

The rectangular hyperbola construction at half rate now has exact one-fresh first-failure counts of **357,913,942** and **402,653,185** errors on the two named primes. For every positive quotient degree and every rectangle obeying the construction’s locator and separator degree allocation, the preceding counts allow at most 715,827,884 and 2,013,265,925 one-fresh labels. A three-head first-prime example has 1,073,741,828 bad scalars at the next count, while the second-prime six-head example has 2,415,919,114. Independent verified replay accepted 29,854 declarations for the two restricted label caps and the two actual failure witnesses. The unrestricted first-prime bound is earlier and the second-prime unrestricted predecessor remains open. [Class definition, incidence proof and both witnesses](second-prime-hyperbola-grid.md#how-early-a-rectangular-hyperbola-grid-can-fail)

At half rate on the second named subgroup, six tetrahedron edges lower the unrestricted first-failure upper bound to **387,740,104 errors**, an improvement of **14,913,081**. Four power fibers have three owners each. After reserving 402,653,182 common roots, 44,739,241 sites take a received value outside all heads and supply six labels each. The same pair has **2,147,483,649** distinct bad scalars at every dimension from 536,870,912 through 686,001,719 and every positive width. Independent verified replay accepted 29,716 declarations. The exact first failure remains open. [Proof and count](second-prime-tetrahedron.md) · [Lean witness](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeTetrahedron.lean)

For **every smooth dyadic length $n\ge16$** at half rate and $e=\lfloor n/3\rfloor$, three parabola secants give **$3(e+1)$ distinct bad scalars at $e$ errors** whenever the field has at least $\binom{3(e+1)}2$ elements. In the simple one-fresh secant graph class this is the exact maximum, and the length-sized budget first fails at this step. On the first designated prime the three heads attain 1,073,741,826 labels at 357,913,941 errors. The theorem covers all coset orderings, finite extension fields and positive interleaving widths. [Proof and exact construction-class boundary](second-prime-tetrahedron.md#three-secants-attain-the-exact-third-length-step-for-every-dyadic-length)

At the second-prime half-rate step of **402,653,185 errors**, ten secants on five vertex fibers yield **4,026,531,860 distinct bad scalars** on one received pair. This improves the earlier six-head count by 1,610,612,746. The new count is the exact one-fresh maximum among simple secant graphs whose ordinary multiple agreements come from incident edges at a vertex fiber. This whole class has first failure at that step for every integer budget from **2,415,919,110 through 4,026,531,859**. For the smaller 128-bit budget, the only graph in this class that can fail earlier is the complete tetrahedron, regardless of rational quotient degree or domain. [Witness, proof and construction class](second-prime-tetrahedron.md#ten-secants-on-five-vertices-and-an-exact-mass-within-the-construction)

Allowing arbitrary rational reparameterizations of the 16-node tetrahedron leaves its first over-budget count at **387,740,104** on the second prime. The only possibly better degree is three and it would need four completely split vertex fibers. All seven normalized named-field candidates have at most three. On 32 nodes the exhaustive quintic test has zero solutions in 3,199 five-set orbits. The sextic test with two full fibers has 19 exact hits, all with fourth-largest fiber at most four. A surviving sextic must have vertex sizes exactly **6,5,5,5** and admit no nonidentity dihedral symmetry accompanied by a target projectivity. Interpolation excludes all three involution types. A surviving septic needs four fibers of size at least six. Lean checks the size constraints and the integer sieve verifies the finite classifications. [Derivation and reproduction](second-prime-tetrahedron.md#rational-quotients-on-sixteen-and-thirty-two-nodes)

At rate one eighth on the second named prime, Lean proves that a single construction gives at least **2,148,807,811** bad scalars on one received pair at **679,477,248 errors**, at every positive interleaving width. Its four defining cores each have 394,264,575 sites. Thirteen quotient fibers suffice for the variable fractional-linear maps, and the collision allowance leaves 1,324,163 labels above budget. The same mass holds for every dimension from 134,217,728 to 394,264,575. [Construction](eighth-transverse-mobius.md) · [Lean endpoint](../../../ArkLib/Research/ProximityGap/Frontier/EighthTransverseAttack.lean)

The **679,477,248-error** eighth-rate attack is exact among four-head witnesses for which three heads have a common direction and their scalar differences, after a common locator, factor through the sixty-fourth-root quotient. The fourth head and the number of fresh sites per witness are unrestricted. A production-field census covering 35,337,933,180 anchor/support pairs rules out the only stronger degree-seven root count. A private-core counting argument excludes the preceding error count. A further 110-anchor census rules out even a six-site third fiber of two septics, and every extremal sextic descends through $X^2$ to one of **33** cubic-pencil orbits on the thirty-second roots. An attaining primitive direction must have degree one or two. [Complete census, proof and verification](eighth-quotient-septic.md)

At the first dimension above the exact sixteenth-rate window, **71,582,790**, a freely chosen production-length domain over a finite extension admits **2,147,483,654** actual bad scalars at **715,827,881 errors**. Marked fibers give sharp first crossings of the fixed integer budget $2n$ at the next three successive error levels when the domain and field may vary. The field-size denominator in the probability depends on the extension. On the named prime itself, an explicit 34-site domain has 72 literal bad scalars at 21 errors in dimension four. The production marked roots have not been placed in the designated subgroup. [Construction, schedules and prime-field reconstruction](three-head-marked-fibers.md)

At the second named prime the first MCA failure on every injective length-$2^{30}$ domain lies in **[715,827,881, 715,827,882]** through dimension **71,582,790**, in **[715,827,880, 715,827,882]** through **71,582,792**, and in **[715,827,879, 715,827,882]** through **73,688,168**, for dimensions at least two. A third-moment argument extends a ten-error bracket through **77,807,386**. At the sharp nine-outside-label case a fixed projective involution gives at most nine distinct directions for fifteen necessary slots. Lean verifies the incidence inequalities, the third-moment test and the interpolant. The nonlinear section bound and the global assembly are written. [Full table and proof](three-head-successor-incidence.md)

At the second prime, every dimension $2\le k\le76,695,848$ has its first MCA failure between **715,827,878 and 715,827,882** errors on every injective domain of length $2^{30}$ and at every positive width. This extends the dimension range by 5,113,059 above the exact window. At the predecessor, every outside witness belongs to a fourth head if there are at least two such witnesses. That head carries at most 14 labels. Lean verifies the actual residual count; the reduction through nonlinear factors is a written proof. At the first dimension beyond the exact window, failure at 715,827,881 additionally requires three disjoint split fibers of a coprime pencil of degree at least 23,860,930. [Proof and scope](three-head-residual-secant.md)

At the second production prime and length $2^{30}$, the written lower bounds on the first MCA failure improve to **309,800,001** at half rate and **529,350,001** at quarter rate, on every injective domain and at every positive width. At eighth rate the new allocation leaves **19,208,893** labels of slack at the already established safe count of **671,088,639**. A separate determinant estimate reaches **696,254,464 errors** at eighth rate for witnesses on a single nonlinear component of total degree at most 25 and coordinate weight at most 754,974,719. Such a component carries at most **140,161** labels even though $t^2<n(k-1)$. The geometric bridges use tame normalization and plane-curve duality. Lean checks the determinant with actual rational tangent coordinates, the surface ranks and every factor allocation. [Proof and numerical scope](tangent-polar-windows.md)

## Verified results and open cases

| Question | Result | Verification |
|---|---|---|
| A sufficient polynomial witness for the second-prime quarter-rate MCA sign | If the named subgroup admits disjoint full degree-268,435,454 root sets for $P,Q,P-Q$, one received pair yields **2,147,483,650 distinct bad scalars** at 536,870,913 errors. This puts the unrestricted MCA supremum strictly below Johnson at every positive width. Existence of the pencil in this field remains open. | [Single pair, mass and strict comparison](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeTransversePencil.lean) |
| Pairwise support constraints at the first open quarter-rate list count | At 536,870,914 errors on the first named prime, Lean constructs $2^{30}+1$ distinct candidate supports, each of size 536,870,910 with every pair overlapping in at most 268,435,455 sites. These supports meet the usual agreement constraints and exceed the list budget. Under the natural exponent indexing, five of these masks force their polynomial words to coincide. Seven masks exclude this entire family under arbitrary indexing in odd characteristic. Other support families remain possible. [Fano incidence proof](fano-mask-list-rigidity.md) | [Natural-index obstruction](../../../ArkLib/Research/ProximityGap/Frontier/FiveHeadFiberRigidity.lean) · [Formal packing](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSupportPackingBarrier.lean) · [Construction](oriented-fiber-list-bounds.md#pairwise-support-packing-at-the-first-open-quarter-rate-step) |
| Simultaneous Johnson equality at any supplied tolerance | Under $q<2^{256}$ one smooth code can realize both cutoffs at Johnson exactly in dimension one and at or above the following tolerances, in rate order: $2/(2^{256}-189)$, $6/(2^{256}-435)$, $28/(2^{256}-2063)$, $120/(2^{256}-2063)$. The three denominators are certified prime and are the largest admissible field orders. | [Complete criterion](../../../ArkLib/Research/ProximityGap/JointJohnsonFieldCeiling.lean) · [Field-order certificates](../../../ArkLib/Research/ProximityGap/Frontier/PrizeFieldCeiling.lean) |
| Exact dimension-one list size and first failure | For $t>0$ required agreements the maximum list size is $\min(q^m,\lfloor n/t\rfloor)$, and at $t=0$ it is $q^m$. With integer budget $B<q^m$ the first failing count is $n-\lfloor n/(B+1)\rfloor$. For $B\ge q^m$ every radius passes. The public evaluator runs this formula without constructing the domain. | [List theorem](../../../ArkLib/Research/ProximityGap/DimensionOneList.lean) · [Executable](../../../ArkLib/Research/ProximityGap/RankExecutable.lean) |
| Actual MCA and simultaneous equality with Johnson | At 128-bit tolerance a smooth code over a field below $2^{256}$ can have MCA cutoff equal to Johnson exactly when $k=1$, or when $n=16$ and $k=2$. A single supplied code can realize both list and MCA equality exactly in dimension one. At length 16 the two individual witnesses use different fields. | [MCA classification](../../../ArkLib/Research/ProximityGap/JohnsonMcaRealization.lean) · [Simultaneous classification](../../../ArkLib/Research/ProximityGap/JointJohnsonEquality.lean) |
| Actual list equality with Johnson | At 128-bit tolerance there exists a field below $2^{256}$ and a smooth domain whose list cutoff equals Johnson at all positive widths exactly for $k=1$, or $k=2$ with $n=4$ or $16$. On the 16-point subgroup of $\mathrm{GF}(17^{32})$, the first list failure is at 12 errors and the first MCA failure is at six. | [Classification and witnesses](../../../ArkLib/Research/ProximityGap/JohnsonEqualityClassification.lean) · [Joint example](../../../ArkLib/Research/ProximityGap/JohnsonPrimePowerList.lean) |
| Earlier four-rate bounds at every larger smooth length | Write $n=mh$, where $h$ is 256, 256, 256 or 512 in descending rate order, and $j=hk/n$. At $q<2^{256}$ both 128-bit budgets fail by $(h-j-2)m+1$ errors, uniformly over fields and positive widths. The rate-$1/8$ maximum $223/256$ can therefore be attained only at length 256. The same count with $h=1024,1024,1024,2048$ gives MCA probability one and some list larger than $q^2$. | [List proof and equality case](../../../ArkLib/Research/ProximityGap/SmoothReservedListBoundary.lean) · [MCA proof and numerical counts](../../../ArkLib/Research/ProximityGap/SmoothReservedMcaBoundary.lean) |
| A whole safe list count beyond Johnson | On any injective domain of $n\ge256$ points, the first integer error count strictly above the finite Johnson radius has list size at most $40n,32n,14n,14n$, respectively. When the budget covers the relevant bound, the first failing count is at least one integer later. | [Multiple-omission proof](../../../ArkLib/Research/ProximityGap/Frontier/MultipleOmissionJohnson.lean) · [Two-sided rank answer](../../../ArkLib/Research/ProximityGap/SmoothListRankBracket.lean) |
| First-prime quarter-rate decision at 447,392,428 errors | A line exceeds the $2^{30}$ budget at this count exactly when degree-268,435,454 polynomials $P,Q,P-Q$ have three disjoint full root sets in the supplied domain. In that case the maximum is **1,073,741,826** bad scalars. The proof derives one uncovered site and three exact overlaps from any failure. Whether the designated subgroup admits such polynomials remains open. | [Equivalence and exact mass](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSuccessorSplitCriterion.lean) · [Geometric proof](quarter-successor-split-pencil.md) |
| Sharp uniform rate-$1/8$ list bound | Among all smooth codes of length at least 256 over $q<2^{256}$, the largest possible first-failure radius is **223/256** at tolerance $2^{-128}$ and every positive width. The length-256 BLS12-381 scalar subgroup attains it. A supplied larger domain can fail earlier. | [Sharp global threshold](../../../ArkLib/Research/ProximityGap/SmoothEighthListBoundary.lean) |
| Uniform capacity gap for both grand challenges | On every smooth domain over $q<2^{256}$ at positive width, both 128-bit budgets fail at rates 1/2, 1/4, 1/8, 1/16 by radii **127/256, 191/256, 223/256, 479/512**, respectively, once the length reaches the corresponding denominator. MCA error is 1 and some list exceeds $q^2$ by **511/1024, 767/1024, 895/1024, 1919/2048** at the corresponding minimum lengths. These gaps below the rate complement persist as length increases. | [Four-rate upper bounds](../../../ArkLib/Research/ProximityGap/SmoothPrizeCapacityTable.lean) · [Power-map proof for lists](../../../ArkLib/Research/ProximityGap/Frontier/SmoothPowerListDescent.lean) |
| Equality with Johnson on every smooth prize code | The finite-length Johnson radius lies on the Hamming grid exactly when $k=1$, or $k=2$ and $n$ is square. From dimension four, both operational cutoffs differ strictly from Johnson at every tolerance. On the second named field, half- and quarter-rate MCA lie above Johnson exactly when the closed tests at 314,491,699 and 536,870,913 errors, respectively, pass. Those two tests remain undecided. | [Grid classification](../../../ArkLib/Research/ProximityGap/JohnsonGridEquality.lean) · [Named decision theorems](../../../ArkLib/Research/ProximityGap/SecondPrimeJohnsonPivot.lean) |
| Johnson comparison on the two designated primes at length $2^{30}$ | All eight list suprema are strictly above the real finite-length Johnson radius at every positive width. MCA lies strictly below it at all four rates on the first prime and at rates $1/8,1/16$ on the second. At rate $1/8$ on the second prime, a closed ball at 694,116,763 errors, the first integer above Johnson, has at most 1,660,990,722 codewords. The other two MCA signs remain open. The list comparison extends to any smooth dyadic length $n\ge64$ and any tolerance with $\lfloor q\varepsilon\rfloor\ge n$. | [General list theorem](../../../ArkLib/Research/ProximityGap/JohnsonListBoundary.lean) · [Designated-prime MCA and list proofs](../../../ArkLib/Research/ProximityGap/DesignatedPrimeJohnson.lean) |
| Both operational thresholds on a supplied code | At every eligible dimension, every positive list width and any nonnegative tolerance, finite support-rank tests give the first failing count or certify safety through radius one. The executable fallback tests at most $\lfloor\log_2 n\rfloor+2$ error counts. The supports at a single count can still be impractical to enumerate. | [Universal Lean proof](../../../ArkLib/Research/ProximityGap/RankReview.lean) · [Verified binary search](../../../ArkLib/Research/ProximityGap/RankBinarySearch.lean) · [Endpoint convention](../../../ArkLib/Research/ProximityGap/RankBoundary.lean) |
| Exact low-rate MCA thresholds on all smooth length-$2^{30}$ domains | Write $B=\lfloor q/2^{128}\rfloor$, $a=(n-k)/2$. The first failure is $\min(B,\max(a,\lfloor B/2\rfloor))$ from budget zero through **894,784,857**, **1,163,220,311** and **1,297,438,039** at rates $1/4,1/8,1/16$, respectively. Every finite field admitting the domain and every positive width are covered. The production evaluator also returns the exact higher-budget three-head answer at rate $1/16$. | [Uniform proof](../../../ArkLib/Research/ProximityGap/Frontier/SmoothTwoHeadProduction.lean) · [Executable answers](../../../ArkLib/Research/ProximityGap/SmoothProductionMcaExecutable.lean) |
| Exact list evaluation from the parameters | On every smooth code of positive width, the product witness at $k+1$ agreements and packing at $k+2$ give a computable budget interval with first failure $n-k-1$. It includes a length-64, rate-sixteenth case with exact cutoff $59/64$ over the 145-bit field of order $65537^9$. At budget one the evaluator directly computes the four known production cutoffs. A checked obstruction excludes every coefficient depth of this adjacent product/packing method at the eight designated large-budget cutoffs. | [Proof, evaluator and remaining limits](full-prize-review.md) |
| MCA at small budgets on every injective domain | If $k+B+1\le n$ and $k+3\max(B-1,0)\le n$, the first failure is exactly $B$ errors. The evaluator computes it from three integers. At the budget-one production prime the four MCA counts execute directly without enumerating field labels. | [Certified evaluator](../../../ArkLib/Research/ProximityGap/RankExecutable.lean) · [Length-$2^{30}$ execution tests](../../../ArkLib/Tests/ProximityPrize/GrandChallengeReview.lean) |
| Both challenges in sufficiently large fields | If the integer budget covers both $\binom{n}{k}$ and $\binom{n}{k+1}$ at tolerance $ε<1$, every MCA radius through one is safe and the first failing list count is $n-k+1$ at every positive width. On positive even lengths the exact 128-bit criterion for these answers at every eligible rate is $q\ge 2^{128}\binom{n}{\lfloor n/2\rfloor}$. | [Closed joint thresholds](../../../ArkLib/Research/ProximityGap/JointLargeFieldReview.lean) · [Converse](../../../ArkLib/Research/ProximityGap/JointLargeFieldCriterion.lean) |
| Largest safe real MCA radius at 128-bit tolerance | For an eligible supplied smooth domain with $q<2^{256}$, a greatest safe radius exists exactly when $\binom{n}{k+1}\le\lfloor q/2^{128}\rfloor$. It then equals one. | [Attainment criterion](../../../ArkLib/Research/ProximityGap/JointAdjacentFieldReview.lean) |
| Position relative to capacity | The sponsor’s capacity count is the minimum distance $n-k+1$. Any MCA first failure occurs at least two errors earlier, by $n-k-1$. For lists at any tolerance $ε<1$ the first failure is $n-k+1$ exactly when $\binom nk\le\lfloor εq\rfloor$, and otherwise occurs by $n-k$. Both statements hold at every eligible rate. | [Capacity comparisons](../../../ArkLib/Research/ProximityGap/CapacityBoundaryReview.lean) |
| Sharp length limits for the two large-field answers | At 128-bit tolerance and $q<2^{256}$ the largest dyadic length admitting the joint outcome is **128** for rates $1/2,1/4,1/8$ and **256** at rate $1/16$. The BLS12-381 scalar field realizes every eligible length up to those limits. Above them MCA fails by $n-k-1$ errors and lists by $n-k$. | [Universal upper bounds and realizing domains](../../../ArkLib/Research/ProximityGap/JointDyadicCeilings.lean) |
| Error probability at large lengths near capacity | On **every injective domain** with $q<2^{256}$, the worst MCA probability is exactly one from $n-k-1$ errors onward, and the worst list at $n-k$ errors has more than $q^2$ words, from length 1024 at the three higher rates and 2048 at rate $1/16$. This holds at every positive width. | [Saturation theorem](../../../ArkLib/Research/ProximityGap/JointDyadicCeilings.lean) |
| Complete numerical example at length $2^{30}$ | On the certified prime $11·2^{125}+1$ the MCA first failure is 1 at all four rates. The list first failures are 268435457, 402653185, 469762049 and 503316481, at every positive width. | [Literal Lean table](../../../ArkLib/Research/ProximityGap/RankProductionDomain.lean) · [Comparison with the Johnson radius](../../../ArkLib/Research/ProximityGap/RankJohnsonComparison.lean) |
| Both challenges on every smooth length-32 domain with $3928630\le B=\lfloor q/2^{128}\rfloor\le10518299$ | In decreasing rate order MCA first fails at 14 and 23 errors, then stays safe through radius one at the two lower rates. Lists first fail at 15, 24, 29 and 31 errors. Both classifications cover every positive width. The prime $17·2^{147}+1$ realizes this interval. | [Uniform proofs](../../../ArkLib/Research/ProximityGap/Frontier/FourRateBudget32.lean) · [Certified prime and domain](../../../ArkLib/Research/ProximityGap/Frontier/FourRatePrime152.lean) |
| Cross-check at length 128, prime of order $65\cdot2^{239}+1$ | In decreasing rate order the rank formulas give MCA first failures 62, all-safe, all-safe, all-safe and list first failures 63, 97, 113, 121 for every positive width. | [Literal numerical equality in Lean](../../../ArkLib/Research/ProximityGap/RankKnownDomain.lean) |
| Locators on the dyadic quotients at the two named primes | At **83,886,079** agreements, any center on the first prime has at most **840,756,069** words from all dyadic orders through 128 except order-128 degree nine, together with order-256 degrees 0–8, 18 with at most eight unpaired roots, and 19–256. On the second field the same family plus order-256 degree nine has at most **2,069,043,626** words. Each quotient and degree may have its own fixed numerator and multiplier. | [Prime-specific proof and counts](dyadic-locator-prime-specific-union.md) · [Baseline occupancy](locator-baseline-occupancy.md) · [Named-field signature counts](antipodal-locator-fresh-energy.md) |
| Rate-$1/16$ lists at the two named primes | The first failing error counts are at most **989,855,734** and **989,855,741**, respectively. The two received words have at least **1,075,401,692** and **2,183,380,672** distinct nearby codewords at these counts. The first prime gains eleven agreements by distinguishing the locator sign on fifteen fibers and changing one fiber’s selection. The second gains four by counting repeated candidates. Matching safety bounds remain open. | [Closed-ball witnesses, orbit count and replay](sixteenth-locator-union.md) |
| First unresolved production list counts on both named fields | Among received polynomials of degree at most the required number of agreements, the exact worst lists have **3, 3, 3, 1** words in descending rate order. At a different radius the monomial center $X^{k+4}$ admits **more than $10^{31}$** words in full rotation orbits. | [Sharp degree-restricted list bounds](low-degree-center-list-rigidity.md) · [Monomial centers and finite-field templates](character-orbit-lists.md) |
| Rational centers with several poles among the quotient sites | On the order-64 quotient of either named prime, three poles allow at most $2^{29}$ messages attaining the ordinary-root degree bound. Five poles give the same cap at order 128. Both are below the smaller list budget of $2^{30}$. | [Proof and verification of the projection ranks](projective-locator-information.md) |
| Quarter- and eighth-rate lists on the two named production domains | At every positive width, the first prime exceeds its list budget by **771,728,668** errors at quarter rate and **921,069,160** at eighth rate. The second exceeds its budget by **771,741,388** and **921,883,348** errors, respectively. Each bound uses one received word. Pairwise intersections across rotated anchors account for repeated codewords. | [Construction and counts](rotated-locator-union.md) · [Finite verifier](../../../scripts/probes/probe_rotated_locator_union.py) · [Formal allocation](../../../ArkLib/Research/ProximityGap/Frontier/DistributedAnchorListCensus.lean) |
| Half-rate lists on every smooth length-$2^{30}$ domain | Fourteen closed-ball populations hold over every eligible finite field and at every positive width. The designated budgets fail by **500,520,279** and **502,025,926** errors with at least **1,083,281,690** and **2,187,212,111** distinct words. The exact first failures remain open. | [Smooth-domain Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/SmoothSignedListProfile.lean) · [Fourteen explicit bounds](signed-two-anchor-lists.md#fourteen-budgets-on-arbitrary-smooth-domains) |
| Exact dimension-one MCA error at arbitrary lengths | If $2048\le t\le n$, $t^2\ge256n$ and $q>4n^3$, the worst-case error is an explicit maximum at **just two** integer center counts, on every injective domain and at every positive width. At production length this proves the formula down to **524,288 agreements**, where the maximum is **549,757,387,265** bad labels. | [Uniform weighted-line proof](exact-repetition-mass.md#a-two-candidate-formula-uniform-in-length) |
| Exact dimension-one MCA error across production radii | For both named primes and every agreement count $2^{21}\le t\le2^{30}$, a maximum over at most 512 integers gives the actual worst bad-label mass. At the adjacent first-prime counts it is **1,073,741,822** and **1,073,741,826**; at the second prime it is **2,147,483,641** and **2,147,483,658**. Any domain and positive width are covered over fields of size $q>4n^3$. | [Written weighted-line proof, matching construction and 863 exact interval certificates](exact-repetition-mass.md) |
| Dimension-one MCA at the first prime, length $2^{30}$ | The last safe error count is **805,306,366** and the first failure is **805,306,367**. The classification covers every injective domain and every positive width. Two repeated parabola points and $2^{29}$ singleton points exceed the budget by one at the failure count. | [Exact radius and safety at every real radius](../../../ArkLib/Research/ProximityGap/Frontier/RepetitionFirstPrimeThreshold.lean) · [Weighted line proof](repetition-four-center-threshold.md#two-centers-at-the-first-prime) |
| Every positive dimension through rate $1/16$ at the second designated prime, length $2^{30}$ | First failure is **939,524,095** in dimension one and **715,827,882** at all dimensions from 2 through 67,108,864. For every injective domain and positive width, a radius is safe precisely below that first failing count divided by $2^{30}$. | [Lean classification](../../../ArkLib/Research/ProximityGap/Frontier/RepetitionSecondPrimeThreshold.lean) · [Proof at dimension one](repetition-four-center-threshold.md) |
| Half-rate MCA at the second designated prime, length $2^{30}$ | The named first failing count is at most **380,283,564**, where six cyclic Lagrange cubics supply **2,281,701,386** bad scalars ([cyclic-cubic witness](second-prime-cyclic-cubics.md), improving the earlier tetrahedron ceiling **387,740,104**, where six tetrahedron edges supplied **2,147,483,649**). The earlier **402,653,185** ceiling holds on every smooth half-rate domain of this length, including extension fields, whenever $q\ge2^{128}$ and its 128-bit budget is below 2,415,919,114. Six polynomial heads give **2,415,919,114** distinct bad scalars on a single received pair. The budget is 2,147,483,648. The kernel-checked lower bound is **282,513,457** and the written Hodge bound is **299,100,001**. | [Named tetrahedron witness](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeTetrahedron.lean) · [Named construction](second-prime-tetrahedron.md) · [Uniform field theorem](../../../ArkLib/Research/ProximityGap/Frontier/SmoothHyperbolaGrid.lean) · [Named witness](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeHyperbolaGrid.lean) · [Construction](second-prime-hyperbola-grid.md) · [Checked safety](../../../ArkLib/Research/ProximityGap/Frontier/HalfRatePopulationCover.lean) · [Written safety](weighted-hodge-windows.md) |
| Half-rate MCA at the first designated prime and length $2^{30}$ | Lean places the first failing error count in **[268435457, 313174699]**. At the upper endpoint one received pair has **1073741825** distinct bad scalars, one above the budget. Safety at 313174698 remains open. | [Formal failure and supremum bound](../../../ArkLib/Research/ProximityGap/Frontier/FirstPrimeSepticCores.lean) · [Lower bound](../../../ArkLib/Research/ProximityGap/Frontier/ApolarHalfBreakpoint.lean) |
| Prescribed quadratic Paley discrepancy | At sizes asymptotic to $\sqrt p$, the relative discrepancy is at most $\sqrt3/2+o(1)$. Two interpolation determinants recover the signed sum at each shift. A uniform power saving for all polynomial-size sets remains open. | [Square-root-scale Lean bound](../../../ArkLib/Research/ProximityGap/Frontier/PaleyBalancedLimit.lean) · [Signed determinant identity](../../../ArkLib/Research/ProximityGap/Frontier/PaleySignedFactorization.lean) |
| Prescribed Paley sets in projective coordinates | Any two parallel progressions of length at least $p^{1/4+\epsilon}$ have a power saving for arbitrary dense subsets and vertex signs. A bounded-doubling chart gives the four-site rank law above $p^{1/3+\epsilon}$ and cancellation against every sufficiently large partner above $p^{4/9+\epsilon}$. | [Interval rank equivalence](paley-two-interval-rank.md) · [Small-doubling hypotheses and exponents](paley-projective-doubling.md) |
| Signed Paley rectangles at the square-root scale | The $\sqrt3/2+o(1)$ relative bound holds with arbitrary signs on both sides. At $p\equiv1\pmod4$, every domain of size $(1+o(1))\sqrt p$ has at most $13/16+o(1)$ singular four-site minors in proportion. | [Signed determinant, exact factorization and finite checks](paley-signed-square-root.md) |
| Uniform Paley discrepancy | It suffices to test the four-site rank law on sets avoiding all polynomial relations of any prescribed bounded degree, arity and small coefficient height. Even with these exclusions, conditioning singleton moment matrices on logarithmically many sites still admits extreme fourth moments. The uniform rank law is open. | [Strategy and failed implications](paley-discrepancy-strategy.md) · [Lean selection and algebraic reduction](paley-generic-restriction.md) · [Anchored tests](paley-anchored-mellin-tests.md) |
| Paley discrepancy as a single character sum | On a set $H$ closed under inversion and subtraction from one, join distinct elements when their quotient belongs to $H$. It suffices to bound the quadratic sum on supports where subtraction from one preserves edges and each neighborhood consists of four disjoint polynomial-size cliques of a common size. The reduction goes both ways. A logarithmic size requirement fails. | [Proof and reconstruction tests](paley-ratio-support.md) · [Lean changes of anchors](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRatioReanchor.lean) · [Lean score balance](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRatioBalance.lean) |
| Paley signs after changing chart | For a fixed rational test with a mixed odd factor whose zero set moves under projectivities, the mean fourth power of the normalized weighted sum over charts is $O(1/n+1/\sqrt p)$ at minimum input size $n$. The weights may depend on the chart. The original difference is invariant up to vertex signs. The proof is written, with a finite translated-array theorem in Lean. | [Proof and obstruction](paley-rational-amplification.md) · [Nonlinear maps and higher moments](paley-rational-families.md) · [Adaptive trace](../../../ArkLib/Research/ProximityGap/Frontier/PaleyAdaptiveTrace.lean) · [Translated arrays](../../../ArkLib/Research/ProximityGap/Frontier/PaleyTranslatedArrays.lean) |
| Paley minors and extremal sets | At size $n\sim\sqrt p$ for $p\equiv1\bmod4$, the singular proportion is at most $0.738152+o(1)$. A clique of size $n\ge6$ satisfies $2n^2-n+10\le p$. For $p\equiv3\bmod4$ the singular proportion has a positive lower bound if $n/\sqrt p\to c>\sqrt2$. These are written deductions with selected Lean lemmas. | [Sorted responses](paley-prefix-operator.md) · [Residual jets](paley-clique-residual-jets.md) · [Odd coefficients](paley-clique-odd-jets.md) · [Last three cases](paley-clique-short-quotient.md) · [Tournament cuts](paley-tournament-cuts.md) |
| Odd projections and quadratic residue codes | The written binary distance bound is $(d+1)^2\ge2p+2$ for prime lengths $p\equiv\pm1\bmod8$, with [equality exactly at $7,17,31,71$](paley-odd-equality.md). For linear quaternary codes at $p\equiv\pm3\bmod8$ the [sharpened bound](paley-different-colors.md) is $(d+1)^2\ge3p+3$ except at $3,5,13$. These give bounds for the local minimum degree of Paley graphs. | [Proof and finite checks](paley-local-degree.md) |
| Repeating a projected rectangle | A [count of projective copies](paley-projection-count.md) bounds the amplification from embedding a single rectangle. Bias-preserving restrictions can have at most $d$ full copies in distinct homogeneous directions in any lift with power-saving hyperplane concentration. This is sharp. | [Lean root and incidence lemmas](../../../ArkLib/Research/ProximityGap/Frontier/PaleyProjectionCount.lean) · [Probe](../../../scripts/probes/probe_paley_projection_count.py) |
| Projective maps with fixed entrywise weights | [Spectral truncation](paley-masked-surface.md) preserves the exceptional count on each bounded-degree surface and over all projectivities. In particular the sampled-involution result below allows an arbitrary prescribed bounded matrix of weights. The count still permits the identity. | [Lean estimates](../../../ArkLib/Research/ProximityGap/Frontier/PaleyMaskedSurface.lean) · [Gram checks](../../../scripts/probes/probe_paley_masked_surface.py) |
| Involutions selected by a rectangle | For disjoint $n$-sets with $p^{1/5+\epsilon}\le n\le\sqrt p$, [the involution swapping two sampled pairs](paley-paired-involutions.md) gives a power saving for the expected normalized operator norm between the original sets. The determinant sign giving the four-corner correlation remains uncontrolled. | [Lean identities and cutoff](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPairedInvolutions.lean) · [Checks](../../../scripts/probes/probe_paley_paired_involutions.py) |
| Projections with dependent rows | The written [flat contraction argument](paley-projection-contraction.md) gives moment error $O(p^{t-1}\rho^{r-1}+p^t m^{-r})$ for arbitrary sources with largest hyperplane mass $\rho$. A product example requires a concentration term. | [Lean homotopy lemmas](../../../ArkLib/Research/ProximityGap/Frontier/PaleyProjectionContraction.lean) · [Checks](../../../scripts/probes/probe_paley_projection_contraction.py) |
| Mixed projection moments | [Counting bad intersections](paley-mixed-projections.md) lowers the cubic moment parameter to $\max(3,\lceil2/\epsilon\rceil)$. A second bound handles prescribed entrywise weights, then arbitrary injections of column labels. These written results still allow one exceptional direction. | [Lean replacement lemma](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPairedArrangement.lean) · [Finite checks](../../../scripts/probes/probe_paley_mixed_projections.py) |
| Cubic projections | For a prescribed set and offset, a written argument gives a power saving for almost every cubic projection against every adaptive polynomial-size partner. It allows a prescribed cubic denominator. The [identity direction](paley-paired-arrangement.md#a-limitation-at-the-identity) remains uncontrolled. Lean checks coefficient recovery in the double-cover argument. | [Projection estimate](paley-paired-arrangement.md) · [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPairedArrangement.lean) |
| Fourth trace at area $p$ | For any rectangle of area at least $p$ and smaller side $b$, the [joint signed estimate](paley-joint-trace.md) gives a written fourth-trace bound $0.614092431+1/b+2/b^2$. It improves all nine [weighted bounds](paley-weighted-trace.md) and adds four thresholds. Lean checks the scalar inequalities. The sparse power saving is open. | [Rational enclosures](../../../scripts/probes/probe_paley_joint_trace.py) · [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyJointTrace.lean) |
| Square bases on a Paley level | In a written reduction, a biased rectangle can retain simultaneous square bases for sign products and negative-entry indicators, together with the low moment prescriptions. Extra balanced rows can carry the bases. Lean checks the common pivots and the intervals of powers. | [Reduction](paley-mask-basis.md) · [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyMaskBasis.lean) |
| Quadratic rank-one degree defect | A written argument gives $(a-1)(b-1)\le(p-3)/2-\delta\sqrt p$ for an unspecified absolute $\delta>0$ at large primes, assuming $a,b\ge4$ and exact rank one. The [moving-center step](paley-moving-center.md) uses [auxiliary primes](paley-multiplier-primes.md). Only scalar identities are formalized. | [Argument and certificates](paley-rank-one-defect.md) · [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRankOneDefect.lean) |
| Unequal sides in rank-one rectangles | With $m=a-1$, $n=b-1$, $3\le m\le n$ and $s=(p-1)/r-1-mn>0$, the written bound $n\le 2m+2s-4$ holds in every character order $r\ge2$ except one orbit at $(p,r,m,n,s)=(79,2,4,9,2)$. Lean checks three arithmetic steps. | [Differential argument](paley-rank-one-unequal.md) · [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRankOneUnequal.lean) |
| Rank-one Paley rectangles | For disjoint projective sets of sizes $4\le a\le b$, if vertex signs make the quadratic rectangle constant, then $(a-1)(b-1)\le(p-7)/2$ except at $(p,a,b)=(23,4,4),(29,4,5),(37,5,5),(73,6,8)$. The [moment calculation](paley-rank-one-moments.md) extends the [quadratic classification](paley-rank-one-slack.md) to every order $r\ge2$. There are six exceptional tuples for $(a-1)(b-1)>(p-1)/r-3$ in total. Lean checks the bracket argument, quadratic equality elimination and [two local identities](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRankOneSlack.lean). | [Two-sided interpolation](paley-rank-one-equality.md) · [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRankOneEquality.lean) |
| Lists of weights on Paley columns | The restricted test permits positive weights on every column, simultaneous vanishing for polynomially many powers of the weights and a direct sum of weighted row spaces. Lean checks the local power-sum cutoff over commutative rings. | [List argument](paley-power-lists.md) · [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPowerLists.lean) |
| Divisibility on a Paley rectangle | The full discrepancy conjecture reduces to rectangles with constant column sum and almost uniform integer weights annihilating prescribed mixed moments modulo $p$. Lean proves the selection bounds. At logarithmic row counts even all sign products can pass. | [Reduction and obstruction](paley-divisible-contacts.md) · [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyDivisibleContacts.lean) |
| Signed Paley correlations from global factors | A written identity splits the ordered determinant into two factors. Their two vanishing orders on an exterior fiber are triangular numbers whose difference determines the signed Gram entry up to an explicit character twist. Lean verifies the interpolation and common-sign implication from the parity checks. | [Signed fibers](paley-signed-fiber.md) |
| Recovering Paley correlations on a prescribed square | For disjoint sources and targets of comparable size $p^\beta$, $0<\beta<1/5$, all contacts outside the distinct target pairs determine the two-block determinant up to scalar for large primes. A bound on the recovered orders remains open. Lean checks Frobenius permutation from both interpolation kernels. | [Companion and erasure proof](paley-jet-companion.md) |
| Paley on arbitrary projective sources | Two complementary determinants meet only at rational squarefree quadratic forms with absolute character sum at least three. The written proof gives exact local lengths and a curve estimate. Lean verifies the polygon areas and both totals given the moment inputs. The bound on a sparse Cartesian family remains insufficient. | [Complementary determinants](paley-jet-area.md) |
| Paley with number-field boxes | For balanced boxes from a fixed integral basis, the written product threshold is $mn\ge p^{1/2+\epsilon}$ against any polynomial-size partner. Varying fields and unequal lengths have an explicit multiplication-matrix cost. Lean verifies the two trace and reduction identities. | [Number-field packing](paley-field-packing.md) |
| Paley interpolation and projective replication | Signed spaces for two columns recover absolute Gram entries. Spanning three or more can lose them all. Lean proves rigidity and a majority condition, with exact ranks checked separately. Sampling inside a hypothetical biased rectangle gives a written obstruction to adding full-block bounds. | [Shared spans](paley-shared-span.md) · [Weighted replication](paley-weighted-replication.md) |
| Paley by clustering at one contributing slope | With one bounded-doubling set and an arbitrary polynomial-size partner, the written operator estimate reaches balanced sizes $p^{8/27+\epsilon}$ or product $mn\ge p^{27/44+\epsilon}$. Lean checks the intercept injection and edge count. | [Cover by intercepts](paley-intercept-cover.md) |
| Paley with bounded doubling on just one side | A second application of the relative-map estimate gives a written operator bound at balanced sizes $p^{19/64+\epsilon}$ or product $mn\ge p^{8/13+\epsilon}$. Lean verifies the conditional intercept and slope bounds and two energy inequalities. | [Iterated maps](paley-iterated-maps.md) · [Affine energy](paley-affine-energy.md) |
| Paley with a progression and an arbitrary partner | For polynomial-size sets with $mn\ge p^{1/2+\epsilon}$, one set of bounded density loss in an arithmetic progression suffices for an operator norm saving. Lean proves the Fourier inequality for different functions at each step. The analytic argument is written. | [Packing dilates](paley-dilation-packing.md) |
| Paley bounds with one structured side and with two directions | One bounded-doubling side suffices at $mn\ge p^{5/8+\epsilon}$ with both sizes polynomial. Two length-$H$ progressions with no nonzero direction relation of height below $H$ give cancellation already at $H\ge p^{1/6+\epsilon}$ in the short range. Lean verifies the two slope inequalities. The bounds are written. | [Mixed slopes](paley-mixed-slopes.md) · [Optimized steps](paley-optimized-steps.md) |
| Paley discrepancy by affine amplification | Two bounded-doubling sets in a common chart give cancellation for $mn\ge p^{1/2+\epsilon}$ with polynomial individual sizes. With only one such set an arbitrary partner is allowed for $m,n\ge p^{1/3-\kappa(K)}$. Lean checks the affine collision identity. The estimates are written. | [Affine amplification](paley-affine-amplification.md) |
| Paley averaging and folded lists | Changing at most $p^{1/6}$ signs preserves the three pencil bounds and the surface estimate, even with adaptive scales. Some such changes give maximal scalar lists. This tests the estimates in isolation. Lean checks the line count. | [Sparse changes](paley-sparse-scales.md) |
| Signed Paley discrepancy on projective surfaces | For fixed polynomial-size sets of sizes $m,n$, at most $p^{1+\xi}/\max(m,n)$ maps on any given bounded-degree surface have large discrepancy at the stated threshold. After most common inversions all nonzero difference shifts cancel. The identity still permits the original bias. Lean checks the walk lower bound and pole recovery. The incidence argument is written. | [Projective surfaces](paley-projective-surfaces.md) |
| Paley pencils through a prescribed denominator | For a fixed source of polynomial size, almost every numerator works for all polynomial-size partners with a fixed source signing, and for all partners above $p^{1/4+\epsilon}$ with adaptive signs on both sides. Lean checks collision operator irreducibility. The geometric estimates are written. The linear map can be exceptional. | [Prescribed quadratic pencils](paley-prescribed-pencils.md) |
| Paley sums after common inversion | For fixed polynomial-size sets, most poles give cancellation for every translated sum and every nonzero shift of a product at prescribed centers, even with adaptive signs. Lean checks the two-pole bound. The incidence and covering estimates are written. | [Involutions and signed discrepancy](paley-involution-poles.md) |
| Products of Paley root labels | If every list is large, its bias must survive deleting any $n^{3/2-\gamma}$ product labels on almost all challenges. Lean checks the masked list inequality and the collision identity. The incidence estimate is external. | [Proof and open bound](paley-root-products.md) |
| Paley rows as scalar lists | A fixed folded pair gives one message per positive row entry at $k+1$ hits. Lean checks the count, row identity and absence of a joint explanation on the parametrized supports. Pairwise hit frequencies attain equality. A saving on the prescribed quadratic lists remains open. | [Reduction and verifier](paley-folded-list.md) · [Prescribed intervals](paley-transversal-lists.md) · [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyFoldedList.lean) |
| One-sided Paley row test | A single upper bound on one row of each admissible subset suffices. This permits exclusions of bounded-degree relations. The upper bound remains open. | [Signed averaging and exclusions](paley-one-sided.md) |
| Joint Paley moment tests | For each fixed degree bound, a written construction passes joint positivity tests on site and constant-column indicators for sufficiently small exponents. A finite instance passes an exact 496-dimensional matrix test and fails the next variance test. | [Construction and verifier](paley-joint-positivity.md) |
| Paley sampling obstruction | Signed weights on actual subsets pass all joint histogram tests on logarithmically many named columns and still give a large moment. One global square detects them. At $p=1019$ all 3,281 two-column histograms have positive mass but the variance is below $-1.966$. | [Proof and exact verifier](paley-signed-sampling.md) |
| Paley moments and Reed–Solomon interpolation | At $2r$ sites the degree $2r-2$ complete character moment has an exact formula. Lean checks the parity sum and the weighted fourth moment given the four-site correlations. In writing, $V_2\le(5+o(1))p^2/m^2$ for all finite domains. | [Parity check and quadratic forms](paley-parity-check.md) |
| Original Paley response moments | Lean proves $S_r^2+S_{2r}\le V_r$ for empirical columns. Reweighting the four traces gives $V_5\le13p+O(1+p^3/m^5)$ and counting repeated labels gives $V_3=O(1+p^3/m^3)$ in a written argument. Neither reaches arbitrary polynomial-size sets. | [Transfer and bounds](paley-gram-transfer.md) |
| Paley Gram moments | [Lean checks the variance and summation inequalities](../../../ArkLib/Research/ProximityGap/Frontier/PaleyFourTraces.lean). Four extension traces lower the coefficient of $p$ from $63$ to $13$ at order ten when $m^5/p^3\to\infty$. This still leaves a linear remainder. Almost every quadratic pullback preserves original responses for an input chosen after the map. | [Four traces](paley-four-traces.md) · [Pullbacks](paley-pencil-moments.md#why-neither-quantifier-can-be-strengthened-by-this-average) |
| One internal Paley row | An equivalent target needs one small row on each fixed-size subset of one prescribed domain, which may lie inside the squares. Lean checks the exchange, block removal and per-pair affine identity. The uniform small-row assertion remains open. | [Equivalence and verifier](paley-one-row.md) |
| Paley discrepancy after a rational map | For any prescribed polynomial-size first set, almost every rational map of fixed degree at least two gives cancellation against every polynomial-size partner, with arbitrary signings. The linear case remains open. | [Written moment proof and checks](paley-pencil-moments.md) |
| Paley sign products and root rows | A sharp joint inequality bounds a complete sign product and the largest signed energy on its zero rows. An integer construction still permits an all-positive rectangle under every periodic staircase test on a puncturing. | [Joint estimate](paley-branch-energy.md) · [Integer obstruction](paley-integer-model.md) |
| Signed Paley determinants | Exact orders at all field shifts and widths follow from the degrees of the Euclidean remainders of two sign locators. A fractional model with polynomial all-positive mass still passes the separate degree budgets. | [Staircase identity](paley-staircase.md) · [Limitation of the tests](paley-symmetric-multiplicity.md) |
| Paley and half-rate Reed–Solomon | Lean checks the integral basis, energy and parity of lifts on the full projective line. The written reduction leaves a uniform concentration bound on the parity coordinates open. | [Criterion and Lean theorem](paley-integral-rs.md) · [Small Lee weights](paley-lee.md) · [Rounding short lifts](paley-integral-concentration.md) |
| Truncation at every threshold | The periodic staircase bound rules out the square-root alternative for every fixed Lee budget $Kp$. The written classification reaches $35p/16-D\sqrt p$ for large primes with an absolute $D$. | [Periodic staircase](paley-periodic-staircase.md) · [Exact offsets near twice the prime](paley-lee-gaps.md) |
| Paley clique residual | For $p\equiv1\bmod4$ sufficiently large the written differential argument gives $5p\ge10n^2-4n+35$ for a clique of size $n\ge6$. This improves the additive term in the square-root bound. The general discrepancy conjecture remains open. | [Proof and arithmetic](paley-clique-riccati.md) · [Singular determinant](paley-clique-singular.md) · [Preliminary congruence in Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCliqueRemainder.lean) |
| Paley sets of bounded rational height | The written fourth-trace bound on the full height-$H$ grid is $O_\xi(p^\xi H^6)$, giving the rank law on dense subsets at every polynomial height through $\sqrt p$. The argument uses an externally verified Dirichlet zero-free theorem. Separate Farey estimates allow arbitrary rows with structured column weights. | [Twisted intervals](paley-short-twisted-intervals.md) · [Projective grids](paley-rational-height-operator.md) · [Row estimates](paley-height-arbitrary-rows.md) |
| Paley ranks on a common progression at all polynomial lengths | For fixed $\epsilon,\eta>0$, all but $O_{\epsilon,\eta}(P^{1/4+\eta})$ primes in $[P,2P]$ admit a power saving on sufficiently dense subsets of every projective image of one progression of length at least $p^\epsilon$. | [Prime average, worst-center lists and exponents](paley-typical-prime-intervals.md) |
| Paley operators on prescribed sums of sets | For polynomial-size inner sets, a power saving holds on two sums of translates if the squared total shift multiplicity divided by its squared $\ell^2$ norm exceeds $p^{1/2+\kappa}$, with the normalization in the finite bound. This includes explicit high-doubling domains with Sidon shifts above $p^{1/4+\gamma}$. | [Moment bound and prescribed constructions](paley-sums-of-translates.md) |
| Paley operators on prescribed torus orbits | At every odd prime, unions of translates under either a split or a nonsplit projective torus have a power saving for both vertex weights when the inner sets have polynomial size, the relative shifts have effective support above $p^{1/2+\kappa}$, and the two representation multiplicities are bounded on average. This gives prescribed domains of size of order $p^{1/4+\gamma+\epsilon}$ with the ternary four-site rank law. | [Finite bound, construction and rank estimate](paley-torus-translates.md) |
| Consecutive powers of a projective torus generator | At each sufficiently large prime, outside a power-saving fraction of generators of either torus, every pair of arcs of length $p^\epsilon\le H\le |T|$ has Paley operator norm $O(Hp^{-\delta})$. Both starts and dense subsets can be chosen after the generator. On a dense subset of one arc the singular ternary four-site density is $1/4$ up to a power saving. | [Two-parameter moment and proof for all lengths](paley-torus-uniform-arcs.md) · [Cost of covering arbitrary domains](paley-orbit-covering-barrier.md) |
| One arbitrary set against a torus arc | For each prescribed set of $n\ge p^\epsilon$ sites and either torus, almost every generator gives operator norm $O(\sqrt{nH}\,p^{-\delta})$ against every arc of length $H\ge p^\epsilon$. The exceptional generators may depend on the prescribed set. In the standard split chart almost every primitive root also works for all row sets chosen afterward, with any linear phase on the whole interval. | [Quantifiers, moment estimates and finite checks](paley-arbitrary-partner-arcs.md) |
| Rational projective sets averaged over primes | For two prescribed sets of rational points of polynomial height and size at least $P^\epsilon$, there is a uniform power saving on both distinct reductions outside a power-saving exceptional set of primes. Both sets of weights can depend on the prime. A split elliptic curve bounds repeated determinant squareclasses. | [Exponents, height bounds and proof](paley-rational-prime-average.md) |
| Prescribed integer sets averaged over primes | For fixed sets of size at least $P^\epsilon$ anywhere in an interval of length $P$, all but $O(P^{1-\epsilon+2\delta+o(1)})$ primes in $[P,2P]$ give relative discrepancy at most $P^{-\delta}$ for fixed weights on one side and arbitrary bounded weights on the other, $0<\delta<\epsilon/2$. On the same full interval, both sets of weights and the common projective chart may be chosen after seeing the prime for any $0<\delta<\epsilon/32$, outside $O(P^{1-\epsilon/4+8\delta+o(1)})$ primes. | [Large-sieve and integer divisor estimates](paley-prescribed-prime-average.md) |
| A rank test sufficient for the unrestricted Paley conjecture | The conjecture is equivalent to a power-saving error around density $1/4$ for the singular principal four-site minors of the Paley matrix over $\mathbb F_3$, on every polynomial-size domain. The mean and variance are explicit on a uniformly sampled projective domain. | [Equivalence and finite Lean lemmas](paley-four-site-rank.md) · [Rank counts on sampled domains](paley-rank-design.md) |
| Degree-four relaxation of the rank test | At exact size $4\le k\le c\sqrt p$ for fixed $0<c<1/\sqrt2$ and sufficiently large primes, a degree-four Boolean sum-of-squares relaxation permits **both 0% and 100%** singular four-site mass on the affine field and the projective line. All four-site assignment probabilities are nonnegative. Actual prescribed sets must still be controlled. | [Pair energy and proof](paley-pair-energy.md) · [Rank-objective witnesses at both extremes](paley-quartic-design-relaxation.md) · [Clique-constrained witness](paley-quartic-slice.md) · [Unconstrained optimization equivalent to Paley](paley-quartic-optimization.md) |
| Exact four-site rank counts at the two named primes | The singular-minor densities on the complete length-$2^{30}$ domains differ from $1/4$ by approximately $+6.986172272\cdot10^{-10}$ and $-8.184168933\cdot10^{-14}$, respectively. Two full modular transforms with different factorizations agree on both integer counts. | [Exact totals and independent checks](paley-production-rank-counts.md) · [Bounds across all puncturings of a production chart](paley-rank-design.md) |
| Classical Paley discrepancy and binary list decoding | A uniform power saving is equivalent to a worst-center list bound near half distance for every puncturing of the binary code of shifted quadratic characters. A common set of logarithmically many extra coordinates separates all shift labels. | [Written equivalence, exponents and finite checks](paley-labeled-row-decoding.md) |
| Encoding Legendre shifts into the prize codes | On any $m\le(p+1)/2$ sites, a fixed generalized RS code of rate at most $R<1$ captures at most $O(p/m)$ shift labels within any fixed error fraction below $(1-R)/2$. The Wronskian bound also covers a fixed affine offset at error fractions below $(1-R)/3$. Thus covering every shift at this accuracy requires $\Omega(m)$ codes. | [Proof, finite hypotheses and verifier](paley-translate-rs-incidence.md) |
| Uniformly sampled first sets | At $m=\lfloor p^\epsilon\rfloor+1$ for any fixed $0<\epsilon<1$, with probability tending to one the largest positive and negative discrepancies per vertex of the second set both equal $(\sqrt{2(1-\epsilon)}+o(1))\sqrt{m\log p}$. The partner can be any set of size at least $m$. | [Sharp typical constant, written proof](paley-typical-extremum.md) · [Finite tail bounds and exact row counts](paley-domain-tails.md) |
| Almost every projective placement of each prescribed first set | For every fixed $A$ of polynomial size, almost every inversion gives a power saving simultaneously for every polynomial-size partner. A sufficient condition for the original placement above $p^{1/3+\gamma}$ is cancellation in its signed average elliptic trace. The fourth-moment identity and the mean trace correction across fixed-size domains are verified in Lean. | [Uniform-in-partner inversion estimate and Lean fourth-order bound](paley-cross-ratio-moments.md) · [Quartic Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/PaleyQuarticTraceMoment.lean) · [Character averages at the original placement](paley-character-averages.md) |
| Paley graph induced on the two named production subgroups | Full length-$2^{30}$ Fourier transforms place the signed operator norms in **[197,062, 197,063]** and **[146,017, 146,018]** in field order. Each upper endpoint bounds $\lvert S(A,B)\rvert/\sqrt{ab}$ at sizes $a,b$ for all nonempty subsets in the same projective image of the corresponding domain. | [Integer certificates, smaller independent controls and reproduction](paley-production-spectrum.md) |
| Explicit production lists and cuts | At radius 515,396,075 in the length-$2^{30}$ binary code of subgroup shifts, every center has at most 22,604 and 12,410 labels at the respective primes. Explicit half-size rectangles attain over 82% of the centered spectral upper bounds. | [List decoding bounds](paley-labeled-row-decoding.md) · [Rectangles and exact verifier](paley-frequency-rectangles.md) |
| Subgroup against a prescribed first set | Write $d_D$ for the square-minus-nonsquare count of $A$ in each coset $D$. When both sizes exceed $q^{1/4+\epsilon}$ and $\sum_Dd_D^2\le K\lvert A\rvert$, the relative discrepancy is at most $q^{-\epsilon/4}$ for $q^\epsilon\ge 4C(q)K$ under the field and nonzero-site hypotheses. | [Precise hypotheses, weighted bound and Lean proofs](paley-subgroup-transversals.md) |
| MCA at the two quarter-length budgets | At $n=2^{30}$, first failure is $B$ on every injective domain at every positive width for $B=268435456$, $0\le k\le536870911$, and for $B=268435457$, $0\le k\le536870909$. | [Lean proof and endpoint conventions](cubic-spike-boundary.md) |
| Half-rate MCA at the first prime and 268,435,457 errors | Any failure forces a degree-268,435,455 rational function with three completely split fibers on the subgroup and full alternating or symmetric geometric monodromy on its sheets. Existence of the required pencils remains open. | [Single-pencil restrictions](half-successor-pencil-monodromy.md) · [Paired-pencil proof](half-successor-joint-pencil-height.md) |
| Quarter-rate MCA at the first designated prime and length $2^{30}$ | Lean bounds the first failure in **[447392428, 480946859]**. At 447392427 errors the exact worst-pair count is **894784856** bad scalars. At every smooth-domain budget $0\le B\le894784857$ and every positive width, the first bad count is $\min(B,\max(402653184,\lfloor B/2\rfloor))$. On every smooth domain with $q<2^{256}$, Lean gives the exact worst-pair numerator at all **447392428** grid counts from zero through 447392427. It is $e+1$ below 402653184 errors and $2(e+1)$ thereafter. | [Uniform predecessor proof](../../../ArkLib/Research/ProximityGap/Frontier/QuarterRateCompleteSafety.lean) · [Formal bracket](../../../ArkLib/Research/ProximityGap/Frontier/QuarterRateTwoRichFloor.lean) · [Proof](quarter-rate-two-rich-cores.md) |
| First unresolved quarter-rate count, 447392428 errors at the first prime | The written section bound reduces failure exactly to three disjoint full fibers of a degree-268435454 pencil on the named subgroup. Any such pencil has ramification excess greater than 0.4431513. Its existence is open. If it exists, the worst count is exactly **1073741826**. | [Reduction and near-coset exclusions](quarter-successor-split-pencil.md) · [Ordered-triple ramification proof](quarter-triple-sheet-ramification.md) · [Lean construction and numerical bounds](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSuccessorSplitPencil.lean) |
| First-prime quarter-rate errors 447392428 through 480946858 | On all **33554431** counts, with $j=e-447392428$, the written upper bound and checked attack give $M(e)>n+6j$ iff the same split pencil exists, and then $M(e)=n+2+6j$. Every overrun of $n$ through 469762048 requires three collinear heads covering every label. | [Interval proof and arithmetic](quarter-collinear-interval.md) |
| Exact unrestricted quarter-rate test through 469762048 | Maximize $S=2[r(P)+r(Q)+r(P-Q)]-3m$ over coprime degree-at-most-$m$ pairs on the subgroup, with $m$ their actual maximum degree. The exact three-head first failure is $E_3=1+\lfloor(3489660928-S)/6\rfloor$. The unrestricted first failure $E$ satisfies $\min(E,469762049)=\min(E_3,469762049)$. The maximum $S$ remains open. | [Proof and actual witness construction](quarter-three-head-root-score.md) |
| Rates $1/4$ and $1/8$ on arbitrary smooth finite-field cosets | For $n=16s$ or $32s$, $2\le s$, $n\le2^{62}$ and $0<B\le4n-28s+7$, an explicit four-head formula bounds the first failure at every positive width. | [Operational ceiling in Lean](../../../ArkLib/Research/ProximityGap/Frontier/SmoothCosetFourHeadMass.lean) · [Formula](smooth-four-head-attack.md) |
| Half-rate safety at the second designated prime | A written proof bounds the first failure below by **302,850,001** on every injective length-$2^{30}$ domain. At the predecessor, the all-pair numerator is at most **2,025,212,835**. | [Proof using horizontal sections](horizontal-section-deviation.md) · [Lean intersection and moment lemmas](../../../ArkLib/Research/ProximityGap/Frontier/HorizontalSectionDeviation.lean) · [Exact count](../../../scripts/probes/probe_horizontal_section_deviation.py) |
| Safety at the second prime, length $2^{30}$ | A written proof gives first-failure lower bounds of **503,316,474** at quarter rate and **662,710,816** at eighth rate on every injective domain. The maximum bad-scalar counts at the respective predecessors are 2,137,705,552 and 2,147,480,528, below the budget of 2,147,483,648. | [Geometric proof](quarter-eighth-shared-component-safety.md#reducing-the-scalar-degree-cost-of-the-jacobian-columns) · [Exact-arithmetic checker](../../../scripts/probes/probe_quarter_eighth_shared_component_safety.py) · [Column rank in Lean](../../../ArkLib/Research/ProximityGap/Frontier/PolarBasisDegreeLoss.lean) |
| Eighth-rate MCA at 671,088,640 errors on the second prime | An over-budget quartet's projective minor map has degree 1, 2, 4, or one of fourteen larger possibilities over its image. Each large case requires four to 164 fibers that collectively lack at most eighteen subgroup points. | [Cover restrictions, divisor table, and verification scope](eighth-quartet-minor-covers.md) |
| Rates $1/8$ and $1/4$ MCA at the second designated prime, length $2^{30}$ | At rate $1/8$ one pair has at least **2,148,807,811** bad labels at **679,477,248** errors. At rate $1/4$ one pair has **2,214,592,518** bad labels at **553,648,129** errors. Both exceed the budget of 2,147,483,648 at every positive width. | [Eighth-rate theorem](../../../ArkLib/Research/ProximityGap/Frontier/EighthTransverseAttack.lean) · [Noncollinear quarter-rate theorem](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimePlanarQuartet.lean) |
| Rate $1/16$ MCA at the second designated prime and length $2^{30}$ | Last safe count **715827881**, first failure **715827882**, operational supremum **715827882/1073741824**. | [Exact Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeCubicExact.lean) · [Proof of the interval extension](second-prime-exact-threshold.md) |
| Rate $1/16$ on every smooth length-$2^{30}$ domain in the three-head interval | From $B=1565873494$ through $2147483648$, the first MCA failure is $\max(671088640,\lfloor B/3\rfloor)$, for every finite field admitting the domain and every positive width. The universal rank answer equals that integer. | [Smooth-field threshold and exact error probability](../../../ArkLib/Research/ProximityGap/Frontier/SmoothCubicBudgetWindow.lean) |
| MCA on shortened domains at the second prime | At each of the **67,108,863** lengths $1006632962\le m\le1073741824$, the first failure is **715827882** at every dimension $2\le K\le m-1006632960$. The supremum is $715827882/m$ for every injective domain and positive width. | [Length and dimension theorem](../../../ArkLib/Research/ProximityGap/Frontier/ShortenedThreeHeadThreshold.lean) · [Probability comparison under shortening](../../../ArkLib/Research/ProximityGap/Frontier/LocatorShortening.lean) |
| MCA at the second designated prime across dimensions | For every $2\le K\le 2^{26}$ the first failure is **715827882**, on every injective domain of length $2^{30}$ and at every positive width. The same holds over every prime field with budget $2^{31}$. | [Named theorem and budget–dimension classification](../../../ArkLib/Research/ProximityGap/Frontier/TerminalDimensionThreshold.lean) |
| Rate $1/16$ MCA at budget $2^{31}$ on every smooth length-$2^{30}$ domain | Every positive width is safe exactly below $715827882/2^{30}$ over every eligible finite field. The universal rank formula returns 715827882 throughout this field band. On the second designated prime Lean also proves that the executable returns this value. | [All smooth fields](../../../ArkLib/Research/ProximityGap/SecondBudgetSmoothReview.lean) · [Executable equality](../../../ArkLib/Research/ProximityGap/SecondPrimeRankReview.lean) |
| Rate $1/16$ MCA on every injective length-$2^{30}$ prime-field domain | For $1565873494\le B=\lfloor p/2^{128}\rfloor\le2147483648$, the first failure is $\max(671088640,\lfloor B/3\rfloor)$ at every positive width. For $671088640\le e\le715827881$ and $p\ge2305843008139952128$, the exact worst-pair error is $3(e+1)/p$. | [Complete threshold curve](../../../ArkLib/Research/ProximityGap/Frontier/ThreeHeadThresholdCurve.lean) |
| Smaller dimensions over every injective length-$2^{30}$ domain in characteristic above 1744830589 | For $2013265923\le B=\lfloor q/2^{128}\rfloor\le2147483648$, put $j=\lfloor B/3\rfloor$. The first failure is $j$ at every positive width whenever $2\le k\le2^{26}$ and $3(2^{30}-j)\le2^{30}+2k$. This covers 4,503,599,694,479,355 integer budget–dimension pairs. On smooth domains this holds over every finite field in the budget range. Dimension one stays safe through at least 787410670 errors throughout the interval. | [Simultaneous threshold theorem](../../../ArkLib/Research/ProximityGap/Frontier/DimensionThreeHeadWindow.lean) · [Dimension calculation](uniform-three-head-threshold.md#the-dimension-range-at-the-production-length) |
| Smooth length-$2^{30}$ domain over the quartic extension of characteristic 912680550401 | The budget is 2039086914. At dimensions 54198367 through 67108864, the first failing count is **679695638** at every positive width. Dimension one remains safe through **791036486**. | [Field, subgroup and exact threshold](../../../ArkLib/Research/ProximityGap/Frontier/QuarticFieldProductionThreshold.lean) |
| Rate $1/16$ MCA below the five-eighths plateau | For all 111,848,109 budgets $1454025385\le B\le1565873493$, the first failure on every injective domain is **671088639 or 671088640**. At $B=1400000000$ it lies in **[671088637, 671088640]**. | [Lean bracket](../../../ArkLib/Research/ProximityGap/Frontier/ThreeHeadDeficitWindow.lean) |
| MCA at all four rates for a range of prime fields | At length $2^{30}$ and integer budgets $1\le B\le268435455$, the first bad error count is $B$. | [Apolar threshold theorem](../../../ArkLib/Research/ProximityGap/Frontier/ApolarSpikeBudgetRange.lean) |
| Four MCA rates on the boundary-prime smooth domain | Over $p=68719477285·2^{120}+1$ at length $n=2^{30}$, the half-rate first bad count is 268435456. At rates 1/4, 1/8 and 1/16 it is 268435458. These endpoints apply at every positive interleaving width. | [Sharp half-rate theorem](../../../ArkLib/Research/ProximityGap/Frontier/SharpApolarMCA.lean) · [Lower three rates](../../../ArkLib/Research/ProximityGap/Frontier/BoundaryLowerRates.lean) |
| Both challenges at all four rates on the 16-point subgroup of $\mathrm{GF}(17^{32})$ | At budget six the first MCA failures are **4, 6, 6, 6** and the first list failures are **6, 9, 12, 14**, in descending rate order. Every width has the same answers. At half rate the worst list at five errors is exactly six. | [Proof of all eight counts](sixteen-prime-subfield-thresholds.md) · [All-center half-rate census](../../../scripts/probes/probe_sixteen_point_list_lines.py) |
| Both challenges at length 8 and rate $1/2$ | At two errors the exact MCA bad-scalar count is 7 in characteristics 3, 17 and 31, and 6 otherwise. At three errors the worst list has size 8 in characteristic three and 7 otherwise. Both first failures are determined for every 128-bit budget on a smooth octagon. | [MCA proof and determinant certificate](octagon-mca-threshold.md) · [List proof and rank census](syndrome-flat-list-profile.md) |
| Actual bad-scalar counts in the unique-decoding range | For any injective length-$n$ domain and $k+d<n$, $e\le d$, $2e\le d+1$, the bad parameter count satisfies $M\le e+1$ or $(M-1)(d+2-2e)\le n$. At rate $1/2$ and $n/4-1$ errors this gives $M\le357913942$ for $n=2^{30}$. | [Unconditional Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/ApolarMovingCount.lean), standard axioms only. |
| Normalized chart for the sharp half-rate bound | From more than $e+1$ actual bad parameters, Lean produces a primitive locator of positive degrees $r,\ell$ with $(d+2-2r)\ell\le r$, affine full-domain weights, and sparse functional identities in both coordinate charts. Every selected parameter and site is a unit. | [Normalized MCA family](../../../ArkLib/Research/ProximityGap/Frontier/ApolarUnitChartData.lean), standard axioms only. |
| Four MCA rates at length $2^{30}$ for budgets $268435458≤B≤536870913$ | The first bad counts in rate order are $268435456$, $\min(B,402653184)$, $\min(B,469762048)$ and $\min(B,503316480)$. The sharp predecessor count covers every received pair. | [Four-rate window](../../../ArkLib/Research/ProximityGap/Frontier/SharpApolarMCA.lean) · [Polynomial proof](rate-half-apolar-polynomial-proof.md) |
| List decoding at all four rates | Length 128 over the prime field of order $65\cdot2^{239}+1$ has first bad error counts 63, 97, 113 and 121, for every positive interleaving width. | [Four-rate Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/FourRateListPrime246.lean) |
| Rate-$1/16$ MCA at length $2^{30}$ | For $1\le B=\lfloor p/2^{128}\rfloor\le1295252617$ and an order-$2^{30}$ domain, the first bad error count is $\min(B,\max(503316480,\lfloor B/2\rfloor))$. | [Lean threshold curve](../../../ArkLib/Research/ProximityGap/Frontier/_TwoLineSpikeThreshold.lean) |
| Fourth and sixth moments at the two named primes | The order-$2^{30}$ groups have $E_2=3n(n-1)$. The centered sixth-moment inequality reduces to $A_5+2A_6\le134217727$ after excluding repeated configurations. The two remaining orbit counts are unknown. | [Exact GMP checks](../../../scripts/probes/probe_sponsor_sextic.cpp), [Lean reduction](../../../ArkLib/Research/ProximityGap/Frontier/SixthMomentAntipodalShape.lean) |
| Triple sums at both named primes | The 16,384 cosets of the order-65,536 subgroup have disjoint triple-sum sets. Each set has 46,912,496,205,824 elements. | [Lean coverage](../../../ArkLib/Research/ProximityGap/Frontier/SingleCosetTripleSignatures.lean), [GMP evaluations](../../../scripts/probes/probe_sponsor_clustered_triples.cpp) |
| Unit sixth-moment inequality at order 64 | Exactly 182 split primes violate it. The largest is 926510094425921. At 173249 all three repeated-entry tests pass, and the exact integer excess is 7565522944. | [All-prime classification](../../../scripts/probes/probe_order64_sixth_moment_classification.py), [Lean counterexample](../../../ArkLib/Research/ProximityGap/Frontier/SixthMomentSparseCounterexampleWiring.lean) |
| Workbench flatness conjecture | Quadratic extensions refute the all-finite-fields formulation. The uniform prime-field cancellation bound remains open. | [Lean counterexample](../../../ArkLib/Research/ProximityGap/Frontier/ShawFlatnessSubfieldCounterexample.lean) |
| Second-prime half- and quarter-rate MCA | First failure lies in **[313,234,001, 380,283,564]** at half rate and **[534,325,001, 553,648,129]** at quarter rate. On the 32-point quotient of the designated subgroup, an exact census also excludes degree-seven maps with three six-site fibers and a nonidentity dihedral symmetry. | [Safety proof and verification scope](shared-factor-degrees.md) · [Half-rate witness](second-prime-cyclic-cubics.md) · [Septic census](septic-tetrahedron-involutions.md) |
| First-prime quarter-rate split-pencil suborbits, interval pullbacks, and $\mu_{64}$ dihedral exclusion | Large-characteristic Wronskian GCD raises subdegree floor to **44,739,240** (rank $\le 8$), eliminates inner degrees `19.17M` & `38.35M`, yields $E_R > 0.399999932$, Kummer height floors $H \ge 108/4/3$, non-dihedral degree floors `12.46M / 19.17M`, and eliminates **100% of degree-$2^{25}$ $\mu_{64}$ dihedral reflection pullbacks** on both $p_1, p_2$. | [Wronskian suborbits](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSplitWronskianSuborbits.lean) · [Interval pullbacks](../../../ArkLib/Research/ProximityGap/Frontier/QuarterIntervalWronskianPullbacks.lean) · [$\mu_{64}$ dihedral exclusion](../../../ArkLib/Research/ProximityGap/Frontier/QuarterMu64DihedralExclusion.lean) |
| Eighth-rate near-saturated power-slope exclusions (`671,088,640`) | Rules out three Möbius-of-power slopes across **all five open noncollinear four-head profiles `(1,1,1,1)`–`(1,1,1,5)`** (`0 ≤ s ≤ 4`) and unifies the one-power companion floor **$B \ge 7{,}479{,}697$** in Lean. | [Lean formalization](../../../ArkLib/Research/ProximityGap/Frontier/EighthNearSaturatedPowers.lean) · [Proof](eighth-near-saturated-powers.md) |
| Beyond-Johnson interleaved list bounds & thin-shell confinement | Cubic Hahn, simultaneous `(s, r)` inclusion–omission, higher-erasure fiber rigidity, and division-free Kopparty–Sha hint bounds in Lean: $4.00n$ at rate $1/16$ `J+1`, $5.33\times$ / $3.96\times$ cuts at $1/4$ `J+1` & $1/8$ `J+2`, sub-$2^{61}$ bounds $+4{,}799..+12{,}288$ past Johnson, and $+15{,}050..+47{,}064$ thin shells on over-budget balls. | [Cubic Hahn](../../../ArkLib/Research/ProximityGap/Frontier/CubicHahnJohnson.lean) · [Inclusion–omission](../../../ArkLib/Research/ProximityGap/Frontier/MixedInclusionOmissionJohnson.lean) · [Fiber rigidity](../../../ArkLib/Research/ProximityGap/Frontier/GeneralizedFiberRigidity.lean) · [Hint shell](../../../ArkLib/Research/ProximityGap/Frontier/HintBoundaryShell.lean) |
| Three-rate two-head MCA window (formalized) | `three-rates-two-head-window.md` fully kernel-verified in Lean via `DoubleQuadraticThreshold`, `SmoothTwoHeadProduction`, and `ThreeRatesTwoHeadCorollary`, alongside general linear-factor extraction and two-surface factor accounting. | [Two-head corollary](../../../ArkLib/Research/ProximityGap/Frontier/ThreeRatesTwoHeadCorollary.lean) · [Linear extraction](../../../ArkLib/Research/ProximityGap/Frontier/GeneralLinearFactorExtraction.lean) · [Two-surface accounting](../../../ArkLib/Research/ProximityGap/Frontier/TwoSurfaceFactorAccounting.lean) |
| Unconditional Frank orientation theorem (`AGL24` Thm A.3) & CodingTheory extensions | Discharges production residuals `AGL24.FrankUncrossingResidual` & `AGL24.FrankOrientationResidual` unconditionally; adds `RootsOfUnitySum`, `SubspaceDesignMcaFour`, `T3CeilingColumnCount`, `LossyMca`, `ScalarDescent`, and exact `ℓ·E₀` Johnson power-curve MCA (halving `2ℓ·E₀`). | [AGL24 Frank](../../../ArkLib/Data/CodingTheory/AGL24FrankOrientationTheorem.lean) · [Johnson Curve](../../../ArkLib/Extensions/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/Johnson/CurveProbability.lean) · [T3 Column Count](../../../ArkLib/Research/ProximityGap/T3CeilingColumnCount.lean) |
| General Stepanov–Weil, higher Paley moments, dyadic tower & Mellin–Jacobi | All-order $2r$-th Paley moments, `|A| ≥ 2^59` production transversal record on $p_1, p_2$ (18-bit gain), exact dyadic antipodal descent, and unconditional coset elliptic trace bound $|\sum_{\lambda \in aH} L(\lambda)| \le q$. | [Stepanov](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean) · [Higher moments](../../../ArkLib/Research/ProximityGap/Frontier/PaleyHigherMoments.lean) · [Subgroup moments](../../../ArkLib/Research/ProximityGap/Frontier/PaleySubgroupHigherMoment.lean) · [Dyadic tower](../../../ArkLib/Research/ProximityGap/Frontier/PaleyDyadicTower.lean) · [Mellin–Jacobi](../../../ArkLib/Research/ProximityGap/Frontier/PaleyMellinJacobi.lean) |

## Common-locator incidence bounds at every production rate

At $n=2^{30}$ put $s=k-2$, $t=k+3071$ and $B=\lfloor p/2^{128}\rfloor$. On every injective domain over the prime field and at every positive width, **$B\binom ts\ge n\binom ns$ guarantees list security at $t$ agreements**. The safe error counts at the four rates, in decreasing rate order, are **536,867,841**, **805,303,297**, **939,521,025** and **1,006,629,889**. An over-budget list would contain $n+1$ words sharing an $s$-subset of agreements. Subtracting one baseline and dividing by that subset's locator gives $n+1$ affine lines with at least 3073 agreements each, which Lewko's discrete incidence theorem excludes. The sufficient budgets improve the elementary $k$-subset estimate by factors of 28.44, 63.98, 87.08 and 99.97 before rounding. Both named fields lie below these large-budget thresholds. [Proof and four-rate arithmetic](affine-list-incidences.md#a-near-capacity-bound-at-every-production-rate) · [Lean locator transfer](../../../ArkLib/Research/ProximityGap/Frontier/SharedLocatorListIncidences.lean)

## Quadratic lists beyond Johnson at larger prime-field budgets

At length $n=2^{30}$ and dimension three, every prime field with $\lfloor p/2^{128}\rfloor\ge8n$ meets its closed-list budget at **44,429 agreements**. A budget of at least $64n$ needs only **26,412 agreements**. The bounds hold on every injective domain at every positive width. Selecting one common agreement site transforms a large sublist into distinct affine lines; the transformed center retains all the remaining agreements. Lewko's incidence bound excludes those lines. The corresponding finite Johnson cutoffs are 46,342 and 46,341. [Argument and exact constants](affine-list-incidences.md#dimension-three-by-one-agreement-anchor) · [Lean shortening theorem](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticListIncidences.lean)

## Affine lists at 3073 and 2439 agreements

At dimension two on any injective length-$2^{30}$ domain, the first designated prime meets its 128-bit closed-list budget at **3073 agreements**, and the second at **2439 agreements**, at every finite interleaving width. The corresponding safe error counts are **1,073,738,751** and **1,073,739,385**. A hypothetical over-budget list gives too many incidences between the graph of its center and its affine codewords. Applying Lewko’s discrete integer bound to the dual configuration improves the second cutoff. The separate integration target links the author’s 20 unmodified source modules and the repository’s finite-list consumer on the project toolchain. Both unconditional endpoints have only the three standard axioms; independent replay accepted 25,615 declarations. One-anchor shortening gives 75,675 and 62,830 agreements in dimension three, compared with 46,342 from Johnson. [Proof, cutoffs and external verification](affine-list-incidences.md)

## Two extra directions and the odd sixteenth-rate budgets

At length $2^{30}$ and rate $1/16$, a single received pair on every smooth domain has at least $2(e+1)+2$ distinct finite bad scalar labels for all **659,903,830 through 671,088,639 errors** when the field exceeds $\binom{2(e+1)+1}{2}$. Thus all **11,184,810 odd budgets from 1,319,807,663 through 1,342,177,281** fail by $\lfloor B/2\rfloor-1$ at every positive width. Four fibers of $X^{k/2}$ supply two projected witnesses, one on each row, with a shared complement forcing their joint explanation. A single parameter separates the two full heads’ fresh labels. An invertible row change retains both extra directions as finite scalar labels. Lean verifies the construction, its transfer to every smooth domain and the odd-budget ceiling. Finite reconstructions give 320 and 322 simultaneous labels over $\mathbb F_{65537}$. [Construction and proof](two-head-extra-scalar.md#two-extra-directions-from-four-power-fibers) · [Lean field and threshold bounds](../../../ArkLib/Research/ProximityGap/Frontier/TwoProjectiveExtraCoset.lean) · [Reproduction](../../../scripts/probes/probe_two_projective_extra_labels.py)

Two cubic pencils sharing one polynomial extend this same mass to **654,311,425 errors**, hence to **16,777,215 odd budgets from 1,308,622,853 through 1,342,177,281**. The new portion covers 5,592,405 odd budgets. Five completely split cubics on sixteenth roots realize the two projected witnesses on distinct supports. Coefficientwise integer identities and norms certify the configuration in every admissible characteristic. Lean verifies the cubic identities, the simultaneous mass on every smooth domain and the odd-budget ceiling at every positive width. An exact reconstruction over $\mathbb F_{65537}$ finds 318 distinct bad labels at the newly reached toy error count. A separate census and norm argument exclude four disjoint completely split fibers in a single cubic pencil on the order-64 quotient at both named primes and over the complex numbers. The order-64 census examines 341 root-triple orbits and 12,272,590 directions. [Lean probability and threshold bounds](../../../ArkLib/Research/ProximityGap/Frontier/TwoCubicExtraCoset.lean) · [Construction, transfer and finite verifiers](two-head-extra-scalar.md#two-cubic-pencils-through-a-common-polynomial)

## Two full heads and an extra scalar at rate one sixteenth

On every smooth length-$2^{30}$ domain over a field larger than $\binom{2(e+1)+1}{2}$, a single received pair has at least $2(e+1)+1$ bad labels for all **654,311,425 through 671,088,639** errors. On the complement of two chosen $(t-1)$-site cores, prescribe the first row to equal a third polynomial $Q$ and put the second row equal to $XQ+\theta$. The existing split cubic pencil on the order-64 quotient fixes enough extra agreements of $Q$ inside the two cores. A single parameter separates every fresh label from the two heads and from zero. The projected witness at zero gives the extra bad label. For every even budget from **1,308,622,852 through 1,342,177,280**, the first failure occurs by $B/2-1$ at every positive width. The witness, smooth-domain specialization and even-budget threshold inequality are kernel-checked. [Proof and arithmetic](two-head-extra-scalar.md) · [Lean probability and threshold bounds](../../../ArkLib/Research/ProximityGap/Frontier/TwoHeadExtraCoset.lean)

## A third secant on the complement of two nearly full cores

Put $x=671088640-e>0$. At length $2^{30}$ and rate $1/16$, each received pair has at most $2(e+1)+1+\lfloor e/(3x)\rfloor$ bad scalars when $e\ge610000000$ and the characteristic exceeds 1,744,830,589. This removes the fixed 48-label allowance. Two large secants have cores of sizes at least $t-1,t-2$ for $t=n-e$. Every outside label has at least $t-2d$ agreements on the complement $O$ of both cores. The first two such labels determine a third secant whose core misses at most $2(|O|-t+2d)$ locations of $O$. Every other outside label agrees on more than $d$ locations of that third core and consequently belongs to the third secant. The collinear triple has at most $2(e+1)$ labels. The noncollinear triple obeys the determinant deficit bound. At every positive width on every smooth domain and all **8,464,192** budgets from 1,297,438,042 through 1,305,902,233, the first failure is within **six Hamming steps** of $\lfloor B/2\rfloor$. [Lean count and threshold bounds](../../../ArkLib/Research/ProximityGap/Frontier/ThirdHeadComplement.lean)

## Exact two-head window through the saturated sixteenth-rate step

At length $2^{30}$ and rate $1/16$, the first MCA failure is $\lfloor B/2\rfloor$ for each budget **1,220,000,002 through 1,297,438,041**, where $B=\lfloor |F|/2^{128}\rfloor$. This holds at every positive width on every smooth domain. For prime fields it holds on every injective domain. When the characteristic exceeds 1,744,830,589 and $|F|\ge\binom{2(e+1)}2$, the exact worst-case probability is $2(e+1)/|F|$ at all **38,719,020** counts from 610,000,000 through 648,719,019. An alleged violation forces two distinct secants with more than 400 million and 300 million labels. Their joint cores have at least $t-1$ and $t-2$ sites. An outsider forces an intersection of at least $d-1$ sites. With one more shared site, the two polynomial differences have a constant ratio. With exactly $d-1$ shared sites, a head needing two fresh agreements must use the complement of both cores for all but one label. Both alternatives contradict the large populations. The last error count extends the previous written two-head interval by one. [Lean classification and sharp probability](../../../ArkLib/Research/ProximityGap/Frontier/SixteenthSaturatedHeads.lean) · [Earlier two-head window](three-rates-two-head-window.md)

## Value-primitive interpolation at arbitrary multiplicity

Let a nonzero interpolant of coordinate/value weight below $rt$ satisfy the coefficient identities for multiplicity $r$ along every received line. Every candidate with at least $t$ agreements lies on the value-primitive part of this **original interpolant**, at every scalar, over every field. To see this, divide out identically zero scalar fibers in the polynomial jet identities. The resulting divisor retains all jets and has a nonzero fiber at every scalar. Its value content specializes to a nonzero coordinate polynomial, so its primitive part contains every rich section. That primitive part divides the original primitive part. This removes the additive scalar-degree allowance from the general bad-scalar count, giving $vC_0$ whenever the interpolation and component bounds of the count apply. At quarter rate with $n=128a$, characteristic $p\ge148a$ and agreement at least $74a$, the worst-case bad-scalar probability is at most $(6656a-64)/|F|$. [Primitive jet theorem](../../../ArkLib/Research/ProximityGap/Frontier/ScalarRegularJetSurface.lean) · [Bad-scalar counts](../../../ArkLib/Research/ProximityGap/Frontier/JetSurfaceSafety.lean)

## First-order interpolation at multiples of 4096

For any injective prime-field domain of length $n=4096b$, $b>0$, the line-MCA test at 128-bit security passes at radii **1269/4096, 2174/4096, 2788/4096 and 3201/4096** in decreasing prize-rate order whenever $p\ge2^{180}n^2$, and at **1262/4096, 2166/4096, 2780/4096 and 3195/4096** whenever $p\ge2^{165}n^2$. The first hypothesis holds for every prime in the length-$2^{30}$ field-budget interval, including $65\cdot2^{239}+1$, so those four radii are the certified lower endpoints of the length-$2^{30}$ line-MCA intervals. At the wider radii every center and finite interleaving width have list size at most **1369562863n, 649560740n, 2486297660n and 615760719n**, respectively, for every prime field admitting the domain. The rank profile of the first-order interpolation system is summed in closed form: at total jet degree $t$ it equals a tent of base $m-\max(t-M,0)$ capped at height $\min(t,M)+1$. Each slot inequality is then a single kernel evaluation of $\mu+1$ terms, which admits multiplicities up to 876. The earlier term-by-term certificates stopped at multiplicity 170 and radii 1265/4096, 2170/4096, 2783/4096 and 3197/4096. The four wider radii are within 0.0005 of the numerically computed limits 0.3101, 0.5312, 0.6809 and 0.7819 of first-order interpolation, so further gains at these rates need a different interpolation system. [Line-MCA bounds](../../../ArkLib/Research/ProximityGap/Frontier/FineGridProductionMcaIntervals.lean) · [Closed rank profile and certificates](../../../ArkLib/Research/ProximityGap/Frontier/FineGridFirstOrderSecurity.lean) · [Interleaved list bounds](../../../ArkLib/Research/ProximityGap/Frontier/FineGridWideLists.lean) · [Exact arithmetic and parameter search](../../../scripts/probes/probe_first_order_fine_grid.py) · [Numerical limits](../../kb/deltastar-hd1-hidden-derivative-interpolation-2026-09-05.md)

## Line-MCA intervals at length $2^{30}$ for field sizes up to $2^{256}$

The earlier length-$2^{30}$ intervals hold for primes in one field-budget interval. Three further modules give a safe radius and a failing radius for every field size from $2^{164}$ to $2^{256}$.

**Safe side.** The weighted Johnson theorem has no condition on the characteristic or on the evaluation points. Its certificate moments are sums over the jet cutoff. They now have closed forms, so the kernel checks a certificate with a cutoff in the millions in constant time. Over every finite field with at least $2^{128+\beta}$ elements and on every injective domain of length $2^{30}$, the closed ball through the listed number of errors passes the 128-bit line-MCA test at every positive interleaving width.

| $\beta$ | Rate 1/2 | Rate 1/4 | Rate 1/8 | Rate 1/16 |
|---:|---:|---:|---:|---:|
| 36 | 264305680 | 441001106 | 590558004 | 709234733 |
| 40 | 286064053 | 497724075 | 654203879 | 768608494 |
| 44 | 302702397 | 521162467 | 678319226 | 791028984 |
| 48 | 309697726 | 530597867 | 687862086 | 799681249 |
| 56 | 313729682 | 535880485 | 693133819 | 804424509 |
| 64 | 314371491 | 536714875 | 693962012 | 805167589 |
| 80 | 314488717 | 536867042 | 694112924 | 805302928 |
| 96 | 314491625 | 536870816 | 694116667 | 805306284 |
| Johnson count | 314491699 | 536870913 | 694116762 | 805306370 |

Lean has thirteen exponents, also 38, 52, 60, 72 and 88. From $p\ge2^{225}$ and $p\ge2^{240}$ on, first-order interpolation over prime fields gives the radii of the preceding section, beyond Johnson. Near budget $2^{31}$ the dedicated counts for the designated primes are stronger than this ladder: at half rate it passes the written bound 299100001 of the next section only from exponent 44.

**Failing side.** The power-map failures no longer need a lower bound on the field. Over a field with more than 2048 elements, every smooth domain of length divisible by 512 fails at radii $31/64$, $95/128$, $111/128$ and $239/256$ whenever $\lfloor q/2^{128}\rfloor\le175865058349821587478617952204192862$, and at $63/128$, $95/128$, $111/128$ and $239/256$ whenever $q<2^{256}$. The second statement uses DEEP lists of size $2B+1$ on power images of lengths 256, 256, 256 and 512.

**Combined.** On every smooth domain of length $2^{30}$ the operational supremum lies between the ladder count over $2^{30}$ and the failing radius, for every finite field with at least $2^{128+\beta}$ and fewer than $2^{256}$ elements. Over prime fields with $2^{240}\le p<2^{256}$ the half-rate interval is $[1269/4096,\,63/128]$, and it is $[1262/4096,\,63/128]$ from $p\ge2^{225}$. The suprema inside all of these intervals remain open. [Johnson ladder](../../../ArkLib/Research/ProximityGap/Frontier/JohnsonBudgetLadder.lean) · [Failures without a window](../../../ArkLib/Research/ProximityGap/Frontier/FieldUniformMcaCeilings.lean) · [Intervals](../../../ArkLib/Research/ProximityGap/Frontier/FieldUniformMcaIntervals.lean) · [Exact arithmetic and search](../../../scripts/probes/probe_johnson_budget_ladder.py)

## Tangent-head bounds on the second named prime

At length $2^{30}$ the written lower bounds on the first MCA failure are **306,780,001**, **524,700,001** and **671,088,386** at rates $1/2$, $1/4$ and $1/8$, on every injective domain and at every positive width. They replace the weighted and complementary bounds of the next section. The cap for a nonlinear factor comes from rational tangent heads of the sections. Lean constructs both interpolants in each window, checks every degree allocation, and proves the counting half of the cap from the tangent-head data. The geometric half uses the normalization and ramification estimates and is written. [Windows](tangent-head-windows.md) · [Lean window certificate](../../../ArkLib/Research/ProximityGap/Frontier/TangentHeadWindows.lean) · [Counting half](../../../ArkLib/Research/ProximityGap/Frontier/TangentHeadCount.lean) · [Exact certificate](../../../scripts/probes/probe_tangent_head_windows.py)

## Tangent-head ladder for field sizes from $2^{160}$ to $2^{184}$

At length $2^{30}$, over every finite field with at least $2^{128+\beta}$ elements and characteristic at least $2^{47}$, and on every injective domain, the closed ball through the listed number of errors passes the 128-bit line-MCA test at every positive width. Every prime field of that size qualifies.

| $\beta$ | Rate 1/2 | Rate 1/4 | Rate 1/8 | Rate 1/16 |
|---:|---:|---:|---:|---:|
| 32 | 307,759,023 | 527,124,673 | 671,088,385 | 738,197,249 |
| 34 | 309,134,539 | 529,408,947 | 680,837,212 | 786,379,766 |
| 36 | 310,191,320 | 530,904,312 | 687,671,509 | 798,744,899 |
| 38 | 311,064,833 | 532,151,237 | 688,993,288 | 800,141,773 |
| 40 | 311,753,565 | 533,136,284 | 690,063,301 | 801,231,080 |
| 44 | 312,769,668 | 534,507,592 | 691,551,680 | 802,743,393 |
| 48 | 313,401,975 | 535,375,373 | 692,503,565 | 803,694,497 |
| 52 | 313,793,593 | 535,924,515 | 693,095,909 | 804,286,356 |
| 56 | 314,048,997 | 536,193,245 | 693,247,147 | 804,286,356 |

These are written lower bounds. They use the allocation argument of the tangent-head windows with budget $2^\beta$, the tangent-head cap for nonlinear factors, and a packing bound of $n(C-d)/(C^2-nd)$ on the number of rich affine heads. At exponent 36 they exceed the kernel-checked weighted Johnson ladder of the section above by 45,885,640, 89,903,206, 97,113,505 and 89,510,166 errors, and at exponent 48 by 3.7 to 4.8 million. From exponent 64 on that ladder is stronger, and it needs no condition on the characteristic. The exact certificate checks both interpolants, the head tests and the proportional price of every value degree in all 35 entries; it passes 59,141,434 explicit checks with the two largest exponents included. For the twelve entries at exponents 32, 34 and 36, Lean checks both interpolant counts, the Johnson-type conditions, the head tests and every degree allocation, with the cap as a price and the packing bound on rich heads as a hypothesis. Lean does not check the larger exponents.

The same certificate at integer budgets $9n/8,\dots,15n/8$, between those of the two named primes, gives safe counts 293,018,651 through 306,465,090 at rate $1/2$ and 469,749,153 through 524,083,702 at rate $1/4$. The earlier bounds for those budgets were the first-prime floors 268,435,456 and 447,392,427. At rate $1/4$ and budgets up to about $11n/8$ the binding allocation is three collinear rich heads, which gives $e\le B/6+n/4-254$.

At length $2^{40}$ the same certificate with budget $2n$ is safe through 319,230,068,958, 545,382,552,916 and 687,188,686,354 errors at rates $1/2$, $1/4$ and $1/8$, that is $0.29034n$, $0.49602n$ and $0.62499n$, against $0.28571n$, $0.48866n$ and $0.62500n$ at length $2^{30}$. The caps for nonlinear factors do not grow with the length while the head counts do. With budget $64n$ the four rates reach $0.29162n$, $0.49824n$, $0.64321n$ and $0.74560n$. [Lean certificate for twelve entries](../../../ArkLib/Research/ProximityGap/Frontier/TangentHeadLadder.lean) · [Table, argument and limits](tangent-head-ladder.md) · [Exact certificate](../../../scripts/probes/probe_tangent_head_ladder.py)

## Weighted Hodge bounds on the second named prime

At length $2^{30}$, the weighted section-variance argument gives written lower bounds of **299,100,001**, **514,400,001** and **665,600,001** for the first MCA failure at rates $1/2$, $1/4$ and $1/8$. Lean checks the two interpolants on the received rows in each window, the weighted inequalities and all finite degree allocations. The argument uses surface normalization and ramification estimates in the mathematical proof. [Weighted bounds](weighted-hodge-windows.md) · [Lean certificates](../../../ArkLib/Research/ProximityGap/Frontier/WeightedHodgeWindows.lean) · [Lattice inequalities](../../../ArkLib/Research/ProximityGap/Frontier/HodgeSectionLattice.lean)

### Quadratic interpolation gives exact two-head thresholds at variable lengths

Let $Q\ge2$, $j=\lfloor\lfloor p/Q\rfloor/2\rfloor$ and $T=1+\lfloor(35n+100(k-1))/102\rfloor$. For a prime field and any supplied embedding of $n$ sites, if $2\le k$, $8k\le n$, $j>2081$, $n\le k+2j$, $k+j+1\le n$ and $T\le n-j+1$, the first MCA failure is $j$. For every positive width the safe real radii are precisely $0\le\delta<j/n$. The proof bounds each received pair by two secants at the predecessor. The overlapping two-head construction attains the required excess at $j$. [Finite upper bound](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticTwoHeadCount.lean) · [Threshold classification](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticTwoHeadThreshold.lean)

At $Q=2^{128}$, $n=2^{30}$ and $k=2^{27}$ this covers every budget $939524096\le B=\lfloor p/Q\rfloor\le1147429993$, including budgets above the length. The same Lean theorem gives a length-varying rate-one-eighth family for every prime with $B\ge65536$, by taking $n=16\lfloor B/17\rfloor$. Its exact threshold is $\lfloor B/2\rfloor/n$. This last family allows arbitrary embeddings and does not claim a smooth domain for every prime. The [written two-interpolant estimate](three-rates-two-head-window.md) covers a wider finite budget interval at $n=2^{30}$ under its stated characteristic hypothesis.

On the certified prime $p=139619\cdot2^{141}+1$, the integer budget is $1143758848$. The first failure on the explicit order-$2^{30}$ subgroup, every multiplicative coset and every other embedding of that length is **571879424** errors, at rate $1/8$ and tolerance $2^{-128}$. The supremum is $571879424/1073741824$. Lean verifies the prime, subgroup and full real-radius classification. More generally, for any sequence of prime-field embeddings with $n\to\infty$, $k/n\to1/8$ and $p/n\to\lambda$, the supremum at fixed $Q\ge2$ tends to $\beta/2$ throughout the closed interval $7/8\le\beta=\lambda/Q\le109/102$. This includes both boundary slopes without an assumption about how fast the ratios converge. [Smooth field example](../../../ArkLib/Research/ProximityGap/Frontier/EighthRatePrime159.lean) · [Limiting theorem](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticPrimePhase.lean)

### A certified 255-bit smooth field and effective three-head cutoffs

The prime $P=2^{126}(2^{129}-7)+1$ carries an explicit unit of order $2^{126}$. At length $n=2^{126}$, dimension $16$ and tolerance $2^{-128}$, every evaluation embedding over this field first fails at **56713727820156410577229101238628035242** errors. Its good real radii are exactly those strictly below this integer divided by $n$. The Lucas primality certificates, exact generator order, smooth coset instance and threshold all passed the pinned Lean kernel with only the standard three axioms. This example has rate $16/2^{126}$. [Prime, smooth domain and threshold](../../../ArkLib/Research/ProximityGap/Frontier/PrimeThreeLine255.lean)

For every prime $p\ge2^{253}$ the same first-failure formula $j=\lfloor\lfloor p/2^{128}\rfloor/3\rfloor$ holds at length $n=\lfloor p/2^{129}\rfloor+1$ and dimension $\lfloor n/2^{122}\rfloor$, again on arbitrary domains. At dimension $\lfloor n/2^{125}\rfloor$ the effective field cutoff is $p\ge2^{258}$. The common finite theorem covers all $n\ge65536$, $3\le k\le n/28$, $2n-4\le3j\le2n$ and $13n(n-1)\le(p-1)(k-2)$. The good interval and both effective bounds are Lean-verified. [Finite band and explicit prime cutoffs](../../../ArkLib/Research/ProximityGap/Frontier/PrimeThreeLineCutoff.lean)

### Complementary fibre divisors narrow three named 128-bit thresholds

For the second named prime the written all-pair lower bounds on the first MCA failure are now **299,700,001**, **516,200,001**, and **665,900,001** errors at half, quarter, and eighth rate. These improve the previous floors by 600,000, 1,800,000, and 300,000 steps. For a received divisor of degree `f` in a fibre of degree `b`, the reciprocal of the received function, multiplied by `X−x`, gives the complementary divisor. The component's leading coefficient bounds its horizontal zeros. This bounds the negative self-intersection by both `m*f` and `(m−b+1)*(b−f)`. The new weighted cubic inequality and exact allocation checks pass Lean. The geometric normalization, ramification and divisor-intersection implications are written. The integer counts include scalar-only factors. [Proof and bounds](complement-hodge-windows.md) · [Lean certificates](../../../ArkLib/Research/ProximityGap/Frontier/ComplementHodgeWindows.lean) · [Exact checker](../../../scripts/probes/probe_complement_hodge_windows.py)

### Tame smooth-branch contacts and general nonlinear section counts

The sum of the horizontal ramification costs is bounded in the written argument by `2 B_X B_Z`. At a smooth contact of multiplicity `a`, the tame chart `u^e=t` and the degree-one section give local cost at most `a−1`. At singular branch points one extra unit per base point absorbs the former bound `a`. The normalization genus correction pays these units because `branches−1+1 ≤ 2δ` at every singular point. The complementary fibre variance also gives an unconditional numerical conversion with denominator `t−d` for every `t>d` whenever the documented geometric component inputs hold. At the second named prime the resulting written lower bounds on the first MCA failure are **301,600,001**, **517,600,001**, and **667,400,001** at half, quarter, and eighth rate. Lean checked the conversion, the finite smooth/singular inequalities, all degree allocations and interpolation dimension surpluses. Arbitrary-domain surface production beyond Johnson and formalization of the surface geometry remain open. [Proof and parameter tables](complement-hodge-windows.md#sharper-ramification-at-smooth-branch-points) · [Lean certificates](../../../ArkLib/Research/ProximityGap/Frontier/ComplementHodgeWindows.lean) · [Exact enumeration](../../../scripts/probes/probe_complement_hodge_windows.py)

### Tangent-head caps raise the same three bounds

For the second named prime the written lower bounds on the first MCA failure are now **306,780,001**, **524,700,001** and **671,088,386** errors at half, quarter and eighth rate, on every injective length-$2^{30}$ domain and at every positive width. They improve the bounds of the preceding entry by 5,180,000, 7,100,000 and 3,688,385 steps. The allocation argument is unchanged. The population of a nonlinear factor of value degree $b$, total scalar/value degree $m$ and weight $W$ is bounded by
$$B_X+\left\lfloor\frac{mn(2t+n)+2C'(t+n)}{t^2-nd}\right\rfloor,\qquad C'=2B_XB_Z+b\bigl(W(m-b)+m(W-bd)\bigr),$$
whenever $t^2>nd$. Each section has a rational tangent head $(q_z-zV_z,V_z)$ with $V_z=-F_Z/F_Y$ on the section. It takes the received values at every agreement that is an étale point of the normalization, at simple, multiple and totally ramified sites alike. The denominators have total degree at most $C'$ over all sections with distinct labels. Two sections with different tangent heads share at most $d+c_z+c_{z'}$ such agreements, and a second-moment count over the sites gives the bound. At the committed weighted windows and top value degrees 9, 11 and 12 this cap is 26,072,926, 21,407,538 and 8,552,097, against 2,128,363,411, 1,692,000,259 and 494,981,025.

At half and quarter rate the binding allocations are four rich heads with a factor of value degree 15, and three rich heads with a factor of value degree 19. The totals are 2,140,552,088 and 2,145,778,288 against the budget 2,147,483,648. At eighth rate the total is 2,047,343,878. That window ends at 671,088,385 errors because the four-head determinant test $4C>n+4d$ fails one step later. A label count for four rich heads without that test would extend it toward the known failure at 679,477,249.

The bounds are written. They use the normalization and the ramification budget of the section-incidence note, not the Hodge index theorem. The exact certificate checks both interpolants, the head tests and every allocation by a dynamic programme, verifies that programme against direct enumeration on the three committed windows, and reproduces their weighted totals; it passes 14,496 explicit checks. Lean constructs both interpolants on the received rows in each window and checks the Johnson-type conditions, the rich-head determinant tests and every degree allocation by a proportional price for each value degree. The counting half of the cap is kernel-checked from the tangent-head data: rigidity of two rational heads on more than $d+c+c'$ common sites, the common affine head of a class, and the second-moment count give $M(t^2-nd)\le2t(mn+C')+n(mn+2C')$. All declarations use only the standard axioms. The geometric half, which produces the tangent heads and bounds their heights, is not formalized. [Counting half in Lean](../../../ArkLib/Research/ProximityGap/Frontier/TangentHeadCount.lean) [Lean window certificate](../../../ArkLib/Research/ProximityGap/Frontier/TangentHeadWindows.lean) [Windows and limits](tangent-head-windows.md) · [Theorem D′](section-incidence-hodge-index.md#a-second-route-below-the-johnson-radius-tangent-heads) · [Exact certificate](../../../scripts/probes/probe_tangent_head_windows.py) · [Counting step in Lean](../../../ArkLib/Research/ProximityGap/Frontier/HodgeSectionLattice.lean)

### Tangent heads checked on explicit surfaces, and a discriminant identity

The geometric half of the tangent-head cap is not formalized, so its concrete consequences were tested on explicit surfaces. Over $\mathbb F_{10007}$, linear algebra produces polynomials of value degree two and three that contain four to six planted sections, contain several received lines simply and are singular along two to four others. On all five surfaces the reduced tangent slope $V=-F_Z/F_Y$ equals the second received row, and $q-zV$ the first, at every core-line agreement where its denominator is nonzero. This includes **74 agreements on double lines**, where $F_Y$ vanishes on the section and the value is obtained only after cancellation. The heights sum to at most 110 against budgets $C'$ between 690 and 2028. The probe passes 489 explicit checks. It tests the claims on generic instances and does not test the sharpness of the budget. [Exact probe](../../../scripts/probes/probe_tangent_head_surface.py)

For a simple section $(z,q)$ with $F(X,z,Y)=(Y-q)H$, the product formula gives $\operatorname{Disc}_YF(X,z)=\operatorname{Disc}_Y(H)\cdot F_Y(X,z,q)^2$. Hence every zero of $F_Y$ on a section is a multiple root of the specialized discriminant. If the discriminant is squarefree in the coordinate, the degrees of $F_Y(X,z,q)$ over sections with distinct labels sum to at most the scalar degree of its coordinate discriminant, with no hypothesis on agreements. In general the zeros of $F_Y$ on a section that are not absorbed by the square part of the discriminant are the poles counted by the height. A populous factor must therefore be singular along almost all received lines met by its sections. This is elementary and written; it does not bound the degree of the square part, so it gives no cap for an arbitrary factor. [Identity and consequences](section-incidence-hodge-index.md#an-elementary-identity-for-the-value-derivative)

### Scalar list and MCA obstructions on the 237-bit spectral witness

On the same order-1024 subgroup where a period exceeds $2.05\sqrt{1024\log_2(p/1024)}$, Lean verifies that both the 128-bit scalar-list budget and the canonical MCA tolerance fail at 511, 767, 895, and 959 errors for the four sponsor rates. The exact generator relation $g+g^{17}=1$ supplies a zero-sum triple. Completing it with arbitrary antipodal pairs gives $\binom{509}{(k-2)/2}$ distinct messages about the monomial center $X^{k+1}$. At each preceding step the individual center has no close messages by the polynomial root bound. A complementary written argument bounds every polynomial center of degree at most 533, 275, 145, or 79 at the matching agreement count, respectively. It combines dyadic determinant divisibility, Euclidean Plotkin counting, and recursive antipodal splitting. The arithmetic also covers shifted centers and was checked against exhaustive controls. Independent `con-leche --verified` accepted the six exported endpoints and all 28,134 transitive declarations. These center-specific statements leave the worst-center operational thresholds open. [Proof and finite bounds](dyadic-locator-sum-barrier.md) · [Lean endpoints](../../../ArkLib/Research/ProximityGap/Frontier/DyadicLocatorSumBarrier.lean) · [Exact checker](../../../scripts/probes/probe_dyadic_locator_sum_barrier.py)

For the separate simultaneous-order test, Varjú’s Corollary 3 gives $|\langle2,3\rangle|/(\log p)^2\to\infty$ over all growing prime moduli. Thus common primes of $2^N-1$ and $3^N-1$ obey $\log p=o(\sqrt N)$. This leaves room for an unbounded ratio $\log p/N^{1/3}$, which is the growth needed by the Fejér criterion. Pappalardi’s stronger almost-all-primes bound also leaves these possible exceptional primes unresolved. [Quantifiers and references](dyadic-prime-norm-periods.md#a-necessary-common-prime-divisor-bound)

## Two interpolants give an all-rate prime-field cutoff through rate one third

For any injective prime-field domain of length $n\ge65536$ and dimension $2\le k\le n/3$, put $d=k-1$, $t=n-e$ and $\Delta=3t-3d-n$. Provided $n\le k+2e$ and $k+e+1\le n$, the exact worst-pair probability at $e$ errors is $\min(p,2(e+1))/p$ at every positive interleaving width whenever $\Delta\ge5$. A margin of four suffices if $6k\ge n+512$ or $186k\le29n$. A margin of three suffices if $54k\ge11n$, or if $k\ge128$ and $186k\le29n$. For an integer $Q\ge2$, set $j=\lfloor p/(2Q)\rfloor$. If $n\le k+2j$, $k+j+1\le n$ and the agreement margin holds at $j-1$ errors, the safe radii at tolerance $1/Q$ are exactly $\delta<j/n$. [Exact mass and budget classification](../../../ArkLib/Research/ProximityGap/Frontier/DoubleQuadraticThreshold.lean)

The primitive value-quadratic primary interpolant retains every selected scalar. If more than $2(e+1)$ witnesses remained, the resultant of this surface and an auxiliary of value degree three or four would force a common irreducible factor. That component carries at most $e+1$ witnesses, by weighted discriminant or linear extraction. Removing it from both surfaces forces a second common component on the remaining witnesses. The two components exhaust the primary value degree. At length $2^{30}$ this certifies exact masses through 581,610,154 errors at rate $1/8$ and 648,719,018 errors at rate $1/16$ over every prime field admitting the domain. Over $\mathbb F_{65537}$ at length 65,536 and dimension 19,660 the exact numerator is $2(e+1)$ on all 1,093 grid counts from 22,938 through 24,030. The general Paley discrepancy and remaining prime-field thresholds stay open. [Common-factor theorem](../../../ArkLib/Research/ProximityGap/Frontier/DoubleInterpolationCommonFactor.lean) · [Two successive divisions](../../../ArkLib/Research/ProximityGap/Frontier/DoubleQuadraticHeadCount.lean) · [Fermat field and rate-three-tenths family](../../../ArkLib/Research/ProximityGap/Frontier/DoubleQuadraticThreshold.lean)

Write $h=(n-k)/2$ and assume $h$ is integral, $n\ge65536$, $2\le k<n/3$, and $Q\ge2$. For every prime field and every embedding, the first failing count is
$$J=\min(B,\max(h,\lfloor B/2\rfloor)),\qquad B=\lfloor p/Q\rfloor,$$
whenever $\lfloor B/2\rfloor+T\le n+1$ with $T=1+\lfloor(n+3(k-1)+13)/3\rfloor$. The formula starts at budget zero, is exact across both transitions, and gives all good real radii and every positive width. In particular it applies simultaneously at rates $1/4,1/8,1/16$ on every sufficiently long dyadic domain in the corresponding budget range. [Finite theorem](../../../ArkLib/Research/ProximityGap/Frontier/ThreeRegimePrimeThreshold.lean)

For arbitrary lengths, suppose $n\to\infty$, $k/n\to\rho$ with $0<\rho<1/3$, and $p/n\to\lambda$. Write $\beta=\lambda/Q$. On every sequence of prescribed domains and positive interleaving widths, the operational threshold tends to $\min(\beta,\max((1-\rho)/2,\beta/2))$ throughout $\beta\le4/3-2\rho$. The upper endpoints at quarter, eighth and sixteenth rate are respectively $5/6$, $13/12$ and $29/24$. Equality is included, and no parity or rate of convergence is required. [All three limiting regimes](../../../ArkLib/Research/ProximityGap/Frontier/DoubleQuadraticPhase.lean)

On the degree-34 interval there is also a field-size-free exact mass theorem over prime fields. For $e>2080$, $3k\le n$, $n\le k+2e$, $k+e+1\le n$ and $35n+100(k-1)<102(n-e)$, the error probability equals $\min(p,2(e+1))/p$ for every positive width and $k\ge2$. Weighting the quadratic discriminant reduces its coordinate degree bound to $2(T-k)$; domain injectivity and the packing inequality already imply this is below $p$. [Weighted prime-field mass](../../../ArkLib/Research/ProximityGap/Frontier/QuadraticTwoHeadThreshold.lean)

## How to use the general result

The first failing count can also be computed in Lean from explicit finite input data. At 128-bit tolerance the integer budget is the field order divided by $2^{128}$, rounded down. The correctness theorem applies to all four rates and every positive width. Actual numerical evaluation can require a prohibitive number of rank computations. [Executable boundary theorem](../../../ArkLib/Research/ProximityGap/RankExecutable.lean) · [Compiled examples](../../../ArkLib/Tests/ProximityPrize/GrandChallengeReview.lean)

At error count $e$, each failure test uses $L=\lfloor εq\rfloor+1$ witnesses and at least $t=n-e$ agreeing positions. For MCA, put $s=\max(t,k+1)$. Every actual bad label has a support of exactly $s$ sites. For $1\le B<q$, an affine reparametrization puts two of the $L$ labels at zero and one. The rank test uses $\binom{q-2}{B-1}$ scalar sets and $\binom{n}{s}^L$ support patterns per set. For $B=0$ one may fix the sole label at zero. The executable Lean evaluator generates these scalar sets and fixed-size supports directly, stops at first failure and uses the single-pair list test when its field-size condition holds. The entire interval beyond $n-k-1$ errors has the radius-one MCA error. [Fixed-size support theorem](../../../ArkLib/Research/ProximityGap/Frontier/ExactSizeMcaSupport.lean) For lists, choose $L$ supports of exactly $t$ sites, giving $\binom{n}{t}^{L}$ patterns. A positive Vandermonde inclusion–exclusion sum detects distinct compatible codewords. It has $2^{\binom{L}{2}}$ terms per pattern. At 128-bit security and $q<2^{256}$, one base dimension and at most $\binom{L}{2}$ pairwise comparisons per pattern suffice. [MCA criterion](../../../ArkLib/Research/ProximityGap/Frontier/SimultaneousSupportRank.lean) · [List criterion](../../../ArkLib/Research/ProximityGap/Frontier/ListSupportRank.lean) · [Pairwise reduction](../../../ArkLib/Research/ProximityGap/Frontier/ListSupportForcedPair.lean)

The first failing count $e>0$ gives safe radii $[0,e/n)$, which have a supremum and no largest member. Failure at zero gives an empty safe set. If every count passes, one is safe. A small prime-field program cross-checks both rank criteria against exhaustive computation on three length-three codes over fields of sizes three and five, including one width-two list. Numeric production cutoffs beyond the established windows can require further bounds or tractable certificates. [Endpoint proof](../../../ArkLib/Research/ProximityGap/RankBoundary.lean) · [Small-field cross-check](../../../scripts/probes/probe_supplied_domain_rank_thresholds.py)

## An exact list size on every supplied evaluation domain

For an injective Reed–Solomon evaluation domain of length $n$, dimension $1\le k\le n$, and any positive interleaving width, the worst list at $n-k$ errors has exactly $\binom nk$ codewords. This is the last grid point before the minimum distance. Distinct words cannot share a set of $k$ agreements with the center. The all-subsets interpolation construction attains the bound on the supplied domain.

Write $C=\binom nk$ and let $B$ be an integer list budget below the field size. If $\lfloor C/(k+1)\rfloor\le B<C$, the first failing error count is $n-k$. If $C\le B<|F|$, the first failing count is $n-k+1$. These statements classify every real radius and specialize directly to $B=\lfloor |F|/2^{128}\rfloor$. In particular, $|F|\ge 2^{128+n}$ implies the second formula for every dimension. Below this interval the universal rank test still determines the cutoff. A short numerical evaluation may require further estimates. [Exact list size and budget windows](../../../ArkLib/Research/ProximityGap/Frontier/ListInterpolationBoundary.lean)

## 2026-11-21 · An exact MCA threshold from Reed–Solomon shortening

This entry uses downstream source revision `a15abf509f39bf87781119462b81d9c5e08a6848`. The following is a mathematical derivation. Kernel verification will be recorded separately.

Let $n=2^{30}$, $k=n/16$ and $Q=2^{128}$. Let $p$ be prime with $n$ dividing $p-1$. Set $B=⌊p/Q⌋$, $N=2⌊B/2⌋$ and $s=N-n$. Suppose $0≤s≤⌊n/14⌋$. On a multiplicative subgroup of size $n$, the first bad Hamming error count at tolerance $1/Q$ is exactly $N/2$. The supremum of the good real radii is $N/(2n)$. The largest good integer error count is $N/2-1$.

**Good side.** Extend the evaluation domain by $s$ fresh field elements. Let $Z$ be the monic product of their linear factors. Multiply each received row by $Z$ on the old domain and set it to zero on the fresh coordinates. If a scalar has a bad witness on $S$ at $e=N/2-1$ errors, multiplying the witness polynomial by $Z$ gives a witness of degree below $k+s$ on $S$ together with all fresh coordinates. Any two polynomials jointly explaining those rows there vanish at every fresh point. Dividing them by $Z$ and cancelling its nonzero values on $S$ would jointly explain the original witness. Thus each bad scalar stays bad under a single extension of the received rows, independent of the scalar. The longer code has even length $N$, agreement at least $N/2+1$, and $8(k+s)≤N$ because $7s≤n/2$. The theorem HalfPredecessorRateEighthFullWiring.halfPredecessor_badScalar_filter_card_le_length then gives at most $N≤B$ bad scalars for every original pair.

**Bad side.** At $e=N/2$, PackingBudgetFirstJump.overlap_epsMCA_lower_bound_of_supply gives at least $2e+2=N+2>B$ bad scalars. Its hypotheses hold since $n≤2e$, $e+k+1≤n$, and $2(2e-n+2)≤p-n$. Monotonicity and constancy on each Hamming step give the threshold. The case $s=0$ recovers the known half pin. Positive $s$ gives a field window with thresholds strictly above one half. The window excludes the second repository prime with budget $2n$. The general Paley estimate and the remaining prize parameters are open here.

## 2026-11-21 · Scalar list budgets and a rate-half exact slice

The closed-ball list test has a dimension-free reduction. Write $q=|F|$ and $B=\lfloor q/2^{128}\rfloor$. For any linear code over $F$, any positive interleaving arity, and any one radius, the scalar and interleaved tests $\Lambda\le B$ are equivalent whenever $\binom{B+1}{2}<q$. This includes every $q\le 2^{256}$. Indeed, $B\le 2^{128}$, so for $B\ge1$ one has $B(B+1)/2<B2^{128}\le q$. For any $B+1$ distinct interleaved words in one ball, pick a distinguishing coordinate for each pair. The row weights identifying the symbols there form a proper hyperplane with $q^{m-1}$ points. Some row weighting avoids all of these hyperplanes and projects the entire list and its center into a scalar ball of the same radius. Every original agreement survives. Embedding a scalar list into one row proves the converse. This reduces the outstanding list question to scalar RS and leaves its worst-case radius to be determined.

A second Lean theorem removes the field-size restriction whenever the length or the maximum error count is at most $2^{128}$. At budget $B<q$, preserving all mismatches of $B$ designated candidates among $B+1$ uses at most $BE$ proper hyperplanes, where $E$ is the error count. If $BE\le q$, one projection avoids all of them. The scalar budget implies that the values of a listed word on its agreement set determine it, since otherwise the zero scalar ball contains the $q$ multiples of a nonzero difference row. This separates the unprotected candidate as well. Consequently the general list-decoding challenge through length $2^{128}$ reduces to determining the scalar threshold on the supplied field and domain, at all widths and every field size. [Statement and proof](interleaved-list-projection.md#a-width-independent-threshold-over-every-finite-field)

A direct construction gives an exact slice with large block length. Let $n=Ms$, $k=bs$, $1\le b<M$, and let $D$ be a cyclic subgroup of order $n$. Its $s$-power map has $M$ fibers of size $s$. Set $H(X)$ to the monic polynomial vanishing on $s-1$ points of one reserved fiber. Use the single received word $H(X)X^k$. For each $b$-subset $T$ of the other $M-1$ fiber values use the polynomial
$$f_T(X)=H(X)\left[X^k-\prod_{a\in T}(X^s-a)\right].$$
The two leading terms cancel, leaving degree at most $(s-1)+(b-1)s=k-1$. Its agreement set consists exactly of the $s-1$ reserved roots and the $bs$ points in the chosen fibers. Distinct choices have different agreement sets, hence give distinct codewords. This proves a list lower bound of $\binom{M-1}{b}$ at $k+s-1$ agreements, independently of the field characteristic.

For $M=4,b=2$, the three candidates have distance $s+1$ from the center. At radius $s$, the minimum distance $2s+1$ forces every list to have size at most one, also after interleaving. Thus for a budget of two the last good integer radius is $s$, and the supremum of the good real radii is $(s+1)/(4s)$. At $n=2^{30}$ the prime $680564733906249808969588989158290882561$ has this budget. The exact radius pair is $268435456,268435457$. The repository's first sponsor field has a different budget. Run `python3 -O scripts/probes/probe_quarter_coset_lists.py` to verify the prime, subgroup order, quotient polynomials and finite tests. The existing three-coset syzygy is described in `_SW1_F1_UniformSylvesterRefuted.lean`.

## 2026-11-21 · Subfield obstruction to the workbench cancellation conjecture

The quantifier over all finite fields in `ShawFlatnessConjecture` in `PROXIMITY_PRIZE_WORKBENCH.lean` admits the following counterexample. For an odd prime $p$, take $F=\mathbb F_{p^2}$, $D=\mathbb F_p^\times$, and $\psi(x)=\exp(2\pi i\operatorname{Tr}(x)/p)$. The character is primitive as an additive character of a field. Choose $b\ne 0$ of trace zero. Then every summand in $\eta_b$ equals one, and $|D|^2\le p^2$. The proposed constant would have to satisfy $C^2\ge (p-1)/\log_2(p^2/(p-1))$ for every odd prime.

Even a dyadic subgroup which generates the whole field can exhibit linear-size sums. Put $n=2m$ with $m$ a power of two. Choose a prime $p\equiv3m+1\pmod{4m}$ of size polynomial in $m$ by Linnik's theorem. For $m\ge4$, $D=\mu_{2m}\subset\mathbb F_{p^2}$ generates the field and has the disjoint parts $A=\mu_m\subset\mathbb F_p$ and $uA$ with $u\notin\mathbb F_p$. In the basis $(1,u)$ let the character depend on the second coordinate. Averaging its dilations by nonzero prime-field scalars gives the exact mean $m-m/(p-1)$ by additive orthogonality. The maximum absolute period is at least this mean, whereas $\log_2(p^2/n)=O(\log n)$. The finite certificate in `scripts/probes/probe_shaw_generating_quadratic.py` checks a length-$2^{30}$ example and the bound $C>1442$. The prime-field cancellation problem survives. Bourgain and Glibichuk's Theorem 5 gives the relevant quantitative intersection hypothesis for extension fields. [Paper](https://www.math.ias.edu/files/avi/Bourgain_Glibichuk.pdf)

The reference PDFs in `research/` include [Kambiré](https://arxiv.org/abs/2604.09724), [Jeronimo](https://arxiv.org/abs/2609.05870), [Harsha, Kumar and Saptharishi](https://arxiv.org/abs/2610.08610), and [Chiesa, Weissenberg, Yogev and Zheng](https://arxiv.org/abs/2611.15128). Jeronimo gives a direct prime-field bound polynomial in $n$ at fixed capacity slack. An unspecified polynomial exponent does not certify the literal integer budget $\lfloor q/2^{128}\rfloor$ for a given production code.

## 2026-11-21 · Fourth moment at the two named prize primes

I am running the exact G139 half-window injectivity test at the primes in `_PrizeShapePrimeP30.lean` and `_PrizeShapePrimeP30Second.lean`. The existing full-size G139 arithmetic artifact uses a third prime ending in 196377235457. Its result cannot be transferred between these fields. The target here is the production fourth moment. The higher even moments entering the uniform Paley bound are separate obligations. Results will be appended after the exhaustive checks finish.

### Concrete shortening prime and exact error counts

For $p=7^5 2^{144}+1=374808624551704183139790817008401011831012851713$, the Lucas witness is 3 and the order-$2^{30}$ generator is 287207082126316176040739287625456263882736992611. At the original tolerance the budget is 1,101,463,552. The predecessor is good at 550,731,775 errors. At 550,731,776 errors the packing supplies 1,101,463,554 scalars. The supremum is $16807/32768$. These numbers use the prime displayed here.

More generally, at any integer $e$ with $n≤2e$, use the extended length $N=2e+2$. Provided $e+k+1≤n$, $e+1≥1699$, $8(k+N-n)≤N$, $N≤p$, and $2(2e-n+2)≤p-n$, the same two proofs give the exact worst-case error probability $(2e+2)/p$ at radius $e/n$. This describes an interval of errors even when the field budget crosses the target outside that interval.

### Paley sharp-constant counterexamples

For the order-64 subgroup at $p=16,890,817$, one multiplicative coset of frequencies exceeds the entire proposed unit Gaussian moment budget at each depth 9 through 20, including the ceiling of the natural logarithm of the prime, 17. The depth-2 through depth-5 bounds all pass. Three further examples near the production value of the log field size divided by the log subgroup size fail the proposed unit bound already at depth two. Run `python3 -O scripts/probes/probe_paley_minimal_valuation_witness.py` for the exact checks. The [disproof log](../../../docs/research/proximity-gap/DISPROOF_LOG.md) gives the derivation. The unspecified-constant bound remains open.

## 2026-11-21 · Exact list of the geometric-sum center

Let $n=Mh$, $M\ge3$, $h+1>M$, and let a field contain all $n$ distinct $n$th roots of unity. For the code on $\mu_n$ of dimension $k=(M-2)h$, set $w=1+X+\cdots+X^{(M-1)h-1}$. Its **entire** list at $h+1$ errors has exactly $M-1$ words. At most $h$ errors gives an empty list for this center.

To see this, for a candidate polynomial $P$ of degree below $k$ let $D$ be the monic vanishing polynomial of its error locations. The polynomial $D(w-P)$ vanishes on the domain, is monic, and has degree at most $Mh$. Consequently $D(w-P)=X^{Mh}-1$ and $\deg D=h+1$. The leading $h$ coefficients of $w-P$ are all one. Comparing the top $h$ coefficients in the product forces $D=X^{h+1}-X^h+aX+b$. Its $h+1$ distinct roots lie on $M$ fibres of $x\mapsto x^h$, so two lie on a common fibre with value $t$. There $D(x)=(t+a)x+b-t$. Two roots force $a=-t$, $b=t$, giving $D=(X^h-t)(X-1)$. Distinctness forces $t\ne1$. Each of the $M-1$ choices $t\in\mu_M\setminus\{1\}$ gives a distinct error set and the polynomial $P=w-(X^n-1)/D$ has degree below $k$: polynomial division, or comparison of leading coefficients in $(X^n-1)/D$, cancels the top $h$ coefficients. At every point in that error set the complementary vanisher is nonzero.

For $M=4$, the previously constructed quarter-coset center $X^{2h}(X^h-1)/(X-1)$ differs from $w$ by $(X^{2h}-1)/(X-1)$, which is a codeword. Thus the center gives exactly three candidates at the first nonunique radius even at $n=2^{30}$. A fourth candidate at the same radius would require a different code coset. The global maximum for budget three still needs proof. `python3 -O scripts/probes/probe_geometric_word_exact_list.py` independently enumerates every possible agreement-set vanisher at $(p,n,k)=(13,12,4),(17,16,8),(97,16,8),(31,15,5)$ and returns counts $2,3,3,2$. The general argument above is a paper proof.

### Independent verification of the first-field ceiling below one third

The first-field rate-half construction gives at least 1,073,741,826 bad scalars at 357,913,941 errors. This improves the existing Lean ceiling by one Hamming step. Its generator, six exceptional evaluations, and all three fractional linear maps are checked by `python3 -O scripts/probes/probe_rate_half_mobius_seams.py`. An independent run returned 66, 258, and 1,026 explicit witness labels at subgroup lengths 64, 256, and 1,024 in the same prime field. The production conclusion uses the coordinate-count argument in [the full proof](../../../docs/research/proximity-gap/rate-half-mobius-seams.md).

Theorem 2 of Corvaja and Zannier supplies an independent production-size coordinate count. Take the smooth projective curve $\mathbb P^1$ over the first prime field and functions $u=X^n$, $v=R(X)^n$, where $R=f_j^{-1}f_i$ is one of the relative maps. Its four nonzero entries and nonzero determinant put the zero and pole of $R$ at distinct finite nonzero points. Thus $u,v$ have disjoint divisor supports and are multiplicatively independent modulo constants. Both have degree $n$ and nonzero differential since $p\nmid n$ and $R$ has degree one. The set of zeros and poles has four elements, giving $\chi=2$. Every $x\in\mu_n$ with $R(x)\in\mu_n$ contributes at least one to the theorem’s multiplicity sum. Its upper bound is $\max((108n^2)^{1/3},12n^2/p)$. At $n=2^{30}$ the second term is below one and the first has integer part 4,993,531. Removing both endpoints for each of three unordered pairs and the 27 exceptional positions of the proof leaves at least 1,043,780,611 available positions. The construction needs 536,870,910. This checks the finite-characteristic hypotheses directly against page 1929 of [the paper](https://doi.org/10.4171/jems/409).

**The radius is optimal for witnesses covered by three decoded affine lines.** At an error count $e$, let a line have $z$ joint positions. Each of its selected bad scalars needs at least $\max(1,n-e-z)$ agreements outside those positions, and each outside position can serve at most one scalar on that line. Thus the line has at most $e+1$ selected scalars. This follows from $(n-z)/(n-e-z)=1+e/(n-e-z)$ when $z<n-e$, and from $n-z\le e$ otherwise. At $e=357913940$, three lines can supply at most $3(e+1)=1073741823$, below the overbudget requirement of 1,073,741,825. This also excludes improvements from multi-fresh agreement on those same three lines. A smaller ceiling would require witnesses outside their union. The exact first-field rate-half threshold remains open.

The common-locator degree $c=k-4$ is also maximal within the construction with three nonconstant edge-direction maps and cores of size $s=2(n-1)/3$. Write $d=k-1-c$ for the remaining edge degree and $b_i$ for the nodes belonging to precisely the two cores on edge $i$. Counting core multiplicities gives $\sum b_i\ge 3s-n-2c=2d$. The edge-difference vector vanishes at all its $b_i$ nodes after the common locator is removed. A nonconstant residual direction requires $b_i\le d-1$. Consequently $2d\le3(d-1)$ and $d\ge3$. The construction realizes $d=3$ with two nodes per edge.

## 2026-11-21 · Exact fourth moment at both named primes

On each field the ordered scan of $1\le r\le 536870912$ produced 536870912 distinct low 64-bit limbs of the least nonnegative representatives of $(g^r-1)^{2^{30}}\bmod p$. Distinct limbs certify distinct residues exactly. The scan checked the generator order and the endpoint power of each of six disjoint consecutive shards. At the positive control $(n,p,g)=(64,17318209,9133071)$ it found 29 distinct images on 32 inputs, with collisions $(4,11),(2,13),(23,30)$. The full finite evaluation was performed by C++/GMP. The general implication from half-window injectivity to the additive relation classification is in Lean. A kernel replay of the 536870912 evaluations was not performed.

It follows that the exact ordered additive energy in both fields is $E_2=3n(n-1)=3458764510599315456$. In detail, an equality $a+b=c+d$ with $a\ne c$ writes $c(a/c-1)=b(d/b-1)$. Raising to $n$ and using half-window injectivity identifies the exponents up to sign, since inversion preserves the signature. Equal ratios give $c=b$ and $a=d$. Inverse ratios give $a=-b$ and $c=-d$. The case $a=c$ gives $b=d$. The two permutations and the zero-sum family each have $n^2$ members, each pair overlaps in $n$ members, and their triple intersection is empty in odd characteristic. Character orthogonality gives the DC-subtracted fourth moment $E_2-n^4/p$ separately for each prime. The next moment needs control of sums of three subgroup elements.

Reproduce with a C++17 compiler and GMP. Use a fresh directory name for each execution. On Homebrew, add `-I"$(brew --prefix gmp)/include" -L"$(brew --prefix gmp)/lib"` to the compile command.

```sh
c++ -O3 -std=c++17 scripts/probes/probe_sponsor_phi.cpp -lgmpxx -lgmp -o /tmp/sponsor-phi
/tmp/sponsor-phi positive-control /tmp/sponsor-phi-control
/tmp/sponsor-phi first /tmp/sponsor-phi-first 6
/tmp/sponsor-phi second /tmp/sponsor-phi-second 6
```

The first prime ends in 120141565953, the second in 841924915201. The exact primes and generators are readably listed in the verifier and their order and primality proofs are in the two `_PrizeShapePrimeP30` modules. The link to the Lean classification is [G139PhiInjectiveSidonBridge](../../../ArkLib/Research/ProximityGap/Frontier/_G139PhiInjectiveSidonBridge.lean).

## 2026-11-21 · A rate-half bad radius at the first prime

The three-polynomial construction produces at least $n+2$ distinct bad scalars at $357913941$ errors, one Hamming step below the earlier full-scale construction. The operational supremum is therefore at most $357913941/1073741824 < 1/3$. The matching predecessor bound remains open. The transfer from the three polynomial heads to the production MCA event is a written proof. The six special coordinates and finite inequalities have a reproducible exact probe. The Lean arithmetic module verifies the finite parameters and six special directions. The general fractional-linear intersection estimate has now also been kernel-checked, as recorded below. [Proof and verification scope](../../../docs/research/proximity-gap/rate-half-mobius-seams.md) · [Probe](../../../scripts/probes/probe_rate_half_mobius_seams.py)

## 2026-11-21 · More than 125 million cosets exceed the Ramanujan ceiling at the first prize prime

For the prime in `_PrizeShapePrimeP30.lean` and the subgroup of order $2^{30}$, one positive nonprincipal Gauss period exceeds **104498**. At least **125802244** distinct nonzero subgroup cosets have period strictly greater than $2\sqrt n=65536$. The proof lifts the Cayley graph to a lattice, chooses an explicit nonnegative function on its signed squarefree layers, and takes its Euclidean norm on each fiber. Cauchy–Schwarz controls the adjacency form through collisions. Removing the constant Fourier mode gives the first bound. Bounding the mass of every individual Fourier mode gives the count. These are lower bounds at the literal production prime. The logarithmic Paley upper bound remains open. The exact-integer probe verifies both numerical comparisons. [Written proof](../../../docs/research/proximity-gap/DISPROOF_LOG.md#2026-11-21--a-positive-nonprincipal-period-exceeds-104498-at-the-first-prize-prime) · [Probe](../../../scripts/probes/probe_paley_abelian_cover_floor.py) · [Lean lemmas](../../../ArkLib/Research/ProximityGap/Frontier/AbelianCoverPeriodFloor.lean)

**Kernel check for the abelian-cover result.** Lean 4.35.0 built `AbelianCoverPeriodFloor.lean` against the repository's mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. All eight axiom reports contain only standard axioms. The two exact integer certificates depend solely on `propext`. The generic fiber norm, lifted-step, threshold-mass and mean-removal estimates are kernel-checked. The lattice-layer counting and Fourier application to the specific production subgroup are written proofs.

## 2026-11-21 · Shortening on the second rate-one-sixteenth field

The budget on the repository's second prime is twice the length. Taking $N=1,150,437,668$ gives the lower bound $575218834/1073741824$ on its rate-$1/16$ supremum. This advances the $17/32$ bound in SeventeenThirtyTwoDeltaStarFloor by 4,793,490 Hamming steps. The upper endpoint for this field remains open. For the separate prime $7^5 2^{144}+1$, the primality, generator order and budget-window lemma have passed Lean 4.35.0 with only propext, Classical.choice and Quot.sound. Kernel verification of the full incidence and packing argument is pending.

## 2026-11-21 · Uniform upper bounds for the actual periods at both prize primes

For $n=2^{30}$, every nonzero frequency satisfies $|\eta_b|<1059557319$ at the first prize prime and $|\eta_b|<1059633924$ at the second. These improve the trivial ceiling $n=1073741824$ by more than fourteen million at each prime. The bound keeps linear dependence on $n$, well above the conjectured square-root scale.

**Dyadic determinant bound.** Let $p$ be an odd prime, $H\subseteq\mathbb F_p^\times$ a subgroup of order $n$, and $d$ a power of two with $2d\mid n$. Then for every $b\ne0$,

$$
\frac{|\sum_{x\in H}\exp(2\pi i bx/p)|}{n}
\le 1-\frac{8}{d}(2p)^{-2/d}.
$$

Choose $h\in H$ of order $2d$. For each coset of $\langle h\rangle$, absorb its representative into $b$ and let $v_i$ be the representative in $\{1,\ldots,p-1\}$ of $bh^i$ for $0\le i<d$. The opposite $d$ elements give conjugate phases. It is enough to bound both signs of the mean of the $d$ real cosines.

For the positive sign take $a_i$ to be the least absolute residue of $v_i$ and set $m=p$. For the negative sign take $a_i=2v_i-p$ and set $m=2p$. In either case the signed cosine is $\cos(2\pi a_i/m)$ and $|a_i|\le m/2$. Form the $d$-by-$d$ integer matrix of multiplication by $A(X)=\sum_{i<d}a_i X^i$ modulo $X^d+1$ in the power basis. Its determinant is nonzero because $X^d+1$ is irreducible over the rationals and $A$ has degree below $d$ and is nonzero. Its columns are the signed cyclic shifts of the coefficient vector.

Modulo $p$, each successive shift is $h^{-1}$ times the preceding one, including the wraparound entry because $h^d=-1$. For the negative sign all entries are also odd, so the columns agree modulo $2$. For each column after the first, subtract a multiple of the first chosen to match its proportionality constant modulo $p$, and chosen odd when $m=2p$. The resulting $d-1$ columns are divisible by $m$. Thus $m^{d-1}\le|\det|$. Hadamard's inequality bounds $|\det|\le(\sum_i a_i^2)^{d/2}$.

The chord bound $1-\cos(2\pi u)=2\sin^2(\pi u)\ge8u^2$ for $|u|\le1/2$ now gives a deficit of at least $8m^{-2/d}/d$ in the signed mean. Taking the weaker of $m=p,2p$ and averaging the cosets proves the displayed inequality. At $d=256$ the guaranteed saving is $2^{25}/(2p)^{1/128}$. Exact integer powers put this quantity in $(14184505,14184506)$ and $(14107900,14107901)$ respectively. The probe also enumerates both sign branches for all frequencies at $p=17,97$ and $d=2,4,8$. Banks and Shparlinski give related estimates using squared least residues and the geometry of numbers. [Exact probe](../../../scripts/probes/probe_paley_dyadic_period_ceiling.py) · [Banks and Shparlinski, arXiv:1310.5669](https://arxiv.org/abs/1310.5669)

## 2026-11-21 · Larger lists on the two named length-$2^{30}$ domains

At rates $1/2,1/4,1/8$, the first prime already exceeds its scalar list budget at **501219329, 771744959, 922484737** errors respectively. The corresponding upper bounds on first failure for the second prime are **502118109, 771749148, 922611581**. The same lower bounds on list size hold for all positive widths. The construction groups inverse pairs of dyadic quotient roots by their locator values at one and assigns previously unused sites to the resulting groups. At half rate it gains 2,097,152 and 1,198,372 agreements over the prescribed-product construction at the same quotient order. Lean verifies the locator and allocation lemmas. The numerical bounds use a written proof and an exact integer recurrence. Worst-case safety at the preceding Hamming counts remains open. [Proof and verifier](reciprocal-fiber-lists.md)

Separating locator values by their orientation and using both spare fibers at half rate improves all six bounds. In rate order $1/2,1/4,1/8$, explicit over-budget lists occur by **500520279, 771742301, 922365581** errors on the first named prime and **502025926, 771747593, 922568400** on the second. The half-rate construction certifies 1,083,512,160 and 2,198,117,102 distinct words after subtracting the intersections of the two selected pools. These are upper bounds on the first failing error count for every positive width. [Construction and numerical receipts](oriented-fiber-list-bounds.md) · [Integer verifier](../../../scripts/probes/probe_oriented_fiber_lists.py)

At rate $1/8$, placing the $2^{23}-1$ common roots on a third fiber leaves both anchor fibers free. Every 17-set misses 109 of 126 ordinary quotient nodes. One fiber therefore preserves enough candidates to give **1,077,692,870 words by 922,101,604 errors** at the first named prime and **2,197,233,550 words by 922,447,288 errors** at the second. These improve the first-failure upper bounds by 263,977 and 121,112 errors at every positive width. Lean checks the averaging and Reed–Solomon list construction, and independent verified replay accepted 22,213 declarations. The signed candidate populations follow from the exact integer recurrence and the cyclotomic identities in the written proof. Exact first failure at both primes remains open. [Proof and numerical receipts](oriented-fiber-list-bounds.md#a-third-fiber-for-the-common-roots-at-rate-one-eighth) · [Lean construction](../../../ArkLib/Research/ProximityGap/Frontier/TwoAnchorListWitness.lean)

At rate $1/16$, splitting seven spare fibers gives first-bad upper bounds **989855741** and **989855744** on the first and second named primes. The two lists contain at least 1,140,831,740 and 3,108,199,779 distinct codewords. A rotation-invariant sum of dyadic root weights keeps the seven candidate pools disjoint. [Construction and certificate](reciprocal-fiber-lists.md#seven-spare-fibers-at-rate-one-sixteenth)

## 2026-11-21 · The order-eight prescribed-product list at the rate-half MCA predecessor

Al Kindi's Theorem 1.1 combines a prescribed-product quotient list with common polynomial roots. It gives at least $\binom{M-1}{b+1}/M$ list members at $k+2s-1$ agreements for $n=Ms$, $k=bs$, $s\ge2$ and $1\le b\le M-2$. The reserved-fiber construction above uses only monicity, and its count can be larger when the budget is small. For production-scale list ceilings the extra $s$ agreements in the published theorem matter. [Al Kindi, ePrint 2026/2245](https://eprint.iacr.org/2026/2245)

At the first repository prime, put $M=8$, $s=n/8$, $k=4s$. Consider Al Kindi's seven quotient heads for five-subsets of $\mu_8$ sharing one product. Each complement is a triple. Rotation reduces every product class to triples with exponent sum zero modulo eight. Test the following attempted MCA construction. At each coordinate the two-component polynomial heads take the form $A(x)+V(x)Q_i(x^s)$, with at most $s$ common zeros of the vector multiplier $V$. The received pair can be chosen freely. A scalar supplied by a head extends its own joint core by one fresh coordinate. If this construction supplies at least $n$ distinct scalar labels from four or more active heads, at least one of those heads has joint core size at most $2n/3$. This excludes an over-budget witness of this form at $e=(n-1)/3-1$ errors, where every active core would need at least $n-e-1=(2n+1)/3$ points. For at most three heads the direct slot count is $3(e+1)=n-1$. This restriction concerns one-fresh witnesses from one prescribed-product class. Other families and witnesses needing several fresh agreements are open.

Here is a finite certificate for the four-to-seven-head claim. At quotient node $y$, partition the active heads by their actual $Q_i(y)$ in the prime field and let $d_y$ be the number of classes. Give the heads nonnegative weights $w_i$ with total $W>0$. Give each available label weight $l\ge0$, and charge $c\ge0$ per zero of $V$. The sum of agreement weights plus label weights less root charges is bounded pointwise on this fiber by
$$U_y=\max\{\max_G \textstyle\sum_{i\in G} w_i + l\,\mathbf1_{d_y>1},\quad l d_y,\quad W-c\}.$$
Indeed the collinear heads give at most one finite new direction when the received pair equals one of their values. An unexplained received value yields no joint agreements and at most one direction per distinct value. At a root, simultaneous agreement uses up a root charge. Count a direction only at a point where the scalar equality extends a genuine vector discrepancy. Since each fiber has size $s$ and there are at most $s$ roots, a supply of at least $8s$ labels bounds the minimum joint core by $s(\sum_y U_y-8l+c)/W$. The linked integer verifier exhibits weights for every one of the 64 active subsets, in every case giving a ratio at most $16/3$. It obtains the actual equality classes by modular arithmetic. The proof uses the certificate inequalities directly. [Verifier](../../../scripts/probes/probe_rate_half_eight_fiber_head_bound.py)

## 2026-11-21 · Two-line packing gives a rate-sixteenth MCA floor above 60%

**Status.** This is a written proof for two-row MCA in the repository's witness-set definition. The numerical comparisons use exact rationals. Kernel verification of the generalized incidence argument is pending.

Let $n$ be the length of an injective Reed–Solomon evaluation domain in a finite field, $1\le k\le n/16$ the dimension, $d=k-1$, $e$ the integer error allowance and $t=n-e$ the agreement threshold. For $n-k\le2e\le n-2$, the maximum number of bad scalars over all received row pairs is **exactly $2e+2$**. The upper bound extends to $n-k\le2e$ and $t\ge2n/5$ for $n\ge60{,}000$. At $n=2^{30}$ it holds through $E=647{,}626{,}307$ errors, where $t\ge396851n/10^6$.

**Incidence facts.** Suppose there are $2e+3$ bad scalars. For each, select a witnessing polynomial and its full agreement set. On a line of selected points the polynomial has the form $A+\gamma B$. The line's core consists of the $z$ coordinates where the received rows equal $(A,B)$. Each of its $L$ points has at least $\max(1,t-z)$ fresh agreements, disjoint across the line. The extra 1 follows from badness on the witnessing subset. Hence $z+L\max(1,t-z)\le n$ and $L\le e+1$. A point off the line agrees on at most $d$ core positions. Distinct determined cores intersect in at most $d$ positions, and a noncollinear triple has at most $d$ common agreements, by polynomial root counting. A collinear triple has exactly its line's core as common agreement set. [Half-predecessor incidence assembly](../../../ArkLib/Research/ProximityGap/Frontier/_HalfPredecessorIncidenceAssembly.lean) · [Core intersection lemma](../../../ArkLib/Research/ProximityGap/Frontier/_HalfPredecessorRateEighthFullWiring.lean)

For a subfamily of $M$ points let $W$ be the average common agreement count of an unordered triple. If the largest line has $L_{\max}$ points, every pair extends to at most $L_{\max}-2$ collinear triples. The collinear fraction is thus at most $(L_{\max}-2)/(M-2)$. Coordinate multiplicities have mean at least $Mt/n$. For $f(x)=x(x-1)(x-2)$, $v\ge2$ and $x\ge0$ one has $f(x)-f(v)-f'(v)(x-v)=(x-v)^2(x+2v-3)\ge0$ and $f'(v)>0$. Summing the tangent bound and double counting gives $W\ge nf(v)/f(M)$ for $2\le v\le Mt/n$.

**Below half.** Take $M=2e+3$ and $2e\le n-2$. If $2z>2n-3t+4d$, every triple outside the line has at least $3(t-d)-2(n-z)>d$ common fresh agreements. All outside points therefore lie on a single secant, and two lines cover at most $2e+2$ points. Hence $z\le n/4+2d\le3n/8-2$. Five on-line points would require $5t-4z>n$ coordinates. Consequently $L_{\max}\le4$ and $W\le d+n/(M-2)<n/16+1/15$, using $M-2>15n/16$. At $v=M/2$ the lower bound gives $W\ge n(M-4)/(8(M-1))>n/8-2/5$. This contradicts the upper bound for every $n\ge16$.

For equality, take two cores $A,B$ of size $t-1$ covering the domain, with intersection $I$ of size $n-2e-2$. Let $Z$ be the monic polynomial with simple roots $I$. Assign rows $(0,0)$ on $A$ and $(XZ,Z)$ on $B$. They agree on $I$, and the displayed polynomials have degree below $k$. For each $x\in A\mathbin{\triangle}B$, scalar $-x$ gives a witness on the opposite core together with $x$. The $t-1\ge k$ core positions force any explaining pair to equal the core pair, which fails at $x$ since $Z(x)\ne0$. This supplies $2e+2$ distinct scalars.

**Beyond half.** Fix $s>0$ with $2s<3t-n-3d$, and call a determined line large if $z\ge t-s$. Given two large lines, an outside point agrees at most $2d$ times inside their union, and at most $n-2(t-s)+d$ times outside it. Their sum is below $t$. Two lines then cover all points, contradicting their occupancy bounds. Otherwise remove the unique large line if one exists, leaving $M\ge e+2$ points. Each line determined by the remaining points has $t-z>s$ and satisfies $L-1\le e/(t-z)<e/s$. Its collinear triple fraction is therefore globally below $1/s$, since $M-2\ge e$. Collinear triples weigh at most $t$, and the others at most $d$. For $a\le t/n$ with $aM\ge2$, the resulting bounds are
$$
na^3-3a^2n/M\ \le\ nf(aM)/M^3\ \le\ W\ \le\ d+t/s .
$$
The two-core step is the repository's [quantitative covering argument](../../../ArkLib/Research/ProximityGap/Frontier/_HalfPredecessorRateQuarterComplementaryCores.lean).

Here $e\ge15n/32$ and $t\le17n/32$. Taking $a=2/5$, $s=n/160$ gives $2s=n/80<3t-n-3d$ because $d\le n/16-1$. The upper bound is at most $n/16+84$ and the lower exceeds $(2/5)^3n-2$, which contradict each other for $n\ge60{,}000$. At $n=2^{30}$ use $a=396851/10^6$, $s=n/660$. The exact inequalities $660(3a-1-3/16)>2$ and $n(a^3-1/16)>373$ apply. Then $W<n/16+350$ and $W>na^3-2$, an impossibility. More generally, for every fixed $a>(1/16)^{1/3}$ in this band one can take $s$ proportional to $n$ with $2s/n<3a-1-3/16$, giving the cap for all sufficiently large lengths.

**Production consequences.** Let $n=2^{30}$, $k=n/16$, $Q=2^{128}$ and $B=\lfloor p/Q\rfloor$. The second repository prime has $B=2n$. Goodness at $E=647{,}626{,}307$ gives $\delta^*\ge647626308/1073741824$ by Hamming-step constancy. For any prime $p\equiv1\bmod n$ with $n\le B\le1{,}295{,}252{,}617=2E+3$, the first bad error count on the order-$n$ multiplicative domain equals $e_*=\lfloor B/2\rfloor$. At $e_*-1$ there are at most $2e_*\le B$ bad scalars. At $e_*$ the overlap construction supplies $2e_*+2>B$; its hypotheses $n\le2e_*$, $e_*+k+1\le n$ and $2(2e_*-n+2)\le p-n$ hold throughout this window. Thus the supremum is $e_*/n$. The second-prime floor has no matching upper endpoint from this proof. The full list-decoding and prime-field Paley conjectures remain open. [Overlap packing lower bound](../../../ArkLib/Research/ProximityGap/Frontier/_PackingBudgetFirstJump.lean)

## 2026-11-21 · Three-list bound for shifted low-degree centers at rate one half

Let $n=4h$ be a power of two with $h$ even, let $p\equiv1\pmod n$ be prime, and evaluate polynomials of degree below $2h$ on $\mu_n\subset\mathbb F_p$. Suppose $p^{n/8-1}>(2h+2)^{n/2}$. If a received word is represented on the domain by $w(x)=A(x)/x^t$ with $0\le t\le h$ and $\deg A\le3h-1$, its list at $h+1$ errors has at most **three** words. This includes every polynomial center of degree at most $3h-1$. The preceding geometric-sum example attains three. At $n=2^{30}$ the numeric hypothesis holds for every $p\ge 2^{128}$, since $2h+2<2^{30}$ and $128(n/8-1)>30n/2$.

**Error moments.** Cancel common powers of $X$ from the representation first, so $A(0)\ne0$ if $t>0$. A center equal to a codeword has only itself at this radius for $h>0$. For each other candidate $P$, the nonzero residual $A-X^tP$ has at most $3h-1$ roots, while agreement supplies at least $3h-1$. Hence it has exactly that degree and exactly those roots, and the error set $E_P$ has size $h+1$. Its monic vanisher $L_P$ satisfies $L_P(A-X^tP)=c_P(X^n-1)$ with $c_P\ne0$. For $t<h$, the leading $h-t$ coefficients of $A-X^tP$ are independent of $P$, so its leading coefficient $c_P$ is fixed and polynomial division shows the top $h-t$ coefficients of $L_P$ are fixed. For $t>0$, the identity modulo $X^t$ gives $L_P/c_P\equiv -1/A\pmod{X^t}$. In particular the first $t$ coefficients of $L_P/L_P(0)$ are fixed. Newton's identities therefore make $\sum_{x\in E_P}x^r$ independent of $P$ for every nonzero integer $-t<r<h-t$, using reciprocal roots for $r<0$.

**Lifting moment equalities.** For any two candidates write $f_j=1_{E_P}(g^j)-1_{E_{P'}}(g^j)$ with $g$ a generator of $\mu_n$, and $F(T)=\sum_{j=0}^{n-1} f_jT^j\in\mathbb Z[T]$. The moment equalities imply $F(g^r)=0$ modulo $p$ for every odd integer in that interval. These are at least $n/8-1$ distinct primitive $n$th roots. For a complex primitive $n$th root $\zeta$, the integer norm of $F(\zeta)$ is the determinant of multiplication by $F$ on $\mathbb Z[T]/(\Phi_n)$. Modulo $p$, evaluation at the distinct primitive roots diagonalizes this matrix. Its rank deficiency therefore forces the integer determinant to be divisible by $p^{n/8-1}$ (Smith normal form). Every complex conjugate has magnitude at most $\sum |f_j|\le 2h+2$, and there are $n/2$ conjugates. The numeric hypothesis forces norm zero. Since $\Phi_n=T^{n/2}+1$, reduction of $F$ gives $f_j=f_{j+n/2}$ for every $0\le j<n/2$.

**Excluding a fourth word.** This equality says the indicators of every two error sets have the same imbalance on each opposite pair $\{x,-x\}$. Since each error set has odd size $h+1$, some pair has nonzero imbalance in the first one. The same point of that pair belongs to every error set. For distinct candidates the minimum distance $2h+1$ gives $|E_P\cap E_{P'}|\le 2(h+1)-(2h+1)=1$. Four error sets would thus leave four disjoint $h$-sets after deletion of their shared point, in a space of size $4h-1$. This proves the cap. `python3 -O scripts/probes/probe_geometric_word_exact_list.py` checks all $\binom{16}{5}$ supports at each $t=0,1,2,3,4$ over $p=2013265921$, and verifies the production exponent comparison. The proof applies to the stated class of centers. A bound for arbitrary centers or a four-word witness is still required to pin the global budget-three threshold.

**General center test.** For any received word, set $M=X^n-1$ and use its degree-below-$n$ interpolant. A nonzero $Q$ of degree $\le h$ exists with $A=Qw\bmod M$ of degree $<3h$, by $h$ homogeneous linear constraints on $h+1$ coefficients. For every candidate $i$ with error locator $L_i$, $c_i=L_i(A-QP_i)/M$ is a constant. At most one vanishes. For distinct candidates, $A_{ij}=(P_i-P_j)L_iL_j/M$ is a nonzero polynomial of degree at most one. Both divisions are exact by evaluation on all of $\mu_n$. Thus $c_iL_j-c_jL_i=-Q A_{ij}$. Picking $j$ with $c_j\ne0$ shows all locators lie in $\operatorname{span}\{L_j,Q,XQ\}$. A general $Q$ can have exponents throughout $[0,h]$; the preceding moment argument does not impose its dense-window conclusion on arbitrary $Q$.

A stronger norm estimate covers **every denominator of degree at most $h/2$** at $n=2^{30}$, $p\ge2^{128}$. Suppose $w=A/Q$ with $\deg A\le3h-1$, $\deg Q\le h/2$, and $Q$ nonzero everywhere on $\mu_n$. The same factorization of $L_P(A-QP)$ supplies fixed leading locator coefficients, hence equal positive power sums for $1\le r<h-\deg Q$. This gives at least $h/4$ odd frequencies. Complex Fourier Parseval gives $\sum_{j\text{ odd}}|F(\zeta^j)|^2\le n\sum_u f_u^2\le 2n(h+1)$. The primitive embeddings number $n/2$, so AM–GM gives $|\mathrm{Norm}\,F(\zeta)|\le [4(h+1)]^{n/4}$. At $h=2^{28}$, $[4(h+1)]^4<2^{128}\le p$, hence $p^{h/4}>[4(h+1)]^{n/4}$. The same contradiction excludes four close codewords. The calculation uses only Parseval for a signed indicator vector. Sharpness for dense denominators above this degree remains open.

**Field-uniform consequence of the dyadic determinant bound.** For dyadic $n\ge4\log_2(2p)$, every nontrivial period satisfies $|\eta_b|/n\le1-2/\log_2(2p)$. Choose $d$ as the smallest power of two at least $\log_2(2p)$, so $2d\mid n$ and $x=\log_2(2p)/d\in[1/2,1]$. Concavity of $\log_2$ between 1 and 2 yields $\log_2(2x)\ge2x-1$, equivalently $8x2^{-2x}\ge2$. Substitution in the proved deficit $8(2p)^{-2/d}/d$ gives the stated constant.

## 2026-11-21 · Exact list-budget-three boundary for dimension two

For $n=4h\ge4$ distinct evaluation points and dimension $k=2$, the largest possible minimum agreement among four distinct codewords with a common center is exactly $h+1$. This also holds at any positive interleaving width. To bound the agreement, count the number $m_x$ of the four words matching the center at each point. Each of the six pairs of distinct words agrees at most once, since some row difference is a nonzero affine polynomial. The inequality $m_x\le1+\binom{m_x}{2}$ therefore gives $\sum m_x\le n+6$, so at least one of the four has agreement at most $h+1$.

For equality, choose four distinct evaluation points $a_0,a_1,a_2,a_3$, with cyclic indices. Use the four affine polynomials $P_i(X)=(a_i+a_{i+1})X-a_i a_{i+1}$. These secants are distinct because $X^2-P_i$ has exactly the root pair $\{a_i,a_{i+1}\}$. Give the center value $a_j^2$ at each of the four points. Partition the remaining $4(h-1)$ points into four sets of $h-1$, giving the center value $P_i(x)$ on set $i$. Every polynomial has at least $h+1$ agreements. Repeating the same word in each row gives the interleaved lower bound.

Thus at budget three the last good integer radius is $3h-2$ and the first failure is $3h-1$. Sponsor-rate instances include $(n,k)=(16,2)$ and $(32,2)$ at rates $1/8$ and $1/16$. In the prime field $p=(3\cdot2^{48}+69)2^{80}+1=1020847100762898806271677231708359360513$, the budget is $\lfloor p/2^{128}\rfloor=3$ and both smooth domains exist. The Proth witness is $5^{(p-1)/2}\equiv-1\pmod p$, with the odd cofactor below $2^{80}$. These two last-good/first-bad pairs are $(10,11)$ and $(22,23)$. This dimension-two construction does not settle the same budget at production length.

`GeometricWordLocator.lean` now kernel-checks the locator classification step for the geometric-sum center, including the degree bound and repeated-fibre factorization. `scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/GeometricWordLocator.lean` passed on Lean 4.35.0 and reported only `propext`, `Classical.choice`, and `Quot.sound` for `ProximityGap.GeometricWord.geometric_locator_shape`. The general cyclotomic moment-window argument has a written proof. The scalar dimension-two equivalence `ProximityGap.FourSecants.fourAt_iff` also passed the same focused check in [FourSecantListBoundary.lean](../../../ArkLib/Research/ProximityGap/Frontier/FourSecantListBoundary.lean) with those three axioms. The argument for arbitrary positive interleaving width is given above.

**Small-error extension of the two-line count.** The upper bound $2e+2$ in fact holds for every $0\le 2e\le n$ at $1\le k\le n/16$. If $3e<n-d$, any three selected agreement sets share more than $d$ coordinates. All points lie on one line of occupancy at most $e+1$. Otherwise $e\ge(n-d)/3>5n/16$. With $M=2e+3$ we have $M-2>5n/8$. The same large-core argument gives $L_{\max}\le4$ and $z\le n/4+2d$. The excess of each collinear triple over $d$ is at most $n/4+d<5n/16$. Consequently $W<d+1\le n/16$, whereas $W\ge n(M-4)/(8(M-1))>n/8-3/5>n/16$ for $n\ge16$. The lower construction begins at $2e=n-k$ when $n-k$ is even. For the production length this extends the exact budget window to $1{,}006{,}632{,}960\le B\le1{,}295{,}252{,}617$. Below $B=n$ the intersection-locator construction supplies the bad step. This is a written extension of the incidence proof above.

## 2026-11-21 · General rate range of the two-line argument

Here is a consequence of the two-line proof above for sequences of growing RS codes on arbitrary injective domains. Suppose the rate tends to $ρ>0$, the agreement fraction tends to $α<1$, and $α^3>ρ$ and $3α>1+3ρ$. For sufficiently large lengths the maximum number of bad scalars is at most $2e+2$, where $e=n-t$ and $t$ is the required number of agreements.

Choose a fixed integer $L$ with $2/L<3α-1-3ρ$. Any subfamily of at least $e+2$ selected scalars eventually contains $L$ points on a line. Otherwise, a uniform triple of distinct selected points is collinear with probability at most $(L-2)/(e)$ by uniqueness of the line through a pair. Its expected number of common agreements is then at most $k-1+n(L-2)/e$. The coordinatewise third-moment lower bound gives at least $(α^3-o(1))n$, a contradiction. Each of two such lines has at least $t-n/L$ common row agreements. Their cores meet in at most $k-1$ positions, and an outside point agrees on at most $k-1$ sites of each core. It therefore has at most $n-2t+2n/L+3(k-1)<t$ agreements. In a purported family of $2e+3$ points, first find one line and then find a second among its at least $e+2$ outsiders. Since each line has at most $e+1$ bad scalars, some point lies outside both. This proves the upper bound.

When $2e≥n-k$, $e+k+1≤n$, $k≥2$, and the field has at least $n+2\max(0,2e+2-n)$ elements, explicit received rows attain $2e+2$. If $2e+2≤n$, use the two overlapping cores already described. If $2e+2>n$, choose two disjoint cores of size $n-e-1$, prescribing row values $(0,0)$ and $(x,1)$ respectively at evaluation point $x$. For each of the $c=2e+2-n$ leftover points, choose two new distinct scalars $a,b$, with all $2c$ choices distinct and outside the negated domain. Solve $u+av=0$ and $u+bv=x+b$ for its two received entries. Now both decoded lines acquire each other's core positions with scalars $-x$ and the leftover positions with their assigned scalars. Core size at least $k$ forces the unique row polynomials on each core and makes its extra agreement nonjoint. This lower bound uses arbitrary injective evaluation points. For rate $1/8$, the asymptotic exact range includes every fixed error fraction strictly between $7/16$ and $1/2$ in fields of the displayed size. This paragraph is a mathematical proof; the production Lean modules have more specific finite hypotheses.

### Four rotation-related heads on 32 fibres cannot lower the rate-half ceiling

This test concerns four scalar polynomials of the form $f(s^jX^{n/32})$ with $j=0,1,2,3$, $s$ of order four, and $\deg f\le15$, lifted to two rows with the common direction $(X,1)$. At the predecessor a one-fresh construction requires four cores of size $z\ge(2n+1)/3$. Write $c$ for the number of coordinates in all four cores, $h$ for the number in none and $t_3$ for the number in exactly three. The common direction allows at most one scalar per nondead owned coordinate and four per hole. More than $n$ scalars requires $3h>c$. Counting core memberships then gives $t_3\ge4z-2n+2h-2c>4z-2n-4c/3$.

Write $f(Y)=\sum_{i=0}^3Y^iA_i(Y^4)$, with $\deg A_i\le3$. The 32 base coordinates form eight four-point orbits. On each orbit with a proper triple, Fourier inversion gives $A_1(t)=r A_2(t)=r^2 A_3(t)$, where $r$ is the unique exceptional point and $r^4=t$. On the $q$ orbits on which all four heads coincide, all three nonconstant Fourier coefficients vanish. Distinct heads force $q\le3$. Since each orbit covers $n/8$ positions, the count above requires at least $6,5,3,2$ proper-triple orbits for $q=0,1,2,3$ respectively.

For $q=0$ take six exceptional representatives $r_i$ and let $U(T)=\prod_i(T-r_i^4)$. Interpolation of the three cubics on six points gives six homogeneous equations on the nonzero weights $A_3(r_i^4)/U'(r_i^4)$. Their exponents in $r_i$ are $0,1,2,4,5,6$. The alternant is singular exactly when $e_3(r_1,\ldots,r_6)=0$, since the degree-six monic root polynomial has no cubic coefficient precisely in that case. For $q>0$, cancel the common factor of degree $q$ from all three $A_i$. The required proper triples outnumber the degree $2(3-q)$ of $A_1A_3-A_2^2$, so this polynomial vanishes identically. In lowest terms write $A_1/A_2=A/B$. The identity implies $(A_1,A_2,A_3)=V(A^2,AB,B^2)$ over the polynomial ring. For $q\ge2$ this makes the ratio constant, allowing at most one exceptional representative. For $q=1$ the ratio has numerator and denominator of degree at most one. Five exceptional representatives would be roots of the same nonzero polynomial $YB(Y^4)-A(Y^4)$, requiring both $e_2=e_3=0$ by its missing quadratic and cubic coefficients.

At the first production prime the six-point and five-point conditions both fail for every choice of distinct base orbits. Simultaneous rotation removes four equivalent choices and preserves the vanishing conditions. The exact probe checks $\binom86 4^5=28672$ and $\binom85 4^4=14336$ configurations. The result covers the stated pure rotational lift. A different four-head construction remains possible. [Probe](../../../scripts/probes/probe_rate_half_four_rotations.py)

**Lean verification of the all-fields counterexample (2026-11-21).** The focused Lean 4.35 build of `ArkLib.Research.ProximityGap.Frontier.ShawFlatnessSubfieldCounterexample` proved `ProximityPrize.not_shawFlatnessConjecture : ¬ ProximityPrize.ShawFlatnessConjecture`. Its axiom audit reports `[propext, Classical.choice, Quot.sound]`. Both moved workbench definitions were compared verbatim against revision `a15abf509`. The proof uses the whole multiplicative group of the prime subfield in a quadratic extension and rules out every absolute constant. The prime-field estimate and the field-generating dyadic construction above have separate scopes. The latter currently has the written proof and exact arithmetic probe.

### Rate-half MCA upper bound from four cubic heads on eight fibers

At the first rate-half prize prime, with n=2^30 and the actual MCA budget n, the construction in [rate-half-eight-fiber-ceiling.md](../../../docs/research/proximity-gap/rate-half-eight-fiber-ceiling.md) proves that 335,544,321 errors already permit 1,073,741,826 distinct bad scalars. The previous (n−1)/3 upper bound was 357,913,941 errors. The normalized first-bad upper bound is 5/16 + 1/n. This leaves the gap above the quarter-radius good bound open. The eight-fiber collision pattern comes from three cubics with different root sets, normalized at the same argument. The received pair uses two rows per head, one ordinary cancellation label and three labels on each off-line point. The proof handles the strict integer thresholds and exclusion of simultaneous decoding on each individual support. Exact finite-field and production-size count checks are in scripts/probes/probe_rate_half_eight_fibers.py. Lean has checked the two cubic identities, uniform parameter avoiding collisions, off-line evaluation, and count arithmetic in Frontier/FourHeadQuotient.lean; the full MCA construction currently has a written proof.

The generic cyclic reserved-fiber list lower bound in Frontier/ReservedFiberList.lean is also now kernel-checked with only propext, Classical.choice and Quot.sound. It gives the requested budget-two exact slice when combined with unique decoding and the published constants in scripts/probes/probe_quarter_coset_lists.py.

### The fractional-linear subgroup count is now kernel-checked

`ProximityGap.MobiusStepanov.production_mobius_intersection` proves the bound of $66,060,289$ used to construct the first-field rate-half witnesses. It counts the actual elements satisfying $x^{2^{30}}=1$ and $(\lambda(x-a)/(x-b))^{2^{30}}=1$ over every finite field of prime characteristic $p>2^{37}$, assuming $a\ne0$, $a\ne b$ and $\lambda\ne0$. The proof constructs the auxiliary polynomial by linear algebra, proves nonvanishing by sparse valuation blocks and counts its roots with multiplicities. All three printed theorems use only `propext`, `Classical.choice` and `Quot.sound`. Lean 4.35 built its `.olean`, and the source and axiom-output gates passed. The transfer from the numerical directions and analytic count to `mcaEvent` at the production radius remains a written proof. [Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/MobiusStepanov.lean) · [Construction](../../../docs/research/proximity-gap/rate-half-mobius-seams.md)

## 2026-11-21 · Punctured coset complements at the unique-decoding boundary

Four distinct rate-half polynomial heads cannot each agree with a shared scalar word outside a different quarter-coset and a common set of at most $n/4$ erased coordinates. This holds at both named primes. It rules out moving the four supports slightly away from a partition into quarter-cosets in this precise sense. A family of unrestricted error supports need not fit this pattern.

More generally, let $D$ have $n$ evaluation points, let $H$ be a nonconstant classifier polynomial of degree $m$, and let the labels $a_i$ include all its values on $D$. Let $S$ be the retained coordinates. Suppose every polynomial $P_i$ has degree below $k$ and agrees with the same word $w$ on $S$ away from its own fiber $H(x)=a_i$. If $k+m\le |S|$ and $k+2m\le n$, all heads are identical. To prove this, write $Q_i=(H-a_i)P_i$. At every retained point, $Q_i(x)=(H(x)-a_i)w(x)$, affine in the label. For any three indices the polynomial $(a_j-a_l)Q_i+(a_l-a_i)Q_j+(a_i-a_j)Q_l$ vanishes on $S$ and has degree below $k+m$, so it vanishes identically. At any original coordinate, take $a_l=H(x)$. The identity gives $(H-a_i)(H-a_j)(P_i-P_j)=0$ there. This polynomial has degree below $k+2m$, so it vanishes identically on degree grounds. Cancellation in the polynomial ring gives $P_i=P_j$.

For $n=4m$, $k=2m$, and $H=X^m$ on the cyclic subgroup, the uniform erasure limit $m$ is sharp. With $m+1$ erasures all outside the first fiber, just $k-1$ coordinates remain outside that fiber and the erased set. Set its head equal to the monic locator of those $k-1$ points and all other heads and the received word to zero. Distinct heads are then possible. This last example exhibits two different polynomials among the four heads.

Lean 4.35 checked the general equality theorem, its quarter-fiber specialization, and the sharpness construction when a complement has fewer than $k$ retained points. Each uses only `propext`, `Classical.choice`, and `Quot.sound`. An independent finite-field matrix check verified 5,370 puncturings through the inclusive bound, across four field/domain choices. In each case it also found a nonconstant family one erasure above the bound. [Lean theorems](../../../ArkLib/Research/ProximityGap/Frontier/PuncturedFiberAgreement.lean) · [Rank check](../../../scripts/probes/probe_four_coset_puncturing.py)

**Kernel check for two-core moment forcing.** Lean 4.35.0 compiled [the production forcing theorem](../../../ArkLib/Research/ProximityGap/Frontier/_TwoCoreMomentForcing.lean) against the pinned mathlib and the four actual in-tree cubic-incidence prerequisites. Its axiom report contains only propext, Classical.choice and Quot.sound, and the final target emitted no warnings. The theorem excludes every subfamily at the indicated agreement and cardinality thresholds whose lines all satisfy the relative occupancy bound. The geometric two-line assembly and its conversion to the MCA threshold have separate checks.

### A volume obstruction to simultaneous approximation at highly composite orders

This concerns a possible counterexample to uniform **prime-field** character-sum bounds at non-dyadic orders. Let $n=\prod_{\ell\le x}\ell$ be a primorial, $d=\varphi(n)$, and let $V\subseteq\mathbb R^n$ be the primitive Fourier subspace of the cyclic group of order $n$. Under the Chinese remainder isomorphism, arrays in $V$ have zero sum on every coordinate fiber in each prime direction. Values on the box with one entry deleted from each axis determine all other entries by the zero-sum conditions. Consequently $L=V\cap\mathbb Z^n$ has the integral tensor-product basis $\bigotimes_\ell(e_{i_\ell}-e_{\ell-1})$. Its Gram matrix is the tensor product of $I+J$ matrices. The prime-$\ell$ factor has determinant $\ell$, so
$$\log \operatorname{covol}(L)=\frac d2\sum_{\ell\le x}\frac{\log\ell}{\ell-1}.$$

For $p\equiv1\pmod n$ and an order-$n$ element $g$, each residue vector $(b g^i/p\bmod 1)_i$ lies in $V/L$. Indeed every fiber sum vanishes modulo one by the geometric-series identity in $\mathbb F_p$. Lift the values on the deleted-entry box to real representatives, then complete by zero sums. A nonzero $b$ with a lift of norm $\le c\sqrt n$ would give real character sum at least $(1-2\pi^2c^2)n$. But for every **fixed** $c>0$ the Haar measure of the image of a ball of that radius in $V/L$ is at most its Euclidean volume divided by $\operatorname{covol}(L)$. Stirling, $d/n\sim e^{-\gamma}/\log x$, and $\sum_{\ell\le x}\log\ell/(\ell-1)\sim\log x$ give an upper bound $\exp[-(e^{-\gamma}/2+o(1))n]$ on that measure. Pigeonholing translates of this ball cannot force an aligned frequency in the regime $\log p=o(n)$ needed for this linear-size counterexample. This distinguishes the real dimension $d=o(n)$ from the volume cost of controlling the periods. It leaves open alignments whose small coordinate representatives wrap across multiple translates of $V$. Dyadic prize orders have $d=n/2$ and fall outside this primorial calculation.

## 2026-11-21 · The named order-sixteen full-window obstruction is empty

The previously assumed predicate `V16PrimEmptyCharP p` now has a Lean proof for **every prime** $p$. More generally, for $Y$ a set of $(2m)$th roots in a field and $m$ nonzero in that field, if $y\in Y$ but $-y\notin Y$, some odd power sum with exponent $1,3,\ldots,2m-1$ is nonzero. Indeed,
$$
\sum_{r=0}^{m-1} y^{-2r}\sum_{x\in Y}x^{2r+1}
=\sum_{x\in Y}x\sum_{r=0}^{m-1}((x/y)^2)^r
=m y.
$$
Only $x=y$ contributes. Every other ratio squared is a nontrivial $m$th root. At $m=8$ this discharges the exact hypothesis of `q1_d16_prize_clean`. In characteristic two a nonempty antipodal-free set is impossible. The focused Lean 4.35 build checked the general theorem, the every-prime specialization and the original gate without its hypothesis. Their only axioms are `propext`, `Classical.choice` and `Quot.sound`. The prime-field Paley problem requires control with fewer available moments. [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/_wfLB2_Q1Direct_d16.lean)

## 2026-11-21 · Sharper prime-field upper bounds from all dyadic harmonics

At the two production primes, respectively, every nonzero frequency satisfies
$|\eta_b|<1055664013$ and $|\eta_b|<1055761643$. This improves the preceding determinant bounds by 3,893,306 and 3,872,281. The estimate still has linear dependence on subgroup size. The proof below is mathematical. The exact finite bounds were checked with `python3 -O scripts/probes/probe_paley_harmonic_determinant.py`.

Write $f(t)=1-\cos(2\pi t)$ and $\phi(t)=\operatorname{dist}(t,\mathbb Z)^2$. Set $h_j=2^{-j-1}$ and $a_j=2f(h_j)^2$. For all real $t$,
$$f(t)\ \ge\ \sum_{j\ge0} a_j\phi(2^jt).$$
The coefficients begin with $8,2,3-2\sqrt2$. The weights use the squared-distance certificate at many nonzero frequencies of the same subgroup.

**Proof of the harmonic inequality.** The identity $a_j=4f(h_j)-f(2h_j)$ gives $S_j:=\sum_{i\le j}4^ia_i=f(h_j)/h_j^2$. By symmetry it suffices to work on $[0,1/2]$. On the grid of step $h_0$, the term $a_0\phi(t)$ agrees with $f$ at both nodes. Assume the inequality on the grid of step $2h_j$. The previous sum $P_{j-1}=\sum_{i<j}a_i\phi(2^i t)$ is a quadratic with leading coefficient $S_{j-1}$ on each old cell. At its midpoint $z$ the new summand equals $a_j/4$. The new residual, minus the mean of the old endpoint residuals, equals
$$S_{j-1}h_j^2-a_j/4-\cos(2\pi z)f(h_j).$$
This expression vanishes at $z=h_j$ because the new sum agrees with $f$ there and at the two endpoints of the first cell. It is nonnegative at every other midpoint by monotonicity of cosine on $[0,\pi]$. Old nodes keep their values. Induction establishes the inequality on all dyadic grids. Each finite partial sum is below $f$ on a dense set since later terms are nonnegative. Continuity and then monotone passage to the series prove the claim.

**Optimality for nonnegative combinations of harmonic squared distances.** Suppose $c_m\ge0$ and $f(t)\ge\sum_{m\ge1}c_m\phi(mt)$ for all $t$. For $s=v_2(m)\le j$ the odd numerator of $m h_j$ gives $\phi(m h_j)\ge4^s h_j^2$. Therefore $T_j:=\sum_{s\le j}4^s\sum_{v_2(m)=s} c_m\le S_j$ for each $j$. For any $J$, multiply these inequalities by $4^{-j}-4^{-j-1}$ for $j<J$ and $4^{-J}$ for $j=J$, then add. This bounds $\sum_{v_2(m)\le J}c_m$ by $\sum_{j\le J}a_j$. The limit proves $\sum_m c_m\le\sum_j a_j$. The same argument bounds the objective with odd frequencies weighted by $(2p)^{-2/d}$ and even frequencies by $p^{-2/d}$, since $(2p)^{-2/d}\ge p^{-2/d}/4$ for $d\ge1$. The displayed dyadic series attains both objectives.

**Application.** The dimension-$d$ determinant argument above gives mean squared phase distances at least $p^{-2/d}/d$ on an ordinary coset, or $(2p)^{-2/d}/d$ after translation by half a turn. Every even dilation removes the half turn. Every dyadic multiplier stays nonzero modulo the odd prime $p$. For the two possible signs of the real period this yields the common ceiling
$$\frac{|\eta_b|}{n}\le1-\frac{8(2p)^{-2/d}+p^{-2/d}\sum_{j\ge1}a_j}{d}.$$
At $d=256$, terms $j=0,\ldots,8$ already save strictly more than $18077811$ and $17980181$, respectively. The probe encloses the cosine half angles and inverse 128th roots by rational arithmetic. The optimality concerns this class of harmonic test inequalities. The square-root-scale upper bound remains open.

For the earlier field-uniform choice $n\ge4\log_2(2p)$, the same proof upgrades its deficit $2/\log_2(2p)$ to $\bigl(\sum_{j\ge0}a_j\bigr)/(4\log_2(2p))$. Indeed $p^{-2/d}\ge(2p)^{-2/d}$, so the new deficit is at least $\sum a_j/8$ times the old one.

## 2026-11-21 · First-prime rate-half MCA ceiling of 19/64

At the first repository prime, length 1,073,741,824 and dimension 536,870,912, four pairs of Reed–Solomon polynomials give 1,073,741,826 distinct MCA-bad scalars at **318,767,104 errors**. The security budget is 1,073,741,824 scalars. The operational supremum therefore lies at or below **19/64**, improving the three-polynomial ceiling by 39,146,837 Hamming steps. The unique-decoding lower bound is 1/4 and the exact threshold remains open.

Write the length as $16s$. Four degree-seven polynomials on the quotient group of sixteenth roots of unity give twelve fibers on which three heads coincide, two fibers partitioned into pairs, and two fibers having three distinct values. Multiplying by a common vanishing polynomial of degree $s-2$ gives four exact joint agreement cores of size $45s/4-1$. A fresh coordinate for each assigned scalar brings the mixed agreement to $45s/4$ and prevents any joint explanation. Ordinary coordinates use the label $-x$. Each off-line coordinate supplies three new labels.

The full field-uniform proof and finite field-size condition are in the [sixteen-fiber proof](../../../docs/research/proximity-gap/rate-half-sixteen-fiber-ceiling.md). Running `python3 -O scripts/probes/probe_rate_half_sixteen_fibers.py` verifies all six pair coincidence sets in the integral cyclotomic ring, checks their specializations at the sponsor prime, and checks the literal production counts. Direct expansion verifies all 66, 130 and 258 witnesses at lengths 64, 128 and 256. The [eight-fiber predecessor](../../../docs/research/proximity-gap/rate-half-eight-fiber-ceiling.md) independently gives an upper bound of 335,544,321 errors.

## 2026-11-21 · A three-head ceiling at the second production prime

For the second repository prime, let $n=2^{30}=3r+1$, $r=357913941$, with the order-$n$ domain $H$. For every dimension $2≤k≤r$, the MCA error at $e=2r=715827882$ is at least $(2n+1)/p$. The security budget on this field is exactly $2n$. In particular the upper endpoint for the rate-sixteenth threshold improves from $119/128$ to $715827882/1073741824$. Together with the two-line lower bound already recorded above, the width of the new bracket is $68201574/1073741824$. This entry records the mathematical proof. Full kernel verification is being tracked separately.

Partition $H\setminus\{1\}$ into three sets $C_0,C_1,C_2$ of size $r$. Put the two received symbols at $x\in C_j$ equal to $(j^2x,j)$, and at $1$ put $(8,3)$. For $i\ne j$, the head pair $(i^2X,i)$ explains its entire core $C_i$. At $x\in C_j$ the fold also agrees with this head at scalar $-(i+j)x$. At $x=1$ the corresponding scalar is $(i^2-8)/(3-i)$. Each witness has $r+1=n-e$ agreements. A joint explanation on it must equal the head on its core, by the root bound on at least $k$ evaluations, and its second row disagrees at the extra site. Each listed scalar is therefore bad.

The ordinary labels occupy the three cosets with representatives $-1,-2,-3$. In each coset the unordered head pair is fixed by its sum, and the site fixes which of the two heads was the received one. Every label listed in that coset is consequently distinct. Raising the three representatives and three exceptional labels to the $n$-th power modulo the second prime gives six distinct residues. Thus the three exceptional labels are distinct and outside the ordinary cosets. The construction supplies $6r+3=2147483649$ distinct bad scalars. The same construction applies to rates one eighth and one quarter on this field.

**Lean verification of all 16 quotient classes.** Lean 4.35.0 compiled [RateHalfSixteenFiberClasses.lean](../../../ArkLib/Research/ProximityGap/Frontier/RateHalfSixteenFiberClasses.lean) to an olean using the existing certified first-prime modulus and generator. Its three theorems certify the sixteenth root, both polynomial scale factors, and every equality and inequality between the four heads on all 16 fibers. All three axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The full production MCA argument is in the written proof.

The three-head fractional-linear geometry has now been checked on the actual first field and canonical generator. `available_card` lower-bounds the surviving subset of that specific cyclic group by 677,380,063. `ordinary_separation` and `available_props` give its collision and finite-value properties. `exists_private_coordinates` supplies the actual injection of all 536,870,910 private positions. The six exceptional ratios, their distinctness, both cubic polynomial relations, and the degree bound were kernel-checked as well. The printed declarations use only `propext`, `Classical.choice`, and `Quot.sound`. These verify the earlier three-head geometry. The four-head construction gives the stronger rate-half ceiling. [General finite-set proof](../../../ArkLib/Research/ProximityGap/Frontier/MobiusSeamCoordinateSupply.lean) · [First-field specialization](../../../ArkLib/Research/ProximityGap/Frontier/RateHalfMobiusProduction.lean)

**Fourier and upper-bound verification update.** The abelian-cover module now also proves the shifted discrete Fourier identity, Parseval, the weighted Cayley moment and the Fourier mass cap over every cyclic modulus. All thirteen axiom reports use only the three standard axioms. The determinant argument has a focused [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/DyadicPeriodCeiling.lean) verifying divisibility by one power of the modulus per proportional column, the chord inequality, and both integer comparisons. Its four axiom reports are similarly clean. The cyclotomic multiplication identification and its application to the production subgroup in the upper bound remain written proofs.

## 2026-11-21 · The one-line regime before the rate-sixteenth packing jump

Let $n\ge36$, $1\le k\le n/16$, $d=k-1$, $t=n-e$, and $S=n-2e-d$. For any injective Reed–Solomon evaluation domain over a finite field, **the exact worst-case number of bad scalars is $e+1$ whenever $S\ge3$**. This counts distinct bad scalars; the selected polynomials need not depend affinely on the scalar throughout the unique-decoding ball.

Suppose a family has $M=e+2$ points. If $3e<n-d$, every triple shares more than $d$ agreements, so all the points lie on one line, which holds at most $e+1$. Otherwise $e>5n/16$. A core of size $z$ with $2z>2n-3t+4d$ forces all points outside its line to be collinear, by the fresh-coordinate triple argument above. If no such core exists, then $z\le n/4+2d$, and five on-line points cannot fit because $5t-4z>n$. The proportion of collinear triples is at most $2/(M-2)=2/e$, and their excess over $d$ is at most $n/4+d<5n/16$. Thus the mean triple weight $W$ is less than $d+2\le n/16+1$. At average incidence at least $M/2$, the same third-moment lower bound gives $W\ge n(M-4)/(8(M-1))>n/8-6/5$. These bounds contradict one another for $n\ge36$; a two-line cover is forced.

Every line has an outside point, since $M>e+1$. Its outside point has at most $d$ core agreements and at most $n-z$ others. Therefore $z\le e+d$ and $t-z\ge S$. The line packing $L(t-z)+z\le n$ gives $(L-1)S\le e$. Under $S\ge3$ the two lines together hold at most $2+2\lfloor e/3\rfloor\le e+1$ for $e\ge1$. For $e=0$ all points are already on the first line. To attain the bound, prescribe $(0,0)$ on a core of $t-1\ge k$ points and $(-x,1)$ at every remaining evaluation point $x$. Each remaining point gives its own bad scalar $\gamma=x$ with the core plus that point as a witness.

At $n=2^{30}$ and $k=2^{26}$ the slack $S$ is odd. The exact count is $e+1$ through $e=503316479$, then jumps to $2e+2$ at $e_0=503316480$. Combining the counts gives the following first bad error, hence its quotient by $n$ as the supremum, on the smooth domain for security budget $B=\lfloor p/2^{128}\rfloor$: it is $B$ for $0\le B<e_0$, $e_0$ for $e_0\le B\le2e_0+1$, and $\lfloor B/2\rfloor$ for $2e_0+2\le B\le1295252617$. Each interval uses an explicit bad witness at the stated step and monotonicity below it.

The condition $S\ge3$ matters for general lengths. In $\mathbb F_{67}$ take $n=65$, $k=4$, $e=30$, $D=\{0,\pm1,\ldots,\pm32\}$. Prescribe $(0,0)$ on $\{0,\pm1,\ldots,\pm16\}$ and $(X^3,X)$ on $\{0,\pm17,\ldots,\pm32\}$. At $\gamma=-j^2$, the opposite core of 33 positions and the pair $\pm j$ supply 35 agreements, with no joint explanation. All 32 scalars are distinct. Here $S=2$ and the count exceeds $e+1=31$. The same two-line upper bound gives $2+2\lfloor30/2\rfloor=32$, so the example is sharp.

For any fixed rate bound $\rho<\sqrt5-2$, the argument gives the same one-line result at all sufficiently large $n$ with $k\le\rho n$ and $S\ge3$. To see the uniform margin, put $r=d/n$ and $\alpha=t/n\ge(1+r)/2$. The function $((1+r)/2)^3-r$ is positive on the compact interval $[0,\rho]$, since $(1+r)^3-8r=(r-1)(r^2+4r-1)$. If $3e\ge n-d$, then $M$ is proportional to $n$. In the absence of a large core, $t-z\ge 5t/2-n-2d\ge n(1-3r)/4$, so each line holds only a bounded number of points. The mean triple weight is at most $d+O_\rho(1)$, whereas its incidence lower bound is at least $\alpha^3 n-O_\rho(1)$. This forces two lines, and the preceding occupancy argument applies. The proof at higher fixed rates stops at the cubic comparison.

**Kernel verification.** Lean 4.35.0 checked [the one-line production upper bound](../../../ArkLib/Research/ProximityGap/Frontier/_TwoLinePreUnique.lean) directly on the repository's bad-scalar rich families using actual secant and incidence modules. Its axiom report is exactly propext, Classical.choice and Quot.sound. The 64-point argument in the formal proof substitutes a fixed subfamily for the asymptotic moment estimate. It uses the supplied bounds on the length, dimension, integer threshold and slack.

**Verified shortening endpoints.** The pinned Lean 4.35.0 kernel checked the locator transfer, the shortening upper bound, the overlap error identity, the full shortening-window threshold, and the explicit third-prime threshold. The printed axiom sets for these endpoints are exactly `[propext, Classical.choice, Quot.sound]`. For the third prime the first bad error count is 550731776 and the supremum is 16807/32768. The independent cubic incidence lemma and its full polynomial-family application have also passed the same kernel and axiom check. The three-coset and exceptional-label computations for the second prime have passed the kernel separately.

## 2026-11-21 · Exact classification of single-moment exceptions at order sixteen

For a **prime** $p\equiv1\pmod{16}$, there exists $x\in\mathbb F_p$ with $x^8=-1$ and a nonzero signed word $a\in\{-1,0,1\}^8$ with $\sum_{i=0}^7a_i x^i=0$ exactly for
$$
p\in\{17,97,113,193,241,337,353,401,433,577,881\}.
$$
Here $x$ has order sixteen, and the word selects at most one element from each pair $\{x^i,-x^i\}$. This proves the former scan-based single-moment threshold in the signed coordinates. The separate full-window theorem above concerns *all eight* odd moments.

Write $A(X)=E(X^2)+X O(X^2)$. Multiplication by $A(-X)$ eliminates $X$, giving $E(Y)^2-YO(Y)^2$ modulo $Y^4+1$. Repeating the norm descent gives an integer $N(a)$ divisible by $p$ whenever $A(x)=0$. A kernel-checked finite calculation shows that every nonzero signed word has norm dividing $19578399097634641832363784947218309144704$. Its split prime divisors are exactly the displayed eleven; Lean checks an explicit witness at each. The independent Python probe computes 41 distinct norm values for the 6560 words, with maximum 2401, and enumerates all witness subsets. The resulting Lean biconditional compiled with only the three standard axioms. This classification uses eight antipodal pairs and makes no assertion at order $2^{30}$. [Lean biconditional](../../../ArkLib/Research/ProximityGap/Frontier/OrderSixteenEntryPrimes.lean) · [Independent exact probe](../../../scripts/probes/probe_order16_single_moment.py)

## 2026-11-21 · Complete kernel-checked rate-sixteenth threshold curve

At length $n=2^{30}$ and dimension $k=2^{26}$, let $B=⌊p/2^{128}⌋$. For every prime $p$ and every element of exact order $n$, whenever $1≤B≤1295252617$ the first bad Hamming error count is
$$ e_* = \min(B,\max(503316480,\lfloor B/2\rfloor)). $$
The last good error count is $e_*-1$. All real radii below $e_*/n$ are good, and the endpoint is bad. The rate-sixteenth threshold here is the supremum. [Threshold theorem](../../../ArkLib/Research/ProximityGap/Frontier/_TwoLineSpikeThreshold.lean)

At integer error counts from $0$ through $503316479$ the worst-case MCA error is exactly $(e+1)/p$. From $503316480$ through $536870911$ it is $(2e+2)/p$. The same expression holds through $647626307$ when the overlap construction has enough distinct field elements. The powers-of-two and smooth-domain hypotheses, actual scalar budget and closed witness-set inequality are present in the kernel-checked endpoint. [Upper band](../../../ArkLib/Research/ProximityGap/Frontier/_TwoCorePackingThreshold.lean)

For the second repository prime the now kernel-checked bracket at rate one sixteenth is $647626308/1073741824≤δ^*≤715827882/1073741824$. The lower and upper endpoints are proved for the same prime and generator; the lower threshold formula above stops before this prime's budget $2n$. [Second-prime bracket](../../../ArkLib/Research/ProximityGap/Frontier/_ThreeCoreSecondPrimeBracket.lean)

Lean 4.35.0 checked the exact curve, exact error theorems, three-head construction and both ends of the second-prime bracket with the actual repository imports. Every listed endpoint reports precisely `propext`, `Classical.choice`, and `Quot.sound`. The combined source honesty scan for all fourteen proof modules passed. Locked-build and repository-validation results are tracked separately.

### Four rate-half list candidates at seven twenty-fourths of the production length

At the budget-three prime above, write $n=8s$, $k=4s$, and take a generator of $\mu_n$. Four distinct scalar codewords can have at most $3s-\lfloor2(s-1)/3\rfloor$ errors each, relative to the same received word. At $n=2^{30}$ this gives a first-bad upper bound of **313,174,700** for budget three. The construction also works over any field with an element of order $8s$.

For the base octagon let $u$ be primitive of order eight and label its points $u^j$ by $j$. The center has value $1$ at exponent $0$, value $u^2(1+u)/(1+u^2)$ at exponent $1$, and is zero elsewhere. The zero polynomial has errors $T=\{0,1\}$. The other three cubics are the following products, each divided by its value at $X=1$:
$$
(X+1)(X+u)(X+u^2),\qquad
(X+1)(X^2+u^2),\qquad
(X^2+1)(X+u^3).
$$
They all agree with the center at $1$ and $u$. For the third cubic the equality at $u$ is $u(1+u^2)^3=2u^2(1+u)(1+u^3)$, where both sides reduce to $2u^3-2u$ by $u^4=-1$. Their respective error sets are $\{2,3,7\}$, $\{2,5,6\}$ and $\{3,4,5\}$. Substitute $X^s$ in the heads and compose the center with the same map. Each octagon point now lifts to a fiber of size $s$. Choose $s-1$ points split as evenly as possible across the three fibers over exponents $2,3,5$ and multiply all heads and the center by their common vanisher. Degrees are at most $3s+s-1=k-1$. Each nonzero head has errors on two of the three selected fibers, so its error count decreases by at least $(s-1)-\lceil(s-1)/3\rceil=\lfloor2(s-1)/3\rfloor$. The zero head retains $2s$ errors. The distinct cubics remain distinct codewords by degree and injectivity of evaluation.

**Exact small test for a nearest candidate.** At $n=4h$, $k=2h$, suppose a candidate is at distance $h$. Subtract it from the center and let $T$ be the center's support. Each other candidate within distance $h+1$ has exactly $h+1$ errors on a set $E$ disjoint from $T$, by minimum distance $2h+1$. It is a scalar multiple of $\prod_{x\notin T\cup E}(X-x)$, of degree $2h-1$. Its restriction to $T$ is proportional to the vector with entries $(X^n-1)'(x)/(L_T'(x)L_E(x))$, with $L$ denoting a monic vanisher. Thus multiple candidates coexist precisely when their projective locator evaluations $(L_E(x))_{x\in T}$ agree. Over the budget-three prime on $\mu_{16}$, all 72 dihedral classes of four-point $T$ yield maximum class size one (64 classes) or two (8 classes). This excludes a list of four at five errors with a candidate within four. The same exhaustive check on $\mu_8$ yields a class of at least three and directly verifies the octagon witness used in the lift. [Exact probe](../../../scripts/probes/probe_rate_half_nearest_four.py)

## 2026-11-21 · Finite obstructions to an all-rate pre-unique bound

The exact low-rate bound of $e+1$ bad scalars at slack $S=n-2e-(k-1)\ge3$ fails for unrestricted rates and lengths. In $\mathbb F_{31}$, let $D=\{0\}\cup\mu_{15}$, $n=16$, $k=8$, and $e=3$. Use received rows $X^{13},X^{10}$. For every $\gamma\in\mu_5$, the quotient
$$
(X^{16}-X)/(X^3-\gamma)=X^{13}+\gamma X^{10}+\gamma^2 X^7+\gamma^3 X^4+\gamma^4 X
$$
vanishes at exactly the 13 points of $D$ outside the three-point fiber $X^3=\gamma$. Negating its last three terms gives the folded codeword on those 13 positions. The second row has degree 10, so it agrees with any degree-below-8 polynomial on at most 10 positions in the entire domain. All five scalars are MCA-bad, with $e+1=4$ and $S=3$.

A dyadic subgroup also admits a finite obstruction. In $\mathbb F_{97}$, take $D=\mu_{32}$, $k=22$, and $e=4$. Here $(X^{32}-1)/(X^4-\gamma)$ begins with $X^{28}+\gamma X^{24}$, and its remaining terms have degree at most 20. Each $\gamma\in\mu_8$ gives a folded agreement on 28 positions. No degree-below-22 polynomial can match $X^{24}$ on 28 positions. This gives eight bad scalars at $S=3$ and $e+1=5$. Both examples have fixed finite length. The [finite-field certificate](../../../scripts/probes/probe_preunique_fiber_obstruction.py) verifies every fiber and degree inequality with `python3 -O scripts/probes/probe_preunique_fiber_obstruction.py`.

## Two exact grand list-decoding instances inside the Johnson-to-capacity interval

At tolerance 2^-128, the [256,32] RS code on the order-256 subgroup of the BLS12-381 scalar field has last good integer radius **222** and first bad radius **223**. The supremum for real closed-ball radii is 223/256 and fails at the endpoint. The [128,32] code on the order-128 subgroup of F_257^× inside F_(257^27) has last good radius **93** and first bad radius **94**, hence supremum 47/64. Both hold for every positive interleaving width. [Proof, exact counts, and prior work](../../../docs/research/proximity-gap/prescribed-product-list-thresholds.md)

The upper bound packs disjoint k-subsets of the joint agreement sets. The lower groups t-subsets by their product in the evaluation subgroup and t−k−1 high coefficients of the locator in the field of definition of the domain. Choosing a locator P in the largest class gives center P(x)/x and candidate (P−L_T)/X with agreement set exactly T. The t=k+1 case is Al Kindi's prescribed-product count. Using the field of definition on the second instance reduces the denominator to 128·257. The generic lower, interleaved upper, field extension transfer and BLS prime/order certificate all compiled with standard kernel axioms. The exact integer comparisons and small reconstructions pass scripts/probes/probe_prescribed_product_list_thresholds.py.

## 2026-11-21 · A four-head and five-head obstruction at the second prime

At the second production prime let $n=2^{30}=3r+1$, $k=2^{26}$ and $d=k-1$. At every integer error count $e\le 2r-1$, a collection of bad scalars covered by affine decoded heads whose joint agreement cores all have size greater than $(n+10d)/5$ has at most $2n$ elements. In particular every construction with a core of $n-e-1$ and one fresh agreement for each assigned label obeys the budget up to that step. The existing three-head construction first exceeds it at $e=2r$. A head covers a scalar $\gamma$ here if $A_i+\gamma B_i$ is the folded polynomial on a bad witness for that scalar. The statement also permits multiple fresh coordinates whenever the chosen heads meet the core cutoff.

Write each distinct head as a pair of degree-at-most-$d$ polynomials $(A_i,B_i)$, and its core as the coordinates at which the received pair equals its evaluated pair. Two different heads have at most $d$ common core sites by the polynomial root bound. For five heads their summed core sizes are therefore at most $n+10d$, since at each site $m\le1+\binom m2$ for the number $m$ of matching heads. There can be at most four heads above the cutoff.

For four heads that are not all on one affine line over the rational function field $F(X)$, at most one of their four triple determinants vanishes identically. Each nonzero determinant has degree at most $2d$. If $h\ge2$ members of a triple agree with the received pair at a site $x$, subtract one of their rows from the others in the determinant with rows $(1,A_i,B_i)$. This shows that the order of vanishing there is at least $h-1$. For an identically zero determinant, charge the three pairwise core intersections of that triple instead. At each site this charges $\binom h2\ge h-1$ for $h\ge2$, and it costs at most $3d$ in total. Summed over the four triples, the total available charge is at most $9d$. A site matching $m=2,3,4$ of the four heads receives at least $2,5,8$ units, respectively. Thus $2(\sum_i |C_i|-n)\le9d$. At the stated production dimension $4(n+10d)/5>n+9d/2$, so four heads above the cutoff must all lie on one affine line over $F(X)$.

Identically vanishing triple determinants also vanish after evaluation at each domain site. On the union $U$ of the four cores, the received pair coincides with one evaluated head. The other distinct evaluated pairs give at most one finite scalar where a genuine mismatch can give a fresh agreement, by collinearity in $F^2$. Outside $U$ there are at most four such scalars per site. Assign one fresh agreement to each bad scalar. The number of distinct labels is at most $4n-3|U|$, with $|U|\ge\sum_i|C_i|-6d>4(n+10d)/5-6d>2n/3$. This is below $2n$. For up to three heads the usual line occupancy gives at most $3(e+1)\le6r=2n-2$. The numerical comparisons use the stated production dimension.

Consequently a budget violation at $e\le2r-1$ would require a bad scalar outside the union of *all* decoded heads with core size above this cutoff. For a witnessing head assigned to such a scalar, at least $n-e-\lfloor(n+10d)/5\rfloor$ distinct fresh coordinates would be needed. The argument supplies no bound on the total contribution of these smaller cores.

**Closed-ball endpoint and interleaving.** The final file also proves `rateSixteenth_good_iff`: for every real nonnegative radius, the MCA error is at most the budget exactly when the radius is strictly less than the displayed threshold. The same equivalence and supremum hold for every positive interleaving width by the checked affine-line interleaving theorem. The three new operational statements pass the pinned kernel and standard-axiom audit. ABF26 Definition 4.3 uses the same witness subset for folded agreement and failure of joint agreement, as in this proof. [MCA and interleaving definitions](https://eprint.iacr.org/2026/680) · [Jo's interleaving theorem](https://eprint.iacr.org/2026/891)


**The [128,32] subfield instance now has a complete kernel proof.** Lean 4.35.0 compiled [SubfieldQuarterListThreshold.lean](../../../ArkLib/Research/ProximityGap/Frontier/SubfieldQuarterListThreshold.lean) without warnings. The module certifies the order of 9 in the prime subfield, the smooth domain in the degree-27 extension, the integer budget, the strict real-radius equivalence for every positive interleaving width, and the canonical `grandListDecodingChallengeRs` conclusion at rate one quarter. All three printed axioms reports contain only `propext`, `Classical.choice` and `Quot.sound`.

**Sharpness in the octagon lift with a fixed base word.** Suppose four base cubics each have at most three errors relative to a fixed word on the octagon. At most one has two errors because the minimum distance is five. If one has two, the other three have three each, all disjoint from those two. These three error sets have no point in common, since three size-three sets on the remaining six positions with pairwise intersections at most one would need at least seven positions if a point belonged to all three. Multiplying by a vanisher with $s-1$ roots can therefore remove at most $2(s-1)$ errors in total across the three lifted heads. If all four have three errors, at most one base coordinate belongs to three error sets, since any two triples of indices share a pair. A point common to all four would require nine distinct positions. Give the head absent from a triple weight two and the other three weight one. At every point the total weight of the error heads is at most three. If there is no triple, use unit weights and a cap of two. The weighted average reduction per head is at most $3(s-1)/5$ in the triple case and $(s-1)/2$ otherwise. A base head with at least four errors still has at least $3s+1$ after this operation. Thus the displayed $3s-\lfloor2(s-1)/3\rfloor$ is optimal among these octagon lifts using a fixed base word and at most $s-1$ common roots.

### Four heads at the unique-radius successor force a cross-ratio of degree one or two

On any injective evaluation domain of size $n=4h$, let four distinct polynomials of degree below $k=2h$ each agree with a common word in at least $3h-1$ coordinates. Their rational cross-ratio
$$
R=\frac{(P_0-P_1)(P_2-P_3)}{(P_0-P_2)(P_1-P_3)}
$$
has degree one or two. Indeed, at a point with $m$ matching heads every complementary product has a zero of multiplicity at least $\max(0,m-2)$, so the polynomial gcd of numerator and denominator has degree at least $\sum_x m_x-2n\ge n-4$. The two raw products have degree at most $2(k-1)=n-2$. Cancelling their gcd proves the upper bound.

If $R$ is a constant, it is neither zero nor one since all four polynomials are distinct and the difference of the two displayed products is, up to sign, the third complementary product. At any evaluation point, a coincidence of two polynomial values forces a coincidence of at least three, by substituting in the cross-multiplication identity. Let $C,T,U$ count points where all four coincide, exactly three coincide, or all four differ. The six pair differences give $6C+3T\le 6(k-1)=3n-6$, whence $U\ge C+2$. The four candidates require at least $3n-4$ total agreements, while the three coordinate types give at most $4C+3T+U=3n+C-2U$. Hence $C=0$, $U=2$ and $T=n-2$. Every pair of heads then coincides in exactly $2h-1$ coordinates, by equality in the root bound. Writing $t_i$ for the number of triple points missing head $i$, the six pairwise sums of distinct $t_i$ all equal $2h-1$. This forces the four $t_i$ to agree, contradicting $T=n-2\equiv2\pmod 4$. This excludes every constant-cross-ratio family at the boundary without restrictions on the interpolant or the error supports.

## 2026-11-21 · Kernel verification of the length-2³⁰ exact budget-two list threshold

For the prime `680564733906249808969588989158290882561`, the rate-half code on the subgroup of order 1,073,741,824 has a safe list bound at every real radius strictly below **268435457/1073741824**, for every nonempty finite interleaving width. The actual unrounded bound is $2^{-128}|F|$. Its integer part is two. The safe closed grid ball at 268,435,456 errors has at most one scalar codeword, and a single ball at 268,435,457 errors contains three explicit codewords from the reserved-fiber construction. The latter radius is the supremum of the safe real radii in the unit interval and itself violates the bound.

[QuarterBudgetTwoThreshold.lean](../../../ArkLib/Research/ProximityGap/Frontier/QuarterBudgetTwoThreshold.lean) proves the primality certificate, exact generator order and `ReedSolomon.Smooth` instance. Its `list_threshold_unrounded`, `safeRadius_supremum` and `grandListDecodingChallengeRs_rateHalf` use the canonical list and challenge definitions. A focused Lean 4.35.0 kernel compilation produced an olean. All eight axiom audits reported exactly `propext`, `Classical.choice` and `Quot.sound`. The forbidden-token scan, iteration-output check and optimized Python probe `scripts/probes/probe_quarter_coset_lists.py` passed. This field and rate are the scope of the concrete result.

## 2026-11-21 · Sixth-moment orbit classification and exact Wick budget

Let $H$ be a multiplicative subgroup of dyadic size $n$ in an odd prime field, closed under negation. Assume that every equality of pair sums in $H$ either permutes the pair or has both sums zero. Also assume that $3a=b+c+d$ forces $a=b=c=d$, and that $2(a+b)=c+d$ forces $a+b=0$, for entries in $H$.

Any zero-sum sextuple containing an opposite pair splits into three opposite pairs by the pair-sum hypothesis. In a non-pairable sextuple a triple repetition contradicts the $3a$ hypothesis applied to the negatives of the other three entries. Two distinct repetitions contradict the $2(a+b)$ hypothesis. Thus its unordered multiset either has five antipodal classes and one double, with 360 orderings, or six antipodal classes with 720 orderings. Dyadic scaling acts freely on each such multiset. Indeed, any nonidentity dyadic-order multiplier has a power equal to $-1$, which cannot preserve the nonempty antipode-free support.

Write $A_j$ for the number of scaling orbits of non-pairable unordered zero sums with $j$ antipodal classes. Put $k=n/2$. Pairable sextuples contribute $20k+180k(k-1)+720\binom{k}{3}$ orderings, according as their three pairs occupy one, two or three antipodal classes. Since $H=-H$, negating the last three entries identifies the six-term zero sums with the ordered sextuples counted by the third additive energy. Under the displayed hypotheses this gives
$$
E_3=15n^3-45n^2+40n+360n(A_5+2A_6).
$$
At $n=2^{30}$ the pairable contribution is 18,569,100,537,399,236,459,128,422,400. For each of the two named primes the DC-subtracted sixth-moment bound $pE_3-n^6\le 15pn^3$ is equivalent to $A_5+2A_6\le134217727$.

The pinned Lean kernel checked [the multiset classification, permutation counts, orbit sizes and exact prime-specific budget arithmetic](../../../ArkLib/Research/ProximityGap/Frontier/SixthMomentAntipodalShape.lean). All eight printed theorem axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The passage from the pairable-pattern enumeration to the displayed energy identity is the counting proof above. This entry leaves the two restricted four-term hypotheses at the production primes to the separate field scans. The five- and six-class orbit budget remains to be proved.

## 2026-11-21 · Prior bounds and the last uniquely decodable error

In BCHKS25 Theorem 1.3, the numerator in the relative minimum distance is $D=n-d$, where $d=k-1$ is the **maximum polynomial degree** and $k$ is our dimension. Their own discussion after Theorem 1.5 distinguishes this convention from the dimension rate. For $D/3\le e\le D/2-1$ and $S=D-2e$, the number of close scalars needed to invoke Theorem 1.3 is $A=n/e+n/S$. If $A\le e+2$, taking at least $e+2$ close scalars forces joint distance in coordinates at most $e(1+1/(e+1))<e+1$. Integrality gives at most $e$ joint errors. ABF26 Lemma 4.6 identifies the worst-case CA and witness-set MCA errors in this range. For $e\le D/3$, its Theorem 4.8 gives the same upper bound directly. The elementary matching singleton construction is explicit in BCHKS25 Remark 2.5, with $a=e+1$ groups of size one. [BCHKS25, Theorem 1.3 and Remark 2.5](https://www.math.toronto.edu/swastik/rs-proximity-gaps-2025.pdf) · [ABF26, §4.1–4.2](https://eprint.iacr.org/2026/680)

At $n=2^{30}$, the following are exact integer ceilings of $A$ at $S=3$. For $S=5$ the corresponding ceilings are 214,748,369, 214,748,368, 214,748,368 and 214,748,367, respectively, each below $e+2$. For $S\ge7$ in the theorem's range, $n/e\le6$ and $n/S\le n/7$, whereas $e\ge n/6$. This covers all intervening odd slacks. The theorem requires $S\ge2$, excluding $S=1$ at every rate.

| Rate | $e$ at $S=3$ | $\lceil A\rceil$ | $e+2$ | Theorem 1.3 gives the sharp cap |
| --- | ---: | ---: | ---: | --- |
| $1/2$ | 268,435,455 | 357,913,946 | 268,435,457 | No |
| $1/4$ | 402,653,183 | 357,913,945 | 402,653,185 | Yes |
| $1/8$ | 469,762,047 | 357,913,944 | 469,762,049 | Yes |
| $1/16$ | 503,316,479 | 357,913,944 | 503,316,481 | Yes |

Thus the independent Lean incidence proof of the rate-sixteenth $e+1$ branch re-establishes a consequence of BCHKS25 on the stated production parameters. The combined result determines the actual jump to $2e+2$ at $S=1$, the last integer radius strictly below half the minimum distance, the exact count beyond it on the proved interval, and the resulting first-bad security-budget curve. The single-line lower construction has a published antecedent. ABF26 Definition 4.3 uses the same witness set for folded agreement and failure of joint agreement as the Lean event. Its Theorem 4.7, attributed to Jo, extends the MCA result to every positive interleaving width. The interleaved list-size challenge is separate. [Jo, interleaving stability](https://eprint.iacr.org/2026/891) · [Prize statements](https://proximityprize.org/)

## 2026-11-21 · Two exact smooth BLS12-381 list thresholds, kernel checked

On the subgroup of order 256 of the BLS12-381 scalar field, the last safe and first unsafe error counts are **222 and 223 at dimension 32**, and **240 and 241 at dimension 16**. These determine the rate-one-eighth and rate-one-sixteenth entries of the official smooth-domain challenge for every positive interleaving width. At real closed-ball radius $\delta$, the original unrounded list inequality holds exactly for $\delta<223/256$ and $\delta<241/256$, respectively.

At dimension 32 the 34-agreement upper bound is $\binom{256}{32}/\binom{34}{32}=103822805756204557481443916015906283000$, below the integer security budget $154095187621958656428822154526901524485$. At 33 agreements grouping subsets by product puts at least $1544364235623542792536478250736605959625$ words into one ball. At dimension 16, $\binom{256}{16}=10078751602022313874633200$ suffices for all lists at 16 agreements. A minimum-weight nonzero word generates a full field's worth of distinct codewords at 15 agreements. The general [field-sized list theorem](../../../ArkLib/Research/ProximityGap/Frontier/FieldListAtMinimumDistance.lean) proves this minimum-distance lower bound for every finite-field linear code with positive minimum distance.

[BlsScalarListThreshold.lean](../../../ArkLib/Research/ProximityGap/Frontier/BlsScalarListThreshold.lean) certifies the subgroup, its cardinality, and smoothness, and supplies both exact adjacent-grid answers and their canonical challenge statements. Focused Lean 4.35.0 compilation succeeded. Each of the four BLS threshold and challenge audits and the general field-sized list theorem produced only `propext`, `Classical.choice`, and `Quot.sound`. The forbidden-token and iteration-output checks passed. The [finite arithmetic probe](../../../scripts/probes/probe_prescribed_product_list_thresholds.py) independently reproduces the dimension-32 bounds.

## 2026-11-21 · Four exact grand list-decoding thresholds on one smooth domain

Take the 243-bit field $K=\mathbb F_{641^{26}}$ and the evaluation domain $H=\mu_{128}(K)$. The prime-subfield element $21$ has order 128, so this smooth domain has exactly 128 coordinates. At security $2^{-128}$ the integer list budget is $B=\lfloor 641^{26}/2^{128}\rfloor=27955632488535336577577692993784094$. For **every positive interleaving width and every real radius**, the worst closed-ball list size is at most $2^{-128}|K|$ exactly when the radius lies strictly below the corresponding first bad radius.

| Prize rate | Dimension | Last good error count | First bad radius |
|---|---:|---:|---:|
| $1/2$ | 64 | 62 | $63/128$ |
| $1/4$ | 32 | 96 | $97/128$ |
| $1/8$ | 16 | 112 | $113/128$ |
| $1/16$ | 8 | 120 | $121/128$ |

At half rate, any candidate agreeing in 66 positions consumes at least $\binom{66}{64}$ distinct 64-subsets, giving the upper bound $\lfloor\binom{128}{64}/\binom{66}{64}\rfloor<B$. At 65 agreements the monic locator construction partitions the 65-subsets by their product in $H$. One product class gives at least $\binom{128}{65}/128>B$ distinct codewords at the same center. Thus $63/128$ lies strictly between the Johnson radius and capacity. For each smaller dimension $k$, agreement on at least $k$ positions gives the upper bound $\binom{128}{k}\le B$. At $k-1$ agreements the zero-centered ball contains the distinct scalar multiples of a minimum-weight word, so it exceeds budget. Their three boundaries coincide with the sponsor’s capacity, $(n-k+1)/n$.

The pinned Lean 4.35.0 kernel checked the complete four-rate canonical proposition, the real-radius biconditional and a separate importing client. Their axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. This instance concerns the fixed alphabet and length above. The production-length prime-field Paley bound remains open. [Four-rate proof](../../../ArkLib/Research/ProximityGap/Frontier/FourRateList641.lean) · [Field-independent interleaved packing](../../../ArkLib/Research/ProximityGap/Frontier/AgreementSubsetListPacking.lean) · [Common-product lower bound](../../../ArkLib/Research/ProximityGap/Frontier/PrescribedProductList.lean) · [Minimum-distance lower bound](../../../ArkLib/Research/ProximityGap/Frontier/FieldListAtMinimumDistance.lean)

## 2026-11-21 · A uniform floor for four heads on any even power quotient

Suppose $n=4h$, $x\mapsto x^q$ has $M=n/q$ equal fibers with $M$ even, and four distinct rate-half heads have the form $B+Hf_i(X^q)$. Four such scalar codewords cannot all lie within $e$ errors of the same word unless $4e\ge n+q+2$. The same bound applies to four pairs $W_i=(B_0,B_1)+(A_0,A_1)Hf_i(X^q)$ with a coprime positive-degree direction, each with a joint core of size at least $n-e-1$, giving more than $n$ distinct fresh mixed-agreement labels. This covers arbitrary quotient polynomials, a common locator and arbitrary receiving rows in this construction. At the first prime the sixteen-fiber family requires at least 285212673 errors and the eight-fiber family requires at least 301989889. Every such quotient with $q\ge3$ is excluded at $h+1$ errors. These are restrictions on witness families.

The two opposite-pair difference products $U=(f_0-f_1)(f_2-f_3)$ and $V=(f_0-f_2)(f_1-f_3)$ both vanish once at triple coincidences and twice at fourfold coincidences. If they are not proportional, cancellation of their leading term saves a quotient degree, worth $q$ coordinates. If they are proportional, every repeated pair must belong to a triple. Counting the fourfold, triple and all-distinct inputs then gives a stronger inequality. Lean 4.35.0 verified the pencil degree lemma, the triple and fourfold divisibilities, the proportionality implication, and the incidence arithmetic in both branches. All eight axiom reports contain only standard axioms. The application to the joint cores and the quotient fibers is written out in the [full proof](../../../docs/research/proximity-gap/four-head-quotient-floor.md). [Lean lemmas](../../../ArkLib/Research/ProximityGap/Frontier/FourHeadCrossRatio.lean)

### Four exact list boundaries on the same 32-point smooth domain

On the 32nd roots of unity in $\mathbb F_{673^{16}}$, the integer budget is 5,204,770 at tolerance $2^{-128}$. The first failing error counts are 15, 24, 29, and 31 for dimensions 16, 8, 4, and 2, respectively. The last passing counts are 14, 23, 28, and 30. Each real-radius cutoff is the first failing count divided by 32 and the cutoff fails for every positive interleaving width. The half-rate and quarter-rate cutoffs are respectively two errors and one error below the sponsor’s capacity count $n-k+1$. The two lower-rate cutoffs attain that count.

At 17 half-rate agreements, the subgroup products of 17-subsets supply a list of at least 17,678,835 words. With 18 agreements the packing bound gives at most 3,928,630. At eight quarter-rate agreements, choose eight of the 31 nonreserved evaluation points, using the singleton-fiber locator theorem, to obtain 7,888,725 distinct words. With nine agreements the bound is 1,168,700. At the two lower rates, multiples of a minimum-weight word already supply a field-sized list at the first bad radius. The adjacent packing bounds are 35,960 and 496.

Lean 4.35.0 compiled the [domain, four threshold equivalences and canonical all-rate prize theorem](../../../ArkLib/Research/ProximityGap/Frontier/FourRateList673.lean) without warnings. Its axiom reports contain exactly `propext`, `Classical.choice` and `Quot.sound`.

**Degree-one collision patterns.** The octagon example above has total error count $11$, so the same gcd proof gives cross-ratio degree at most $2(4-1)-(2\cdot8-11)=1$. The nonconstancy theorem makes this an example of degree exactly one. For a degree-one $R$, two distinct pairs cannot both coincide at one point: the corresponding complementary product would have a double zero while the other product is nonzero, impossible for a fractional-linear map. Each coordinate with exactly one coinciding pair lies in a different one of the three fibers of $R$ over $0,1,\infty$. Write $V$ for the number of such coordinates and $C,T,U$ for the counts above. Then $V\le3$, $V+2U\le C+4$ by agreement counting, and $2V+3U\ge3C+6$ by counting roots of all six differences. These imply $(C,V,U)\in\{(0,0,2),(0,2,1),(0,3,0),(1,3,1)\}$. The first is excluded by the parity proof above. The three other possibilities have the following additional restrictions, up to head relabeling.

* At $(0,2,1)$ the two coinciding pairs must share a head, since complementary pairs map to the same special value of $R$. Call the pairs $01$ and $02$. At every coordinate the center must match a largest class, by equality in the agreement sum. Let $r$ be the head matched at the all-distinct point; then $t_i=h-2+(2,1,1,0)_i+1_{i=r}$. If $r=0$ or $1$, the pair $23$ has at least $2h$ coincidences; if $r=2$, the same holds for pair $13$. Thus $r=3$.
* At $(0,3,0)$ and $(1,3,1)$ the total pair-root count saturates $6(2h-1)$. There is one exceptional pair from each complementary-pair partition, hence these three edges form either a triangle or a star. Every pair $ij$ satisfies $C+t_k+t_l+1_{ij\text{ an exceptional pair}}=2h-1$ for its complement $kl$. At $(0,3,0)$ these equalities force a star, since a triangle would make three equal counts $t_i$ with pairwise sum $2h-1$. The central head is missing from $h$ triples and each leaf from $h-1$. The three leaves can reach $3h-1$ agreements only if all star pairs are matched, since at most one agreement below the aggregate maximum is allowed; changing a matched pair to a singleton loses the corresponding leaf. The central head is thus at distance $h$. At $(1,3,1)$ an odd pair sum instead excludes a star. All points must realize maximal agreement. Each triangle vertex is missing from $h-1$ triples and the remaining head from $h-2$, forcing that remaining head to be matched at the all-distinct point.

### Exact unrestricted rate-half threshold at length sixteen and budget three

In the 130-bit budget-three prime above, the last safe integer radius on $\mu_{16}$ at dimension eight is **5** and the first failure is **6**. The no-four assertion at five errors uses an exhaustive finite-field calculation. The four-point-support check above handles any word at distance four from a candidate, and a candidate at distance at most three excludes even a second candidate by minimum distance nine. It remains to check four words all at distance five. Subtract the first candidate so the received word has a support $T$ of size five. Write $M=X^{16}-1$. For every other error support $E$ of size five, $|T\cap E|\le1$ by minimum distance. The corresponding polynomial must vanish on the complement of $T\cup E$.

Scale each received value at $x\in T$ by the nonzero factor $L_T'(x)/M'(x)$. When $E\cap T$ is empty, a polynomial vanishing outside $T\cup E$ is $M/(L_T L_E)$ times an affine polynomial. Thus the five scaled values lie on the projective line spanned by $(1/L_E(x))_{x\in T}$ and $(x/L_E(x))_{x\in T}$. When $E\cap T=\{t\}$, only a constant multiple of $M/(L_T L_{E\setminus\{t\}})$ is possible. The value at $t$ is unconstrained; the line is spanned by the unit vector at $t$ and the vector zero there and $1/L_{E\setminus\{t\}}(x)$ elsewhere. Four candidates therefore require three such lines sharing a point with all coordinates nonzero and with all three pairwise intersections of the index sets $E$ of size at most one. Testing the necessary condition suffices for exclusion.

Rotation of the domain and inversion preserve all support configurations, the latter by transforming $P(X)$ to $X^7P(1/X)$ and the received values by the same nonzero coordinate factors. There are 147 dihedral orbits of $T$. The exact program first rejects pairs of lines by the determinant on four projected coordinates; a nonzero determinant proves the full lines disjoint. It then intersects the two full lines by row reduction, keeps only points with five nonzero coordinates, and checks incidences on each fixed first line, including coincident lines. All 147 representatives exclude a compatible triple. An independent GMP implementation counted 3,218 compatible isolated line-pair intersections overall. [All five-point supports](../../../scripts/probes/probe_rate_half_sixteen_lines.py) · [All four-point supports](../../../scripts/probes/probe_rate_half_nearest_four.py)

For failure at radius six take four affine polynomials $aX+a^{-1}$ for $a=g^j$, $j\in\{0,1,3,7\}$. Their six pairwise intersection coordinates $(ab)^{-1}$ are distinct elements of $\mu_{16}$. Multiply by a common degree-six polynomial vanishing at six other coordinates. Let the center equal the four heads at the common roots and the coincident pair at each of the six pairwise intersections. Assign one of the remaining four coordinates to each head. Each head has ten agreements and degree at most seven. The proved finite-budget projection to one row gives the same safe radius at every positive interleaving width; taking identical rows lifts the failure.

## 2026-11-21 · Exhaustive restricted sixth-moment comparisons

At each of the two named sponsor primes, a complete GMP run found zero intersections between the nonzero difference signatures $S=\{(x-1)^n:x\in H,\ x\ne1\}$ and either $2^n S$ or $\{(3-x)^n:x\in H,\ x\ne1\}$. Here $H=\mu_n$ and $n=2^{30}$. It also verified $3^n\ne1$. The run examined 536,870,912 exponents in each inversion-symmetric family and 1,073,741,823 in the directed family. At each prime, no exact base low limb appeared among the retained possible matches. Both executions finished successfully.

Dividing $a+b$ by $-b\in H$ shows $(a+b)^n\in S$ whenever $a+b\ne0$. Thus $2(a+b)=c+d$ forces $a+b=0$. In a solution of $3a=b+c+d$, a choice $b\ne a$ would give $((3-b/a)^n)=(c+d)^n$; this lies outside $S$ on the left and inside $S$ on the right. The possible zero on the right would put $3=b/a$ in $H$. Hence $a=b$, and permuting $b,c,d$ gives equality of all four. Together with the fourth-moment scan these conclusions supply the repeated-entry exclusions in [the six-term classification](../../../ArkLib/Research/ProximityGap/Frontier/SixthMomentAntipodalShape.lean).

Lean 4.35 checked [the finite-window implication](../../../ArkLib/Research/ProximityGap/Frontier/SixthMomentSignatureBridge.lean). The theorem uses exactly the two scan ranges, proves that inversion covers all remaining nonzero differences, and converts both comparisons and the Sidon law into the hypotheses of the six-term classification. All four axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. Consequently both named primes now have precisely the residual $A_5+2A_6\le134217727$ for the centered sixth-moment Wick bound. The reductions are proved in Lean; the two fields' exhaustive comparisons are computational evidence from GMP, with no kernel replay of the billions of modular powers.

The [C++ verifier](../../../scripts/probes/probe_sponsor_sextic.cpp) uses a concurrent bit filter, sorts all retained low limbs, and compares exact field values if any base limb survives. Equal field values necessarily share all the filter bits and their low limb. Each base shard verifies its endpoint against independent modular exponentiation. An exhaustive control at $p=97,n=16,g=8$ produced 10 doubled-signature pairs and 24 directed triple-signature pairs, matching direct enumeration. Reproduce with `c++ -O3 -std=c++17 scripts/probes/probe_sponsor_sextic.cpp -lgmpxx -lgmp -o /tmp/sponsor-sextic` (add GMP's include and library paths as needed), followed by `/tmp/sponsor-sextic sextic-control 2`, `/tmp/sponsor-sextic first 8` and `/tmp/sponsor-sextic second 8`. Numerical field comparisons run in GMP.

**Rigidity of the degree-seven four-head witness.** The 24 linear constraints from its twelve triple classes have rank 23 over the first prize prime, after fixing head zero. This prevents a larger dyadic lift from changing the quotient table while preserving every lifted triple at degree below half the new length. Expansion by exponent modulo the lift degree forces all three other heads to equal the old heads composed with the power map, times a common polynomial. The exact rank check and argument are in [the sixteen-fiber proof](../../../docs/research/proximity-gap/rate-half-sixteen-fiber-ceiling.md#rigidity-under-further-power-map-lifts).

**Native build and independent audit.** The repository's locked Lake build completed successfully for the exact threshold, the shortened-domain proofs, and the second-prime bracket. Both terminal files also passed `scripts/pg-iterate.sh`. Recompiling all fourteen modules directly against their actual dependencies and checking every output with the repository's admission checker gave 34 axiom reports, all limited to the three standard axioms. The branch `codex/shortened-rs-window` contains the proof and [the mathematical derivation](../../../docs/research/proximity-gap/rate-sixteenth-mca-threshold-curve.md). Independent arithmetic checks covered both budget transitions and the last permitted budget. Repository-wide validation has separately passed 749 regression tests with 10 skips and the source-honesty, import-boundary and generated-inventory gates. The full default build is running.

## Independent combined build of the exact list results

Rebuilt the proof modules for both all-rate instances, both BLS dimensions, the degree-27 extension instance, the length-2^30 budget-two instance and the workbench counterexample from the shared checkout using the pinned Lean 4.35.0 toolchain. The build used a private output directory and the checkout's existing dependency cache. One fresh import client instantiated `GrandChallenges.listDecodingPrize` on both all-rate domains. Its axiom reports for the eight main declarations each contained precisely propext, Classical.choice and Quot.sound. The source admission checks passed for all 16 modules. [Combined proof and parameter tables](../../../docs/research/proximity-gap/prescribed-product-list-thresholds.md) · [General exact criterion](../../../ArkLib/Research/ProximityGap/Frontier/PrescribedProductThreshold.lean)

### Exact worst-center list sizes from $n-k$ errors through radius one

For arbitrary distinct RS evaluation points, every finite alphabet and every positive interleaving width, the complete list-size profile at agreement counts from zero through the dimension has an explicit formula. At positive agreement count t and dimension k<n, the maximizers alternate with k−t. Even parity gives precisely the centers with maximum agreement k, including the received word whose first row is X^k. Odd parity gives precisely the codeword centers. At t=0 and at full dimension the formula handles ties. In particular the list at t=k has exactly choose(n,k) words in the worst case. At t=k−1 and k≥2 it has exactly 1+(q^m−1)choose(n,k−1). The proof counts interpolation subsets and sharpens the alternating binomial bound by comparing a ratio of first differences. Agreement counts above k remain open in general.

The [proof and full formula](../../../docs/research/proximity-gap/exact-list-profile-from-capacity.md) include the equality conditions. An [exhaustive exact oracle](../../../scripts/probes/probe_mds_capacity_list_profile.py) checked 26 codes, 37,529 coset representatives and 2,345,344 word comparisons across scalar, double, and triple interleavings. The same oracle independently verified Bonneau's coset-weight formula for every applicable weight shell. This general profile currently has a written proof. The [MDS coset weight reference](https://arxiv.org/abs/2101.12722) is available locally.

## 2026-11-21 · A weight-twelve squarefree relation at each named prime

For each named generator $g$ of order $2^{30}$, let $W$ consist of its first $2^{29}$ consecutive powers starting at $1$. The set contains exactly one representative from each antipodal pair. It has 33,257,280,773,621,061,829,797,459,504,797,335,680,374,626,320,384 six-subsets. At both primes this exceeds the number of residues. Two different six-subsets have the same sum. Cancel their common entries and negate the second residual subset. The resulting nonempty set lies in the actual multiplicative subgroup, has at most twelve elements, contains no opposite pair, and sums to zero. This sharpens the weight-220 obstruction in G139; the earlier BGK birthday crossover uses unrestricted six-subsets of the full subgroup.

For $N=\binom{2^{29}}6=qp+r$ with $0\le r<p$, let $L_y$ count the six-subsets of $W$ with sum $y$. The number of unordered distinct equal-sum pairs is $C=\sum_y\binom{L_y}2\ge p\binom q2+qr$. The inequality follows from $qL_y\le\binom{L_y}2+\binom{q+1}2$, with equality when $L_y=q$ or $q+1$. The first prime has $q=91$ and $C\ge1496951086932726722611412637498967365981178400075686$. The second has $q=45$ and $C\ge740250537494205522170478776785203642930465897184245$. The pinned Lean kernel checked both literal prime-field witnesses and the actual collision counts. [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/ProductionHalfSubsetRelations.lean)

For an unordered reduced pair of residual size $d$ on each side, exactly $\binom{|W|-2d}{6-d}$ original six-subset pairs give that reduction, by adjoining a common intersection outside both residual sets. Distinct singleton sets cannot have the same sum, so $2\le d\le6$ and the largest expansion count is $\binom{2^{29}-4}4=3461531097175924400622048913653795$. Thus there are at least 432453456262174845 distinct unordered reduced relations at the first prime and 213850610239537011 at the second. The weak Sidon property established by the separate fourth-moment scan also excludes $d=2$. With that scan the maximal expansion count falls to $\binom{2^{29}-6}3=25790416476305785593266120$, giving respective lower bounds of 58042920257143118257788465 and 28702542984301541995609681. Lean verified the fiber multiplicity upper bounds and all four lower bounds for the actual finite set of reduced unordered pairs, with its two sides identified under reversal. It also verified the passage from the full-subgroup weak Sidon hypothesis to uniqueness of two-subset sums on the half. The two larger numerical bounds use the external fourth-moment scan for that hypothesis. All thirteen reported axiom sets contain only the three standard axioms. A centered moment upper bound remains open.

The upper bounds for the general profile specialize the Bonferroni inequalities of [Adler, Karp and Ross, Theorems 2–3](https://arxiv.org/html/2505.12243#S3), who trace the sharpened coefficient to earlier work. The RS interpolation moments give the intersection sums and the two explicit center classes attain the bounds. The proof note records this connection and links the local paper.

**Unbounded prime-field corollary at fixed security.** For every sufficiently large power of two n, some prime p≡1 mod n gives all four exact first bad list counts n/2−1, 3n/4+1, 7n/8+1 and 15n/16+1. With k=n/2, the ratio between the prescribed-product list lower bound and the preceding packing upper bound is (k+2)/4. Siegel–Walfisz supplies a prime inside this exponentially located interval; the three lower-rate binomial coefficients are exponentially smaller. This written corollary uses fields growing beyond 256 bits. [Proof and field-size scope](../../../docs/research/proximity-gap/prescribed-product-list-thresholds.md#a-prime-field-family-of-unbounded-dyadic-length)

## 2026-11-21 · First-prime rate-half ceiling at 313174699 errors

Four degree-seven quotient heads give **1,073,741,825 distinct MCA-bad scalars at 313,174,699 errors** for the first prime, improving the 19/64 ceiling by 5,592,405 errors. Hence the operational supremum is at most $313174699/1073741824$. For the canonical sixteenth root $\omega$ and $a=\omega^{4i}$ the head is $(Y^6+aY^4+a^2Y^2+a^3)((a+\omega^2a^2)Y+\omega^5+\omega^3a^3)$. Twelve quotient fibers have balanced triple coincidences. Two have complementary single pairs, one has two pairs and one has four distinct values. For $s=n/16=6t+4$, put $2t+1$ four-label holes in the all-distinct fiber and $s-2$ common locator roots across that fiber and the two single-pair fibers. The four joint cores have sizes $760567124,760567125,760567124,760567125$. Each fresh coordinate raises the folded agreement by one and precludes a joint explanation. Lean certified every field equality in the sixteen-fiber table, the allocation arithmetic and the production parameters. All four printed declarations have only standard axioms. The probe constructed every witness at lengths 256 and 1024. [Proof](../../../docs/research/proximity-gap/rate-half-seven-twenty-fourths.md) · [Lean certificates](../../../ArkLib/Research/ProximityGap/Frontier/RateHalfSevenTwentyFourths.lean) · [Witness probe](../../../scripts/probes/probe_rate_half_seven_twenty_fourths.py)

**Exact optimum within the sixteen-fiber four-head construction.** No lower error count can have four joint cores of size $n-e-1$ supplying more than $n$ fresh labels from heads $(B_0,B_1)+(A_0,A_1)Hf_i(X^{n/16})$ with a coprime positive-degree direction. This allows arbitrary quotient heads, locator and receiver. A rationally weighted incidence count leaves only sextic heads with eleven triple fibers and septic heads with thirteen. Interpolation over the actual prime examines 21 and 72 orbits of the distinguished triple block respectively, ruling out every remaining pattern. The written proof gives the reduction and the [exact finite verifier](../../../scripts/probes/probe_four_head_sixteen_fiber_optimum.py) reproduces the census. General MCA witnesses and other quotients remain open.

**Arbitrary block lengths and security budgets.** For any $n=16k≥3398$, integer $Q≥2$, and prime field with an element of exact order $n$, let $B=⌊p/Q⌋$. If $n≤B$ and $14(B-n)≤n$, the rate-sixteenth MCA supremum at security target $1/Q$ is $⌊B/2⌋/n$. Lean checked `ShortenedDomainPackingPin.rateSixteenth_general_window` with the three standard axioms. The written proof appears in the section on other block lengths. [General-length theorem](../../../ArkLib/Research/ProximityGap/Frontier/_ShortenedDomainPackingPin.lean)

**Prime-field combined verification.** The same order-128 four-rate table holds over the prime field of order 65·2^239+1, and uniformly when its size satisfies the two integer bounds of FourRateList128.BudgetWindow. A clean build from checkout sources produced the shared window module and both the prime and extension-field instances. A fresh consumer imported the prime case together with the two other all-rate domains and all three canonical listDecodingPrize propositions typechecked. Its axiom reports for the prime's primality, primitive root, and all-real-radius theorem contained exactly propext, Classical.choice, and Quot.sound. [Prime-field theorem](../../../ArkLib/Research/ProximityGap/Frontier/FourRateListPrime246.lean) · [Full tables and argument](../../../docs/research/proximity-gap/prescribed-product-list-thresholds.md)

**Common quotient lifts at the exact rate-half boundary.** On any injective domain of length $4h$, the cross-ratio degree result excludes every family $P_i(X)=D(X)+J(X)f_i(H(X))$ of four distinct polynomial heads when $\deg H\ge3$. The common translation and scaling cancel identically from the cross-ratio. Write the base ratio in lowest terms $U/V$. Bézout's identity shows $U(H),V(H)$ remain coprime. If a nonconstant quotient $A/B$ with $\max(\deg A,\deg B)\le2$ equaled this ratio, then $U(H)\mid A$ and $V(H)\mid B$. Both base polynomials would have degree zero since composition multiplies degrees. In particular all power-map lifts from at most $n/3$ fibers are excluded at $h+1$ errors even with unrestricted common vanishers and arbitrary centers. The same rational cross-ratio is preserved by any common fractional-linear change of the four values over the function field. The obstruction applies specifically at the boundary; the octagon lift above succeeds at a larger radius.

The complete endpoint theorem, including the exclusion of constant cross-ratio, passed the focused Lean gate in [CrossRatioEndpoint.lean](../../../ArkLib/Research/ProximityGap/Frontier/CrossRatioEndpoint.lean). The axiom report for `ProximityGap.FourHeadCrossRatio.degree_one_or_two` contains only `propext`, `Classical.choice`, and `Quot.sound`. The independent pure-Python full length-sixteen sweep above finished with 147 support orbits, 3,218 isolated full-support intersections and 29 coincident line pairs. Every compatible triple was excluded.

## Four list cutoffs from integer packing on every 128-point domain

The first failing error counts at rates $1/2,1/4,1/8,1/16$ are $64,97,113,121$ for any 128-point injection whenever $351980102567944271741142966174134400\le\lfloor q/2^{128}\rfloor<\binom{128}{64}$. The 247-bit prime $2219\cdot2^{235}+1$ is in the extended interval. The proof rounds after each point incidence, on the agreement sets and also on their complements. The general recursion supplies an exact first failure at $n-k$ whenever it fits the budget one step before interpolation and the monomial list exceeds the budget at interpolation. Lean verifies the supplied-domain result at every positive interleaving width, the prime certificate, and a generator of the smooth 128-point subgroup. [Derivation and exact integers](prescribed-product-list-thresholds.md#integer-packing-and-a-four-rate-threshold-interval) · [Lean exports](../../../ArkLib/Research/ProximityGap/Frontier/RecursiveListPacking.lean)

## 2026-11-21 · Prime-field four-rate list-decoding solution and exact budget interval

Every multiplicative subgroup of order 128 in a finite field of cardinality $q$ has the same four first bad error counts $63,97,113,121$ whenever its 128-bit list budget $B=\lfloor q/2^{128}\rfloor$ lies in the interval

$$
11166035450782323014515425536774150 \;\le B<
184239584937908329739504521356773475 .
$$

The lower endpoint is $\lfloor\binom{128}{64}/\binom{66}{64}\rfloor$. The upper endpoint is $\binom{128}{65}/128$. Thus the upper packing bound and lower prescribed-product construction apply on the entire interval; the other three rates use minimum-distance words. The theorem proves the closed-ball test at every real radius and every positive width. The earlier $641^{26}$ result uses this same proof. [General budget-window theorem](../../../ArkLib/Research/ProximityGap/Frontier/FourRateList128.lean)

A prime-field example has $P=65\cdot2^{239}+1$, a **246-bit prime**, and $B=168749647902381897927241130699653120$. The Lean proof certifies primality by the Lucas criterion with witness $3$ and prime divisors $2,5,13$ of $P-1$. It verifies that $17853208868485432014317288845792547206997403552813598151082541291610392869$ has order 128 and applies the generic theorem to $\mu_{128}(\mathbb F_P)$. The four exact threshold radii are $63/128,97/128,113/128,121/128$ in decreasing order of rate. The canonical proposition, radius biconditional, prime and root-order certificates passed pinned Lean 4.35.0 with only the standard three axioms. A separate import client checks the prime field and the extension field together. The fixed domain length here is 128. [Prime-field certificate and four-rate theorem](../../../ArkLib/Research/ProximityGap/Frontier/FourRateListPrime246.lean) · [Extension-field instance](../../../ArkLib/Research/ProximityGap/Frontier/FourRateList641.lean)

The general polynomial-classifier obstruction is also kernel-checked in the same module as `ProximityGap.FourHeadCrossRatio.no_high_degree_pullback`. Given any coprime rational presentation on a classifier polynomial of degree at least three, it proves the cross-multiplication identity incompatible with four boundary candidates. The final focused gate checked both public conclusions in three seconds and reported only the three standard axioms.

## 2026-11-21 · The repeated-entry exclusions do not imply the unit sixth-moment bound

There are prime-field subgroups with the same three restricted-relation properties as the two production subgroups, but with a centered sixth moment strictly greater than $15n^3$. The discrepancy is the positive integer $pE_3-n^6-15pn^3$. Here $A_5,A_6$ count the two residual types up to subgroup scaling.

| $n$ | $p$ | generator | $E_3$ | $A_5$ | $A_6$ | discrepancy |
|---:|---:|---:|---:|---:|---:|---:|
| 64 | 173249 | 121218 | 4372480 | 1 | 13 | 7565522944 |
| 128 | 766721 | 656707 | 37222400 | 13 | 64 | 22192060416 |

The [exact enumerator](../../../scripts/probes/probe_sixth_moment_sparse_counterexample.py) tests primality, group order, weak Sidon, the two further difference-signature exclusions, and the absence of $3$ in the subgroup. It counts all ordered triples by their sum and squares those counts. As a second calculation, let $m_u$ count ordered pairs $(x,y)\in H^2$ with $(1+x+y)^n=u$. The triple $(a,b,c)$ corresponds bijectively to $(a,b/a,c/a)$. For each normalized pair of nonzero signature $u$, varying $a$ supplies every member of the coset exactly once. Thus $E_3=(nm_0)^2+n\sum_{u\ne0}m_u^2$. At the first example $m_0=0$ and the sum of squares is 68320. A third independent calculation counts antipode-free solutions anchored at 1 in each residual sector. All three give the same energy.

The two sectors can also occur separately. At $(n,p,g)=(32,11617,3115)$ there are four six-class orbits and zero five-class orbits. At $(32,13217,4477)$ there are two five-class orbits and zero six-class orbits. The examples refute an implication from the three tests alone. Neither example decides the centered sixth-moment inequality at the named primes.

**Exact histogram for the sixth-moment table.** [ExactHistogramSquares.lean](../../../ArkLib/Research/ProximityGap/Frontier/ExactHistogramSquares.lean) proves that the binary bucket computation equals $\sum_{x\in\mathrm{toFinset}(L)}\mathrm{count}_L(x)^2$ whenever each key in $L$ is below $2^d$. The proof splits the sum into its even and odd keys and accounts for the multiplicities after division by two. The normal compiled module was retained, the focused gate passed, and the semantic theorem uses only the three standard axioms. A separate importing Lean client evaluated the exact 4,096 signatures of $1+x+y$ for the order-64 subgroup modulo 173249 at depth 18. Lean verified the squared-count total **68,320** with `decide +kernel`; the report for this numeric equality lists only `propext` and `Quot.sound`.

## 2026-11-21 · Exact third additive energy from a normalized pair histogram

For a finite field and $n>0$, let $H$ consist of all solutions of $x^n=1$. For $u$ in the field, let $m_u$ count the ordered pairs $(x,y)\in H^2$ satisfying $(1+x+y)^n=u$. The ordered energy of six subgroup elements satisfies
$$
 E_3(H)=(|H|m_0)^2+|H|\sum_{u\ne0}m_u^2.
$$
Indeed every triple is uniquely $(a,ax,ay)$ with $a,x,y\in H$. For a fixed nonzero target $c$, exactly one choice of $a$ works for each pair with $(1+x+y)^n=c^n$, since $a=c/(1+x+y)$ belongs to $H$ precisely in that case. For $c=0$ every scaling works for each pair in the zero bin. This also gives the pointwise triple-count formula. If the field contains a primitive $n$th root, then $|H|=n$.

The [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/NormalizedTripleEnergy.lean) connects the literal filter cardinalities to both repository energy definitions, `SubgroupGaussSumSixthMoment.addEnergy3` and `SubgroupGaussSumMoment.rEnergy H 3`. All five theorem axiom reports contain only the three standard axioms. A concrete histogram requires $|H|^2$ pair evaluations, which makes the identity practical for the order-64 counterexample under separate verification. The identity alone supplies no upper bound on the production histogram.

**Verification of the final proof revision.** Local commit `f271a9dd4682d7c8e68238cf273e037047324c87` on `codex/shortened-rs-window` includes the arbitrary-length corollary and written proof. The locked build of all four terminal modules on this revision completed successfully. The proof sources and 35 audited theorem reports passed their focused checks. The shared checkout contains identical proof sources and all fourteen generated imports.

## 2026-11-21 · Independent audit of the restricted order-64 classification

Consider all primes $p\equiv1\pmod{64}$ for which the order-64 subgroup satisfies the three repeated-entry exclusions. A non-pairable zero sextuple has five or six antipodal classes. Rotate the repeated entry to exponent zero in the five-class case, or any entry in the six-class case. Divide out the common power of two from the exponent differences to get an exact conductor $m$. At least five classes require $m=16,32,64$. Some difference from zero is now odd. Multiplying the exponents by its inverse modulo $m$ sends it to one and preserves the absolute cyclotomic norm by Galois conjugacy.

An independent enumeration chose the remaining antipodal classes and their signs. It checked 490,288 normalized words. To certify each norm by a different algorithm, evaluate the word at all primitive conjugates in the auxiliary prime field $Q=562949953423489$, using the root of order 64 given by 381265028180380, and multiply. Trial division proves $Q$ prime. The integer norm is positive because the complex embeddings occur in conjugate pairs and the polynomial has nonzero degree-below-$m/2$ reduction modulo $X^{m/2}+1$. Each row of its negacyclic multiplication matrix has squared norm 6 or 8. Hadamard therefore bounds the norm by $8^{16}=2^{48}<Q$. The residue reconstructs the exact integer norm uniquely.

All 40,932 distinct norms matched the norm-descent results, with maximum 112397235132034. Multiplication and exact trial division audited all 23,991 distinct prime factors. Exactly 23,469 satisfy $p\equiv1\pmod{64}$. A separate direct additive test using the full pair sums $H+H$, the translates $3-b$, and the values $2(1+b)$ gave 22,432 candidates satisfying all exclusions. Their energy scan agreed on all 32 failing primes and their energies. Direct enumeration of all $64^3$ ordered triple sums independently confirmed the energy at each of these 32 fields. For split primes outside the candidate list the norm argument excludes every non-pairable sextuple under the three hypotheses. This is an exhaustive finite computation with an independent audit. The universal classification has no Lean certificate.

## 2026-11-21 · Complete prime-field classification of the unit sixth moment at order 64

For every prime $p\equiv1\pmod{64}$, take $H=\mu_{64}(\mathbb F_p)$ and let $E_3$ count ordered equalities of triple sums in $H$. The inequality $E_3-64^6/p\le 15\cdot64^3$ fails at precisely **182 primes**. The largest exception is **926510094425921**, and its energy is **3990400**. Exactly 32 exceptions pass all three of the weak Sidon, doubled-difference and directed triple-signature tests. Their largest is **81818497**, where $A_5=4$, $A_6=2$ and the exact orbit budget is seven. This last field satisfies $64^5<40p$, the same budget-simplifying condition used at the two named production primes.

**Why finitely many candidates cover all primes.** Negation in $H$ turns an equality of two triple sums into a zero sum of length six. Pairable tuples contribute $15n^3-45n^2+40n$ at $n=64$, below $15n^3$. From any unpaired tuple delete opposite pairs. The nonempty remainder has weight 2, 4 or 6, with a positive multiplicity at each distinct element and at most one side of every antipodal pair. A single surviving element repeated at most six times cannot sum to zero at a prime $p\equiv1\pmod{64}$. Translate exponents so one root is 1. The remaining exponents generate a group of order $m\in\{4,8,16,32,64\}$. Express them at conductor $m$. Some difference is odd, so an odd change of primitive root normalizes a second exponent to 1. This last step preserves the absolute cyclotomic norm; the particular generator in the field can change.

Enumerate ascending distinct places $0,1,e_3,\ldots$ modulo $m$ with distinct residues modulo $m/2$, and all compositions of the total weight into their positive multiplicities. For the resulting polynomial $A$, the congruence $A(x)=0$ at a root of $x^{m/2}=-1$ forces $p$ to divide its integer norm. Write $A(X)=E(X^2)+XO(X^2)$; multiplying by $A(-X)$ gives $E(Y)^2-YO(Y)^2$, and repeat modulo the next negacyclic relation. The reduced coefficient vector is nonzero of degree less than $m/2$, so its norm is nonzero. The negacyclic multiplication matrix has squared row norm at most $5^2+1^2=26$ and dimension at most 32. Hadamard gives absolute norm at most $26^{16}$. All relevant words therefore give finite, nonzero integer tests.

The arbitrary-precision verifier computed **44,223 distinct norms** with **25,573 split prime divisors**. For each factorization it verifies primality of every factor and equality of their product to the norm. For each split divisor it uses the exact normalized pair histogram to compute $E_3$. All other primes have only pairable tuples. For the five- and six-class sectors alone the counts are 40,932 norms and 23,469 split primes. A separate direct triple histogram and anchored-orbit enumerator check representative cases. The full all-prime enumeration is executable arithmetic; the general histogram identity is proved in Lean. [Classification verifier](../../../scripts/probes/probe_order64_sixth_moment_classification.py) · [Independent direct counts](../../../scripts/probes/probe_sixth_moment_sparse_counterexample.py) · [Lean energy identity](../../../ArkLib/Research/ProximityGap/Frontier/NormalizedTripleEnergy.lean)

Running `python3 -O scripts/probes/probe_order64_sixth_moment_classification.py --check-conjugates` also reconstructs every norm by evaluating its conjugates in two independent prime fields. This mode reproduced the same two complete exception lists.

<details><summary>All 182 exceptional primes</summary>

```text
2753 7489 7937 11393 11969 12097 13697 14657 15809 17921 18433 19777
19841 21313 21377 21569 23041 23297 23873 25153 27457 30593 32833 33409
33601 36929 40961 48449 50177 51137 62017 63361 63617 65537 65921 70657
71233 78017 81281 95233 97729 100609 107777 108929 138113 142529 149249 156353
159617 173249 175937 176321 177473 195457 204353 216641 238081 240641 249217 259201
269953 274177 296833 347969 355009 385153 386369 395201 400321 417793 421313 421633
424577 449153 455809 475649 499649 514561 518017 561409 566977 586433 628673 631681
665857 671681 697601 705409 720961 737089 747841 756673 886337 911681 933313 954433
1028737 1049537 1073857 1077761 1335617 1358209 1443713 1470401 1478273 1492801 1515841 1529537
1572353 1605761 1651073 1799233 1818241 1914433 1983361 2043841 2060801 2164417 2221633 2269441
2274049 2377729 2473153 2795713 2888321 2942657 2984833 3111809 3159041 3184513 3435521 3716161
4017089 4148161 4885633 5488961 5952577 6700417 6878593 7041409 7177601 7204033 7382593 7636481
7884353 7987009 7997057 8019073 8940097 9190913 9877633 10219457 10262977 11127041 12942337 13640513
13928833 14721281 15558209 17318209 19718977 26034433 30573761 39451393 60539137 65456257 76696577 81818497
99212353 281387521 1064700737 1315188097 2428538753 2513766529 3183784129 3322894721 4294468417 4430266369 4670076289 4982032577
76293591169 926510094425921
```

</details>

**The sixth-moment counterexample now reaches the actual ordered additive energy.** For $H=\{x\in\mathbb F_{173249}:x^{64}=1\}$, Lean proves that the normalized profile at every field value equals its multiplicity in the literal table, both `addEnergy3 H` and `rEnergy H 3` equal $4372480$, and $173249\,E_3(H)-64^6-173249\cdot15\cdot64^3=7565522944$. The theorem `sparse_counterexample` gives the repository's four-term exclusions and the strict centered sixth-moment violation simultaneously. All six endpoint reports contain only `propext`, `Classical.choice` and `Quot.sound`. This settles the proposed sufficiency of the exclusions for the unit depth-three comparison negatively at a specific prime. [Kernel-checked end-to-end proof](../../../ArkLib/Research/ProximityGap/Frontier/SixthMomentSparseCounterexampleWiring.lean)

## 2026-11-21 · Independent audit of all prime fields at subgroup order 64

For every prime $p\equiv1\pmod{64}$ and its subgroup of order 64, the independent audit found exactly **182 primes** violating $pE_3-64^6\le15p\,64^3$. Exactly **32** of them satisfy the three repeated-entry exclusions. Both lists agree element for element with the [arbitrary-precision classification](../../../scripts/probes/probe_order64_sixth_moment_classification.py). The smallest and largest exceptions are 2753 and 926510094425921. The largest exception satisfying the exclusions is 81818497. These are computations at order 64.

A non-pairable sextuple gives a nonempty word after deleting opposite pairs, of weight 2, 4 or 6. A word supported on one class has nonzero sum since $p\ge193$. For two or more surviving classes, translation, passage to the effective conductor and an odd change of generator place its first two occupied exponents at 0 and 1. The remaining antipodal classes, their signs, and all compositions into positive multiplicities give 657,741 normalized words. There are exactly 44,223 distinct integer norms, with maximum $5^{32}+1=23283064365386962890626$.

The independent calculation multiplies all Galois conjugates separately at the auxiliary primes 562949953423489 and 998244353, using the respective primitive 64th roots 381265028180380 and 922799308. CRT reconstructs each positive norm. Indeed with weight at most six on at least two classes, the largest possible squared row norm of the negacyclic multiplication matrix is $5^2+1^2=26$. Hadamard gives the upper bound $26^{16}=43608742899428874059776$, smaller than the modulus product $561961612026610911807617$. Comparison against the separate recursive norm descent matched the full integer norm sets exactly, for both unrestricted and restricted words.

All factor products were checked, and primality of every distinct factor was established by trial division or recursive Lucas certificates. The 26,263 distinct prime factors give 25,573 split candidate primes, the largest 9224829168916031809. A second implementation recomputed the subgroup histogram and the three restrictions with ordinary additive pair sums. It recovered all 182 exceptions, and direct enumeration of the $64^3$ triple sums confirmed each exceptional energy. Outside the candidate set, every sextuple pairs and therefore the centered inequality holds. The full classification is an audited exact computation with a mathematical covering argument; the universal statement has no Lean certificate.

## 2026-11-21 · Exact sixth moment from signed base-three carries

Let $H=-H$ be a multiplicative subgroup of order $n$ in a prime field of characteristic at least seven, with $3\in H$. The ordered zero-sum sextuple count, equivalently the third additive energy $E_3(H)$, satisfies
$$
E_3(H)\ge 15n^3+15n^2-50n.
$$
Consequently $pE_3(H)-n^6>15pn^3$ whenever $p(15n^2-50n)>n^6$.

The pairable contribution is $15n^3-45n^2+40n$. For each $a\in H$ append one antipodal pair to the multiset $\{a,a,a,-3a\}$. Its unique entry of multiplicity at least three recovers $a$, and subtraction of the core recovers the appended pair. The counts of $a$ and $-a$ differ, excluding pairability. Of the $n/2$ antipodal classes, the choices $\{a,-a\}$ and $\{3a,-3a\}$ have 30 and 60 orderings; each of the other $n/2-2$ classes gives 120. A second family is $\{a,a,a,3a,3a,-9a\}$. Its three distinct values have multiplicities $3,2,1$, giving 60 more orders per $a$. This family has no opposite pair and its triply repeated entry recovers $a$. Summing gives the displayed polynomial. The two positive families use the four-term relation $a+a+a-3a=0$, so they fall outside the extra restricted hypotheses in the existing shape classification.

**Exactness at large factors of $3^m+1$.** Suppose $m\ge13$, $3$ has order $2m$ modulo the odd prime $p$, and $p>6\cdot3^{m-3}$. Take $H=\langle3\rangle$, so $3^m=-1$ in the field, and label its antipodal classes cyclically by $0,\dots,m-1$. A sextuple occupies at most six classes. At least two consecutive classes are empty, since otherwise every empty class would have an occupied successor and $m\le12$. Multiplication by a common power of three moves the two empty classes to $m-2,m-1$. The six terms now have signed integer representatives of magnitude at most $3^{m-3}$. Their sum is a multiple of $p$ of magnitude below $p$, hence is zero as an integer.

Cancel all opposite pairs in the integer relation. A nonempty residual of length two cannot sum to zero. In one of length four or six, let $a$ be a term of smallest magnitude. Dividing by $|a|$ and reducing modulo three shows its multiplicity is three or six, since its opposite is absent. Six equal terms cannot sum to zero, so its multiplicity is exactly three. A four-term residual is $\{a,a,a,-3a\}$. In a six-term residual replace the three copies by $3a$. If the new term meets a pre-existing $-3a$, cancelling them leaves two opposite original terms, contradicting the residual condition. The four terms after the carry are thus $\{b,b,b,-3b\}$. The new $3a$ cannot be the singleton $-3b$, as this would give $b=-a$ among the original terms. Hence $b=3a$ and the residual is exactly the second family. Scaling back preserves all three types. This proves equality in the energy bound under the displayed hypotheses.

For $m=32$, $p=(3^{32}+1)/2=926510094425921$, $n=64$, the strict size condition holds, $3^{32}=-1\pmod p$ and $3$ has order 64. The two Lucas witnesses for $p$ and its largest prime divisor of $p-1$, namely $21523361$, are $7$ and $6$. Their predecessor factorizations are $2^6\cdot5\cdot17\cdot41\cdot193\cdot21523361$ and $2^5\cdot5\cdot17\cdot41\cdot193$. The exact energy is **3,990,400**. The centered moment exceeds the unit bound by **53,959,947,830,646,162,304** after multiplication by $p$. This example concerns unit sixth-moment control for prime fields; the named production subgroups have separate arithmetic.

**Formal verification of the carry counts.** [SixthMomentTripleCarry.lean](../../../ArkLib/Research/ProximityGap/Frontier/SixthMomentTripleCarry.lean) kernel-checks both zero sums, uniqueness of the parameters up to the sign of the appended pair, disjointness from pairability and from each other, all four permutation counts, and the combined counting polynomial. The focused Lean gate passed and a normal olean was compiled. Each audited theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. A separate Lean Lucas check verified primality of $926510094425921$ from the two witnesses above using the same standard axioms. The classification by rotating away from two consecutive empty classes is the written argument above.

**Independent replay of the actual sixth-moment counterexample.** The pinned Lean `leanchecker` replayed the six focused modules successfully. Exporting the declarations `sparse_counterexample` and `centered_excess` by name from the compiled wiring module gave 21,518 declarations, all accepted by the independent `con-leche --verified` checker. This export contains the subgroup conditions, the literal field calculation and the final production-definition inequality. The bundled `lean4lean` binary could not read this toolchain's olean headers. The separate verified export replay succeeded.

## 2026-11-21 · Exact coverage of triples from a single order-65536 coset

Write $K=\mu_m\subseteq H=\mu_n$, with $m=65536$ and $n=2^{30}$. Remove triples containing an opposite pair, allowing repeated elements throughout. Of the $\binom{m+2}3$ unordered multisets of three elements, $(m/2)m$ contain an opposite pair: its antipodal class and the remaining element determine the multiset uniquely. Each orbit of clean triples under $K$ has size $m$. Indeed, a nontrivial dyadic stabilizer would contain $-1$ and its support would contain an opposite pair. The scanner must therefore visit $(m^2+2)/6=715827883$ necklaces per field.

Let the weak cyclic gaps be $a,b,c\ge0$, with $a+b+c=m$. The corresponding representative is $\{1,g^a,g^{a+b}\}$ for a generator of $K$. Rotation of the gaps gives a common scaling. The least cyclic rotation has $a\le b,c$, and when $c=a<b$ the other rotation precedes it. Exactly the triples with a gap equal to $m/2$ contain an opposite pair. This includes one zero gap for a double and $(0,0,m)$ for the all-equal triple. Direct enumeration of every unordered multiset independently reproduced the scanner's representatives through order 128.

For each representative $V$ put $t(V)=(\sum V)^n$. Suppose the scanner certifies distinct values on the clean necklaces, all different from zero and one. An $H$-translate preserves this tag. A triple with an opposite pair has tag one because its sum is its uncancelled subgroup entry. Two equal-sum clean triples thus share a representative, and its nonzero sum forces their scaling factors to agree. Two triples each containing an opposite pair have the same uncancelled entry. In both cases negating the second triple produces a pairable sextuple and the unsigned triples share an actual field element. Consequently different $K$-cosets have disjoint triple-sum sets. Every zero sextuple within one coset is pairable, and none has three entries each from two distinct cosets. The conditional counts are $|3K|=46912496205824$ and $|H(3K)|=768614337836220416$. The exact number of ordered equal-sum triple pairs, when each triple is supported inside a single carrier coset, is $(n/m)(15m^3-45m^2+40m)=69172123725872496640$.

The [Lean bridge](../../../ArkLib/Research/ProximityGap/Frontier/SingleCosetTripleSignatures.lean) proves the actual scan-row coverage including repetitions, generic signature separation for any group of carrier families with a common representative list, and the single-coset implication. The numerical tag checks for the two production fields are separate computations. The criterion covers the one-carrier and three-plus-three occupancies just described.

**Production result at both primes.** The [clustered triple verifier](../../../scripts/probes/probe_sponsor_clustered_triples.cpp) processed all **715827883** cyclic gap representatives at each of the two named primes with $n=2^{30}$ and $m=65536$. There were **zero duplicate low limbs, zero signatures equal to zero, and zero signatures equal to one** in each run. Tags are the low limbs of the least nonnegative representatives of the exact GMP results. Distinct tags imply distinct field elements. The order-16 positive control in $\mathbb F_{97}$ had 43 representatives, 37 excess repeated values, zero zeros and four ones; independent enumeration of multisets under all rotations reproduced the control.

Consequently, for either production field, each of the 16384 translates of $K=\mu_{65536}$ in $H=\mu_{2^{30}}$ has exactly 46912496205824 distinct triple sums. These sets are disjoint across translates. Their union therefore has **768614337836220416** distinct field elements. The contribution to $E_3(H)$ from equalities in which each triple lies inside a single such translate is exactly **69172123725872496640**. All those equalities are pairable, and a nonpairable zero sextuple with a 3+3 split across two distinct translates is impossible. Configurations with other occupancies, including those with six different translates, remain to be bounded. [Lean coverage and implication](../../../ArkLib/Research/ProximityGap/Frontier/SingleCosetTripleSignatures.lean)

Reproduce the finite evaluation with `c++ -O3 -std=c++17 scripts/probes/probe_sponsor_clustered_triples.cpp -lgmpxx -lgmp -o /tmp/sponsor-clustered` (add GMP's include and library directories as needed), then run `/tmp/sponsor-clustered sextic-control 16 2`, `/tmp/sponsor-clustered first 65536 8` and `/tmp/sponsor-clustered second 65536 8`. Each full run uses approximately 5.4 GiB of memory.

## Independent kernel replay of the positive prize thresholds

The independent `con-leche --verified` checker accepted both named exports from the pinned Lean 4.35.0 build. The length-128 prime-field proofs `FourRateListPrime246.listDecodingPrize_all_rates` and `FourRateListPrime246.list_threshold` exported together with 27353 declarations. The production-length MCA results `TwoLineSpikeThreshold.rateSixteenth_threshold_curve` and `ShortenedDomainPackingPin.shorteningWindowPrime_rateSixteenth_threshold` exported together with 33439 declarations. Both independent runs exited successfully. These checked both sides of the real-radius list threshold, the production rate-sixteenth budget curve, and its concrete third-prime specialization. [Prime-field list endpoint](../../../ArkLib/Research/ProximityGap/Frontier/FourRateListPrime246.lean) · [MCA budget curve](../../../ArkLib/Research/ProximityGap/Frontier/_TwoLineSpikeThreshold.lean) · [Concrete MCA prime](../../../ArkLib/Research/ProximityGap/Frontier/_ShortenedDomainPackingPin.lean)

## 2026-11-21 · Production sixth-energy signatures and the width of scalar trace recurrences

For the two fixed prime fields, set $n=2^{30}$ and use the global clean unordered triple necklaces in $H=\mu_n$. The three established repeated-entry conditions imply every clean triple sum is nonzero and is outside $H$. A zero $a+b+c=0$ would give $2(a+b)=(-c)+(-c)$ and then $c=0$. A sum $a+b+c=h\in H$ gives $a+b=h-c$, so weak Sidon supplies an opposite pair. At the singleton tag $u=1$, the ordered normalized histogram has exactly $3(n-1)$ entries. All other occupied bins hold clean triple necklaces, weighted 1, 3 or 6 according to multiplicity.

Let $C_{36}$ count unordered pairs of different clean necklaces with the same tag, one with a double and one without repetitions. Let $C_{66}$ count the corresponding pairs with six orderings on each side. Then
$$
 C_{36}=4A_5,\qquad C_{66}=3A_5+10A_6,\qquad C_{36}+2C_{66}=10(A_5+2A_6).
$$
To see this, partition a non-pairable zero sextuple into unordered halves of size three. Negate one half. The resulting two clean necklaces have equal signatures. Conversely, two necklaces of the same signature have a unique relative scaling that aligns their nonzero sums. Interchanging the halves changes the sextuple by the scalar $-1$. Distinct partitions of a fixed sextuple cannot give the same unordered necklace pair: aligned representatives differ by a common scaling, the sextuple's stabilizer is trivial, and reversal was identified. A sextuple with one double admits four partitions keeping the double together and three splitting it. Six distinct classes give ten partitions. Conversely, the triple and two-double exclusions forbid collisions involving a triple repetition or two doubled necklaces. Independent enumeration recovered $(C_{36},C_{66})=(4,133)$ in the order-64 counterexample and $(52,679)$ in the order-128 example.

Now let $m_u$ be the actual normalized *ordered* pair histogram. The sequence $S_j=\sum_u m_u u^j$ in $\mathbb F_p$ has minimum constant-coefficient recurrence degree exactly the number of occupied bins. Every occupied weight is between 1 and $n^2<p$. Applying a polynomial $P$ in the shift multiplies each exponential weight by $P(u)$, and the Vandermonde matrix on distinct bins is nonsingular. Thus an annihilator must vanish at every occupied bin, and the product of their linear factors is an annihilator. Cauchy-Schwarz and the actual energy identity give $n^5\le |\mathrm{supp}(m)|E_3$. The centered bound implies $E_3\le15n^3$, because $n$ divides $E_3$ and $n^6/p<n$. In particular a successful case needs recurrence degree at least **76,861,433,640,456,466**. The new [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/NormalizedTraceRecurrenceWidth.lean) verifies the minimum-degree theorem, actual energy inequality, and this production degree bound under the integer Wick ceiling. All six reported axiom sets, including the periodic-coefficient result below, are standard.

The necklace partition argument gives the sharper necessary degree **192,153,583,161,617,075**. The $D=(n^2+2)/6$ clean necklaces lose at most $C_{36}+C_{66}=7A_5+10A_6\le7(A_5+2A_6)$ distinct bins through collisions, since a bin holding $s$ necklaces loses $s-1\le\binom{s}2$. The singleton bin contributes one more. Substitute the required budget $A_5+2A_6\le2^{27}-1$. This sharper figure uses the written partition proof. The width statement concerns ordinary constant-coefficient recurrences for $S_j$; scalar recurrences for other sequences and algorithms using succinct representations are separate questions.

There is also an exact modular coefficient expression. Write $d=(p-1)/n$ and $A(Z)=\sum_{j=0}^d Z^j/(nj)!$ in $\mathbb F_p[Z]$. Then
$$
 E_3\equiv n^6\big(1+[Z^d]A(Z)^6\big)\pmod p,\qquad
 S_j=n^2(nj)![Z^j]A(Z)^3\quad(0\le j\le d).
$$
For the first identity, negate the three entries on the right and use the zero indicator $1-t^{p-1}$. Expansion and summation over the subgroup retain only exponent vectors all divisible by $n$; Wilson's theorem gives $(p-1)!=-1$. The second identity applies the same root filter to $(1+x+y)^{nj}$. The residue determines the *integer* $E_3$, since the first five entries determine the sixth and $n^5<p$ at both named primes. Direct truncation requires degree $2^{128}+192$ or $2^{129}+13$. Initial samples up to $L\le d$ can be batched by evaluating $\prod_{i=1}^n(X+i)$ at $0,n,\ldots,(L-1)n$, multiplying consecutive factorial blocks, and computing $A^3\bmod Z^{L+1}$ by polynomial multiplication. This produces short initial traces, while the degree bound above obstructs complete reconstruction by an ordinary short recurrence. The modular coefficient formulas were checked against literal triple counts at five small prime/group pairs.

Explicit binary powering in the normalized two-variable torus algebra has an independent quadratic intermediate: $(1+X+Y)^{n/2}$ already has $\binom{n/2+2}2=144115188881162241$ nonzero coefficients modulo $(X^n-1,Y^n-1,p)$. All its exponent pairs are distinct and each multinomial coefficient is nonzero since $n/2<p$. This is an obstacle to *materializing* the sparse convolution. An exact subquadratic scalar shortcut for the remaining coefficient, or a bound on the production $C_{36}+2C_{66}$, remains open. [Bostan–Gaudry–Schost on polynomial-coefficient recurrences and factorial blocks](https://doi.org/10.1137/S0097539704443793)

**Polynomial-coefficient recurrences on the finite coefficient window.** Let $D$ be the number of occupied nodes, all nonzero at these two primes. Suppose $\sum_{i=0}^r A_i(j)S_{j+i}=0$ for the first $D(b+1)$ offsets, where the $A_i\in\mathbb F_p[J]$ have degree at most $b<p$ and some $A_i$ is nonzero. Then $r\ge D$. Write the residual as $T_j=\sum_u m_u u^j Q_u(j)$, where $Q_u(J)=\sum_i A_i(J)u^i$. For the shift $E$, applying $E-u$ to $u^jQ(j)$ multiplies the shifted exponential by the finite difference $Q(j+1)-Q(j)$. Thus $\prod_u(E-u)^{b+1}$ kills $T$. This is a monic recurrence of order $D(b+1)$, so the initial zeros propagate to every offset. Choose a residue $a$ at which some $A_i(a)\ne0$, possible since $b<p$. At offsets $j=a+pk$ the coefficients are fixed and $u^{a+pk}=u^a u^k$. The Vandermonde equations for $k=0,\ldots,D-1$ force the nonzero polynomial $\sum_i A_i(a)X^i$ to vanish on all $D$ nodes.

At $n=2^{30}$ there are at most $n^2$ nodes. For any $r,b\le n^2$, $D(b+1)+r\le 2^{120}+2^{61}<2^{128}$. Both coefficient windows $0\le j\le(p-1)/n$ therefore contain enough offsets for this test, even after reserving the last $r$ terms for the shifts. Under the desired Wick bound the same degree floors above apply. The finite-window implication uses the written finite-difference proof. The new theorem `periodic_recurrence_degree` kernel-checks the all-offset implication with *arbitrary* coefficients depending on the residue of $j$ modulo $p$. [Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/NormalizedTraceRecurrenceWidth.lean)

## 2026-11-21 · Six-term relations with two pairs in fourth-root cosets

For the first named production prime, all **2,147,483,643** projective signatures of clean triples having two entries in one coset of the fourth roots of unity are distinct and avoid zero and one. The third entry ranged over the whole order-$2^{30}$ subgroup. The exact GMP run reported `duplicate_tags=0 excess_field_values=0 zeros=0 ones=0`; low 64-bit limbs were already distinct. The second named prime has now completed the same scan with the identical output. Both fields therefore pass. Independent replay with `con-leche --verified` accepted 20,843 declarations covering the numerical-loop reduction, two-pair theorem, rectangle completion and pairing restrictions.

Write $H=\mu_n$, $i=g^{n/4}$. Up to scaling, the two rows are $\{1,1,x\}$ for $x\ne-1$ and $\{1,i,x\}$ for $x\notin\{1,-1,i,-i\}$. A repetition uniquely selects its normalization (unless all three entries coincide, with the same normalization). For a clean triple of three different elements, two directed quarter-turn edges would force opposite entries in the fourth-root coset. Hence each second-row orbit is represented exactly once. Opposite-pair triples form one additional signature and have uncancelled sum in $H$. The focused Lean kernel checked coverage, the implication from the literal two integer exponent loops to the field hypotheses, and the consequent pairing theorem for an actual zero sum. These three generic implications use only the standard axioms. The large numerical signature comparisons are external exact computations. An independent control enumerated the unordered triples over $\mathbb F_{97}$ with $n=16$ and canonicalized their translates: its 27 clean representatives had six signature values with multiplicities $2,7,4,6,5,3$, agreeing with the verifier on 21 excess copies and two unit signatures. [Lean reduction](../../../ArkLib/Research/ProximityGap/Frontier/QuarterPairTripleSignatures.lean) · [GMP scan](../../../scripts/probes/probe_sponsor_quarter_pair_triples.cpp)

At a passing field, a non-pairable six-term relation can contain at most one disjoint pair from a common fourth-root coset. In the six-distinct-antipodal-class case it uses at least five fourth-root cosets. In the five-class case its four non-repeated entries lie in pairwise different fourth-root cosets. These restrictions follow by splitting two disjoint pairs between the two triples, negating one side and applying the collision theorem. For the family of ordered triples with such a pair, the number of represented sums is $n(2n-4)=2305843004918726656$, the number of ordered triples is $n(12n-32)=13835058020922425344$, and the contribution to ordered sixth energy from comparisons in which **both** triples are in the family is $n(9n^2+27n-152)=11141460384697302935268229120$. Per common scale, one clean representative has weight one, $n-2$ have weight three, $n-4$ have weight six, and the singleton signature has weight $3(n-1)$. Comparisons with triples outside the family remain open.

## 2026-11-21 · A conditioned third moment for the second-prime rate-sixteenth MCA threshold

At $n=2^{30}$, $k=2^{26}$ and the second named prime, the operational supremum now satisfies **$647627102/n\le\delta^*\le715827882/n$**. This improves the lower endpoint by 794 Hamming steps. At $e=647627101$, take $2n+1$ purported bad scalar witnesses. Conditioning on one common coordinate of 852229447 witnesses lowers the noncollinear triple root cap by one and forces a secant core of at least 172000000 sites. Every point outside it has at most $k-1$ agreements on those sites. Applying separate cubic tangents on this set and its complement gives a third-moment excess of more than 10827 above the small-line upper bound. Three secants with cores of size at least 350093427 follow, covering all witnesses and falling short of the budget violation. The pinned Lean kernel checks the entire unconditional operational bracket, including extraction from actual bad-scalar witnesses, three-line coverage, the cardinality budget and passage to the named code’s real supremum. The threshold theorem uses only the standard axioms. [Proof and scope](../../../docs/research/proximity-gap/second-prime-conditioned-cores.md) · [Incidence proof](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeConditionedIncidence.lean) · [Operational theorem](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeConditionedThreshold.lean) · [Cubic certificates](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeConditionedCubic.lean) · [Exact verifier](../../../scripts/probes/probe_second_prime_core_conditioning.py)

At the last unresolved predecessor $e=715827881$, any overbudget witness family can have at most **one secant containing 186 selected points**. For two such secants, applying three tangents according to membership in neither, one or both cores gives a margin exceeding 2233 over the small-line bound. The resulting further large cores contradict the three/four/five-head determinant and packing inequalities. Separately, every overbudget family must have **affine dimension at least seventeen** in the space of points $(\gamma,P_\gamma)$. Fifteen successive coordinate-hyperplane cuts in dimension at most sixteen force successively larger secants and the same five-core contradiction. These two restrictions do not require that all witnesses belong to previously chosen high-core heads. The unrestricted endpoint remains open.

## 2026-11-21 · A prime-averaged sixth-moment bound at the fifth-power scale

Let $n\ge2$ be a power of two, $H_p=\mu_n(\mathbb F_p)$ for $p\equiv1\pmod n$, and $E_0=15n^3-45n^2+40n$. For **every finite set of such primes**, without any repeated-entry tests,
$$
 \sum_p \big(E_3(H_p)-E_0\big)\log p\ \le\ \tfrac12 n^6\log6.
$$
The [previous FS6 count](../../../ArkLib/Research/ProximityGap/Frontier/_FS6AlmostAllPrimesWickRung.lean) bounded the number of Wick failures beyond $P$ by order $n^5\log n/\log P$. The new bound costs order $n^4/\log P$.

**Proof.** Take every ordered sextuple of exponents modulo $n$, with positive word polynomial $F(X)=\sum_{j=1}^6X^{e_j}$. Negating one half identifies zero words with equalities of two triple sums. For a primitive complex root $\zeta$, the words with $F(\zeta)=0$ are precisely the pairable words, since $\Phi_n=X^{n/2}+1$. They vanish at every split prime. Their number is $E_0$. For any remaining word its norm $N_F=|\prod_{u\in(\mathbb Z/n)^\times}F(\zeta^u)|$ is a positive integer. For a split prime $p$ let $r_p(F)$ count the primitive field roots where $F$ vanishes. Multiplication by $F$ on $\mathbb Z[X]/(\Phi_n)$ has determinant of magnitude $N_F$ and reduces to a diagonal operator in the evaluation basis modulo $p$. It has nullity $r_p(F)$, so Smith normal form gives $p^{r_p(F)}\mid N_F$. Thus $\sum_p r_p(F)\log p\le\log N_F$. At *each* primitive field root, the full exponent set parametrizes $H_p$ bijectively. Summing over the non-pairable words gives exactly $\sum_F r_p(F)=\varphi(n)(E_3(H_p)-E_0)$. This uses multiplicities of split places and allows a word to vanish at several places. [Determinant divisibility](../../../ArkLib/Research/ProximityGap/Frontier/_G87CoverageDivisibility.lean)

For each complex primitive root consider all $n^6$ word sums $z=F(\zeta^u)$. Their squared magnitudes sum to $6n^6$ by independence of the six coordinates and the zero sum of a complete set of roots. For $z\ne0$, the tangent bound $2\log|z|\le\log6-1+|z|^2/6$ follows from $\log t\le t-1$. Assign a zero word log contribution zero. It satisfies the same bound since $\log6>1$. Summing over words and embeddings gives $\sum_F\log N_F\le\varphi(n)n^6\log6/2$ and cancels the factor $\varphi(n)$ from the modular incidences. Lean checked the literal six-word logarithmic bound for an arbitrary primitive complex root, its exact quadratic mean, and the finite production arithmetic below. The modular-root count and its combination with the mean are a written proof. [Lean certificates](../../../ArkLib/Research/ProximityGap/Frontier/CyclotomicMeanLogMass.lean)

At a prime failing $E_3(H_p)\le15n^3$, the excess is at least $45n^2-39n$, since scaling the first coordinate freely makes both energies multiples of $n$. Hence the number of failures among **all split primes $p\ge P$** is at most $n^6\log6/[2(45n^2-39n)\log P]$. Setting $n=2^{30}$ and $P=2^{158}$ gives the certified rational upper bound **241669527060695186377734665249132**, using $6^{41}<2^{106}$. An independent exact enumeration over all possible split exceptions at $n=2,4,8,16$ counted $1,2,7,57$ primes with positive excess, respectively. It checked the split-place incidence multiplicities against direct ordered triple histograms at every such prime. [Independent verifier](../../../scripts/probes/probe_cross_prime_sixth_mass.py)

For growing dyadic $n$, the prime number theorem of Thorner–Zaman (Corollary 3.1, formula (3.2), fixed radical $2$) gives total split-prime logarithmic mass $(1+o(1))X/\varphi(n)$ in $(X,2X]$ for $X=Cn^5$ and fixed $C>0$, and also for $X=n^\beta$, $\beta>5$. Indeed $X/\varphi(n)$ exceeds $(2X)^{7/12+\epsilon}$ for some fixed $\epsilon>0$ in each case. Thus the **upper limiting fraction of Wick failures at $X=Cn^5$ is at most $\log6/(180C)$**. It tends to zero at every fixed $\beta>5$. This supplies a fifth-power-scale family result without assuming GRH. It leaves the sixth-energy values of the two particular production primes unresolved. [Thorner–Zaman paper](https://arxiv.org/abs/2108.10878) · [Do Duc–Leung–Schmidt on norm methods for cyclotomic numbers](https://arxiv.org/abs/1903.07314)

## 2026-11-21 · Multiplicative rectangles and a complete order-64 implication

Suppose the four entries $1,r,q,rq$ of a zero-sum sextuple are in $H=\mu_n$ and $r,q\ne-1$. Their sum is $(1+r)(1+q)$. Write $P(x)=(1+x)^n$. A completion by two negative roots exists exactly when $P(r)P(q)=P(s)$ for some $s\in H$ with $s\ne-1$. In one direction normalize the last two roots by their first entry. In the other, the needed first entry is $(1+r)(1+q)/(1+s)$, whose $n$-th power is one. Four of the six entries in a paired relation must already contain an internal opposite pair. In odd characteristic the possible diagonals here are $q=-r$ or $rq=-1$. A completion along either diagonal pairs by the weak Sidon condition. Three pairs having the same ratio force ratio $-1$ by the doubled-sum exclusion and $(1+r)(a+b+c)=0$. The implications for completion, necessary diagonals, and the latter three-pair conclusion passed both the Lean kernel and the independent checker. [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/SixthMomentMultiplicativeRectangle.lean)

At **every prime congruent to one modulo 64** the centered unit sixth-moment bound holds if the order-64 subgroup passes all three repeated-entry exclusions, the fourth-root-pair signature test and the nontrivial-rectangle exclusion. This follows by testing every exception from the complete norm classification. Of the 32 exceptions satisfying the three repeated-entry exclusions, 24 also pass the fourth-root-pair test. Exactly one passes the rectangle test, namely 518017, and none pass both. Each rectangle test compared the projective criterion independently with membership of the actual product in the full set of pair sums. The two stronger tests separately remain insufficient. For instance at 518017, the normalized rectangle count is zero, but $A_5=2$, $A_6=6$, the orbit budget is 13, and $E_3=4072960$. At 81818497 the fourth-root-pair test passes and the sixth bound still fails. The all-primes conclusion is a mathematical covering argument with exact external finite checks at order 64. Its quantifier does not extend to larger subgroup orders. [Classification and both tests](../../../scripts/probes/probe_order64_sixth_moment_classification.py)

**An independent rank proof strengthens the finite bound.** On the free module with basis $(\mathbb Z/n)^5$, let $U_i$ shift the $i$th coordinate and $M=I+U_1+\cdots+U_5$. Put $D=n^5$. Over $\mathbb C$ and each split $\mathbb F_p$, tensor products of the one-coordinate Fourier eigenbases diagonalize $M$. The eigenvalues are $1+x_1+\cdots+x_5$ on the full grid of $n$th roots. Normalizing the first of six entries to one shows the two nullities are $E_0/n$ and $E_3(H_p)/n$. Choose a nonzero integer minor $B$ of order $k=D-E_0/n$, the rational rank. Its rank modulo $p$ is at most $D-E_3(H_p)/n$, hence its determinant has at least $(E_3(H_p)-E_0)/n$ factors of $p$ by Smith normal form. Every row of $M$ has six distinct unit entries, so every restricted row of $B$ has squared Euclidean norm at most six. Hadamard gives $|\det B|\le 6^{k/2}$. A single integer minor works for all split primes simultaneously. It follows that
$$
 \sum_p (E_3(H_p)-E_0)\log p\ \le\ (n^6-E_0)\log6/2 .
$$
This argument also applies to any even $n$ when $E_0$ is taken to be its actual complex third energy. At the production $n=2^{30}$ it lowers the certified rational cap on Wick failures above $2^{158}$ to **241669527060695186377734662320845**. The minor construction is a written proof. [Hadamard in Lean](../../../ArkLib/Research/ProximityGap/Frontier/_G86HadamardSupportSix.lean) · [Refined arithmetic certificate](../../../ArkLib/Research/ProximityGap/Frontier/CyclotomicMeanLogMass.lean)

## 2026-11-21 · More than 99.996% of split primes at the production scale satisfy the unit sixth-moment bound

Take $n=2^{30}$ and all primes $2^{158}<p\le2^{159}$ with $p\equiv1\pmod n$. More than **one minus one in 25,000** satisfy the stronger uncentered bound $E_3(\mu_n(\mathbb F_p))\le 15n^3$. There are more than $2^{122}$ such primes. In **every** interval $(a,a+2^{144}]$ contained in that band, there are more than $2^{106}$ such primes. In particular this holds in each of the 16,384 consecutive intervals of that width. This counts production-size fields at the actual length. A named field still needs an individual proof.

Let $w(S)=\sum_{p\in S}\log p$. Any prime with $E_3>15n^3$ costs more than $45n^2-40n$ units of the excess above the pairable baseline. The preceding aggregate determinant bound, together with $\log 6<1.799$, gives $w(B)<2^{120}/50$ for the bad primes $B$ of any subinterval. For all endpoints $2^{158}\le x\le2^{159}$ use Corollary 1.1, equation (3), of Ethan Simpson Lee with $q=n$, $a=1$, and $x_0=e^{30}$. The all-character Dirichlet GRH premise is the statement independently kernel-checked in the linked MIT verification. The selected table row has $a_4=5.66833$ and $a_5<0$. Since $\log x<111$, $\log q<21$, $\pi>3$ and $\sqrt{x}\le2^{80}$, the absolute error in $\theta(x;n,1)-x/2^{29}$ is less than $15\cdot111\cdot2^{80}<2^{91}$. The full prime mass exceeds $2^{129}-2^{92}$, and the mass on the shorter window exceeds $2^{115}-2^{92}$. Every prime weight is between 109 and 111. Removing the exceptional mass and dividing by 111 proves the two count bounds. The same inequalities give $25000\,|B|<|P|$ for the whole band. [Published explicit AP theorem](https://doi.org/10.1093/qmath/haad031) · [Dirichlet GRH statement and independent checks](https://math.mit.edu/~drew/grh/)

The Lean file checks the error estimate from Lee's stated inequality, the exception-weight conversion, the finite-set cardinality arguments and the constants with only standard axioms. The analytic prime-counting theorem is applied from the paper, and the determinant-to-energy identification uses the written proof in the preceding entry. There is no single Lean theorem here importing both of these external results. [Finite-set and numerical proof](../../../ArkLib/Research/ProximityGap/Frontier/SplitPrimeSixthDensity.lean)

In the first such short window $(2^{158},2^{158}+2^{144}]$, the budget $B=\lfloor p/2^{128}\rfloor$ lies between $2^{30}$ and $2^{30}+65535$ inclusive (the upper endpoint is composite). Thus more than $2^{106}$ fields simultaneously satisfy the sixth bound and have the exact rate-sixteenth first bad Hamming count $\lfloor B/2\rfloor$ from the independently checked budget curve. [Rate-sixteenth threshold theorem](../../../ArkLib/Research/ProximityGap/Frontier/_TwoLineSpikeThreshold.lean)

## 2026-11-21 · Simultaneous fourth, sixth and eighth moments in the production band

For $n=2^{30}$ and the split primes in $2^{158}<p\le2^{159}$, more than $469/470$ satisfy all three inequalities
$$
 E_2=3n^2-3n,\qquad E_3\le15n^3,\qquad E_4\le106n^4 .
$$
More than $7/12$ satisfy the first two and the tighter $E_4\le(105+1/200)n^4$. In every subinterval of width $2^{144}$ contained in the band, more than $2^{103}$ split primes satisfy the first two and $E_4\le210n^4$. These finite-window statements use the same explicit prime supply as the preceding entry. In the first short interval the common fields also satisfy the existing exact rate-sixteenth list-of-scalars threshold.

For any $r\ge1$ the integer operator $I+U_1+\cdots+U_{2r-1}$ on $(\mathbb Z/n)^{2r-1}$ gives the same maximal-minor proof, replacing the row norm by $\sqrt{2r}$. Thus $\sum_p(E_r-E_r^0)\log p\le (n^{2r}-E_r^0)\log(2r)/2$, where $E_r^0$ is the complex energy. Every positive excess is a multiple of $n$. At $r=2$, any failure of the exact identity costs at least $n$, so its exceptional log weight is below $n^3$. At $r=3$ the unit threshold has exceptional weight below $n^4/50$. At $r=4$ the pairable baseline is at most $105n^4$ by the 105 pairings of eight entries. Thus exceeding $(105+1/q)n^4$ costs at least $n^4/q$, giving exceptional weight below $1.04q n^4$ because $\log8/2<1.04$. A union bound and the uniform weights $109<\log p<111$ give the stated counts for $q=1,200,1/105$ respectively. The mass-to-count arithmetic for all three cases passed Lean 4.35 with standard axioms. [Joint finite-set certificates](../../../ArkLib/Research/ProximityGap/Frontier/SplitPrimeJointMoments.lean)

The exact eighth-moment baseline is $105n^4-630n^3+1435n^2-1155n$. At threshold $105n^4$, bounding failure solely from the displayed minor norm yields an exceptional-weight allowance approximately 3461 times the full prime mass in this band; that argument does not establish the unit eighth-moment threshold. [Exact complex count](../../../ArkLib/Research/ProximityGap/Frontier/CharZeroEnergyFourExact.lean)

## 2026-11-21 · Exact rate-half MCA threshold for a production-length prime field

For $n=2^{30}=4h$, $k=n/2$, and any $n$ distinct evaluation points, the number of MCA-bad scalars at $h-1$ errors is at most **268,435,458**. At $h$ errors two polynomial pairs give **536,870,914** distinct bad scalars. Thus at $128$-bit security the first bad error count is **268,435,456** for every field with $268435458\le\lfloor |F|/2^{128}\rfloor\le536870913$. This includes the new smooth-domain instance $p=91343853369979269099964682909737195747164553217=17179869379\cdot2^{122}+1$, whose budget is one above the lower endpoint. The prime $91343853062927602073649116268957764822404956161$ attains the lower endpoint exactly. The earlier integral BCHKS numerator at this predecessor was 357,913,945. The designated primes whose budgets are $n$ and $2n$ have separate threshold questions.

The new upper bound is a written proof for arbitrary received pairs. More than $e+1$ decodable folds force the whole syndrome pencil to have a generic apolar locator $D$ of bidegree $(l,r)$, with $r\le e=h-1$. Its moment functional gives a section $W$ of degree $r-(d-2r+2)l\ge0$ on $D$, where $d=n-k-1$. At every bad scalar $\gamma$, the product of $W$ with the domain vanisher $K$ is zero on the entire locator fiber. Dividing $W^3K$ by the parameter factors gives a section of bidegree $(3l+3-M,n+3(r-2-d))$ on $D$. The second degree is strictly less than $r$. The restriction sequence on the product of projective lines therefore requires $M\le3l+3\le h+2$ unless the locator is fixed on the domain, in which case at most $r$ scalars are bad. This covers nonreduced fibers, proportional pencils, and zero specializations. The two-line failure at the next error count agrees with the repository's bisimplex theorem. [Complete proof and fields](../../../docs/research/proximity-gap/rate-half-apolar-predecessor.md) · [Elementary polynomial proof](../../../docs/research/proximity-gap/rate-half-apolar-polynomial-proof.md) · [Lean prime and failure certificates](../../../ArkLib/Research/ProximityGap/Frontier/RateHalfApolarBudget.lean) · [Independent divided-polynomial proof](../../../docs/research/proximity-gap/rate-half-apolar-witness.md)

Lean now verifies the affine syndrome pencil, reduction of the actual received-word syndrome to the errors of a neighboring polynomial under arbitrary coefficient extension, generic divided-locator nonvanishing from preceding-degree injectivity, and the domain-vanisher identity in the full locator quotient, including repeated roots. A second checked module proves the sliding Hankel-minor identity, derives the nonvanishing initial minor from rectangular injectivity, and bounds $(d-2r+2)l$ by $r$ from the locator recurrence in a full-degree coprime chart. It also proves existence of two such chart points disjoint from a prescribed finite set. The formal MCA event now yields one sparse error support for all specialized Vandermonde moments through degree $n-k-1$. A nonzero polynomial matrix-kernel vector over the finite alphabet now lifts to an algebraically closed extension and admits a primitive representative that is nonzero on every affine parameter fiber. The composed theorem now starts with the MCA event and produces a least-degree primitive family over the algebraically closed extension, injective preceding catalecticants, and two coprime full-degree chart specializations. Lean also verifies binary-form projective coordinate change at every bounded degree, preservation of the sparse error support and all moments, equivalence of the transformed apolar conditions, and preservation of preceding-kernel injectivity. The top and bottom transformed coefficients equal the two chart evaluations up to sign. The fully composed kernel theorem now starts with actual bad RS line parameters and returns the primitive least-degree family and $(d+2-2r)\deg_T(f)\le r$ for positive $r$. [MCA through the determinant degree bound](../../../ArkLib/Research/ProximityGap/Frontier/ApolarMinimalDegree.lean) · [Moment/functional equivalence](../../../ArkLib/Research/ProximityGap/Frontier/ApolarMomentCoordinates.lean) · [Projective covariance](../../../ArkLib/Research/ProximityGap/Frontier/ApolarCoordinateTransport.lean) [MCA-to-moments proof](../../../ArkLib/Research/ProximityGap/Frontier/ApolarMcaSyndrome.lean) · [Primitive geometric family](../../../ArkLib/Research/ProximityGap/Frontier/ApolarPrimitiveKernel.lean) [Hankel minors and chart selection](../../../ArkLib/Research/ProximityGap/Frontier/ApolarHankelMinors.lean) [Kernel-checked local algebra](../../../ArkLib/Research/ProximityGap/Frontier/ApolarDividedLocator.lean)

A separate structural result shows that at least **44,739,243** points of any putative family of $e+2$ bad scalar witnesses lie on no line carrying eight selected points, on either named prime. Lean checked the bound of at most four such lines directly on general rich witness families. The count of points outside them also uses the published Corvaja–Zannier subgroup-curve bound. [Rich-line proof](../../../docs/research/proximity-gap/rate-half-predecessor-rich-lines.md) · [Lean incidence theorems](../../../ArkLib/Research/ProximityGap/Frontier/RateHalfPredecessorRichLines.lean)

The density calculation now terminates in the actual filtered set of primes and the repository's ordered triple-sum energy of the subgroup of $2^{30}$-th roots. The theorems `ProductionSplitPrimeSixth.full_band` and `short_window` take the explicit analytic prime-counting inequality and the aggregate determinant inequality as arguments. The pinned kernel verified both; independent `con-leche --verified` accepted the 28,171-declaration export of their dependencies. [Concrete prime-set and energy endpoint](../../../ArkLib/Research/ProximityGap/Frontier/ProductionSplitPrimeSixth.lean)

## 2026-11-21 · Sharp arbitrary-domain predecessor, alternate production threshold, and smooth-domain component bound

At $n=4h$, $k=2h$, $e=h-1=3l$ and $l\ge2$, the largest possible number of MCA-bad scalars at $e$ errors over arbitrary evaluation domains and fields is **$e+3=h+2$**. In the apolar bound, $W^3K/S$ has coordinate degree $3r-2e-5<r$; a negative parameter degree forces the section to vanish by the divisor ideal sequence. Thus $M\le3(l'+1)\le e+3$ on a moving locator. The complementary finite-flat projection gives an independent exclusion of $e+4$. At equality exactly $3M$ sites support the bad fibers, with $l$ incidences each.

For the matching lower result choose three cosets of $\mu_{3(l+1)}$ inside the evaluation set. Each of their $3(l+1)$ different cube values supplies the locator $f_t=(X^{3(l+1)}-t^{l+1})/(X^3-t)$ of degree $e$. For domain vanisher $V$, use the polynomial-quotient rows $[V/X^e]_+$ and $-[V/X^{e+3}]_+$. On the complement of the roots of $f_t$ the mixed codeword is $-t^{l+1}[ (V/f_t)/X^{e+3}]_+$ of degree at most $k-1$. The second row has exact degree between $k$ and the witness size minus one; the root bound excludes a joint explanation. An exhaustive RS$(64,32)$ check over $\mathbb F_{73}$ gave exactly **18** bad scalars at 15 errors. [Proof](../../../docs/research/proximity-gap/cubic-apolar-sharpness.md) · [All 73 scalar decisions](../../../scripts/probes/probe_cubic_apolar_witness.py)

At the production length, the prime **91343852673653315610116111617434743158930931713** has budget $h+1$ and supports the three requisite core cosets. At $h-2$ errors the generic locator degree inequality gives $l'\le\lfloor(h-2)/5\rfloor$ and hence the universal bound $M\le h-1$. The explicit non-subgroup domain therefore has exact first bad Hamming count **268435455** and operational supremum **$268435455/1073741824$** at 128-bit security. Lean checked that the cubic vanisher identity and its complementary roots imply the repository’s actual Reed–Solomon MCA event at radius $e/n$. It also checked primality, the budget and the three distinct cosets. The uniform coset enumeration and geometric upper bound are written proofs. [MCA event](../../../ArkLib/Research/ProximityGap/Frontier/CubicApolarEvent.lean) · [Production certificates](../../../ArkLib/Research/ProximityGap/Frontier/CubicApolarWitness.lean)

On either designated smooth production domain, an apolar pencil with $M\ge e+2$ must have **parameter degree at least 466034 on every geometric irreducible component**; there can be at most 191 components. Restriction of the unit $W$ gives bidegree $(a,3a)$. The normalized off-diagonal fiber product has equal coordinate projection degrees on each component. Its multiplicatively dependent images that meet $H^2$ therefore come from dyadic deck transformations; all remaining images obey the function-field gcd bound. Riemann–Hurwitz on ordered unequal sheet pairs and Hölder yield a contradiction whenever $2304a\le n$. In particular a cubic rational map, even after projective changes on the domain, cannot realize the general-domain construction on $\mu_n$. The component-count proof is written; the cutoff inequalities were separately kernel-checked. The possible large-degree components on the smooth domains remain unresolved. [Argument and hypotheses](../../../docs/research/proximity-gap/cubic-apolar-sharpness.md) · [GCD theorem](https://doi.org/10.4171/JEMS/409)

Keeping the actual ramification in the same fiber-product argument gives a genus floor valid even for the largest possible component. For parameter degree $a$ and normalization genus $g$, every high-count component over either designated smooth subgroup satisfies **$6g>8388593a$**. The sum of the normalization genera is at least **125099765486935**. This excludes low-genus parametrizations at every degree. [Proof](../../../docs/research/proximity-gap/cubic-apolar-sharpness.md) · [Finite arithmetic](../../../ArkLib/Research/ProximityGap/Frontier/CubicApolarWitness.lean)

### A unified bound through unique decoding and the exact quarter-rate endpoint

For all distinct evaluation domains with $1\le e\le(n-k)/2$, let $S=n-k+1-2e$ and $m=1+\lfloor(n-e)/(n-k+1-e)\rfloor$. The unrestricted MCA numerator is at most $\max(e+1,m(1+\lfloor e/S\rfloor))$. This follows by using the section $W^mK/S(T)$, with $S(T)$ the bad-parameter vanisher, and the same bidegree argument. When $n-k=2a$, $a\ge2$, $k\ge2$ and $3k\le n+2$, it proves the exact numerator $e+1$ for all $e<a$ and $2a+2$ at $e=a$. The two-line construction attains the latter on arbitrary domains. At production rate one quarter, the new endpoint upper bound matches the prior construction at **805,306,370** bad scalars. BCHKS already supplied the sharp predecessor upper bound.

At $n=2^{30}$ the prime $91343853062927602073649116268957764822404956161$, with budget 268435458, has exact first bad Hamming counts **268435456, 268435458, 268435458, 268435458** for rates $1/2,1/4,1/8,1/16$. At the additional prime $137015778580855056324475321314283763769844695041$, with budget 402653184, those counts are **268435456, 402653184, 402653184, 402653184**. Each row uses a single smooth subgroup of order $2^{30}$. The first row requires the sharpened half-rate predecessor bound. The second row's threshold also follows from the earlier adjacent terms, although the new proof determines the exact quarter endpoint numerator. Lean verified the additional prime, its budget and generator, and the quarter-rate bad endpoint. [Uniform proof and threshold table](../../../docs/research/proximity-gap/apolar-unique-range-all-rates.md) · [Quarter field and lower bound](../../../ArkLib/Research/ProximityGap/Frontier/RateQuarterApolarBudget.lean)

Lean now also derives a nonzero polynomial apolar locator from the actual MCA event on any Reed–Solomon domain with more than $e+1$ bad scalars, and proves interpolation of the fiber quotient over arbitrary integral coefficient algebras. All quoted module audits have only standard axioms. The global safe-side assembly remains under development. [Actual MCA to polynomial kernel](../../../ArkLib/Research/ProximityGap/Frontier/ApolarPencilExtraction.lean) · [Polynomial interpolation](../../../ArkLib/Research/ProximityGap/Frontier/ApolarFiberInterpolation.lean)

## 2026-11-21 · Three lower-rate operational thresholds at the boundary prime

For the smooth length-$2^{30}$ Reed–Solomon code over $p=91343853062927602073649116268957764822404956161$, every dimension $1\le k\le2^{28}$ has exact 128-bit MCA operational supremum **$268435458/1073741824$**. This includes rates $1/4,1/8,1/16$. At 268435457 errors the pairwise agreement bound gives at most 268435458 bad scalars for every received pair, exactly the field budget. At 268435458 errors the universal spike supplies 268435459 bad scalars. The Hamming step theorem gives the full real good-radius interval $0\le\delta<268435458/1073741824$ for every positive interleaving width. All five audited Lean declarations passed with only standard axioms. [Pairwise agreement bound](../../../ArkLib/Research/ProximityGap/Frontier/RateQuarterPairOverlap.lean) · [Operational threshold](../../../ArkLib/Research/ProximityGap/Frontier/BoundaryLowerRates.lean)

The coordinate and parameter reversal identities for the divided syndrome now check in Lean over rings with nilpotents, so repeated locator roots are covered. Comparing the two reciprocal coordinates bounds the remaining coordinate degree. Comparing the two reciprocal parameters then forces the interpolation remainder to vanish at negative twist. The formal chart comparison takes the cleared congruences as hypotheses. For the two explicit near-boundary smooth primes, Lean also checks the operational rate-half threshold, its real-radius predicate and positive interleavings given the single predecessor count. The attack at one quarter has no count hypothesis. [Divided reversal](../../../ArkLib/Research/ProximityGap/Frontier/ApolarDividedReversal.lean) · [Chart comparison](../../../ArkLib/Research/ProximityGap/Frontier/ApolarReciprocalCharts.lean) · [Operational threshold](../../../ArkLib/Research/ProximityGap/Frontier/RateHalfApolarThreshold.lean)

A shorter count avoids reciprocal charts when the field budget is at least 357,913,942 at rate one half. From the generic minimal locator remove all factors at fixed domain coordinates, with their generic multiplicities. Call their product g, their distinct support size c, and the remaining degree r'. The remaining locator q is minimal for the pencil λ(g·) through degree d−deg g: a lower apolar form would multiply by g to contradict minimality of the original locator. The determinant degree bound gives (d−2r+deg g+2)l≤r'. For r'>0 the square moment determinant of order r' is nonzero and has parameter degree at most r'. At a bad t its rank is at most the number of actual errors outside g. Gaussian elimination over the local parameter ring gives vanishing order at least the rank deficit (or use constant column operations and determinant multilinearity). Summing orders bounds the sum of deficits by r'. Each remaining domain site occurs in at most l specialized locators since q(T,x) is a nonzero polynomial; every outside error is such a root. Therefore r'(M−1)≤(n−c)l and M≤1+n/3 at the rate-half predecessor. If r'=0 use the fixed-support branch. This is a written bound sufficient for the 402653184-budget prime in the table; the sharper 268435458-budget field still needs the sharper proof.

The fixed-locator branch now checks directly on the actual scalar moment recurrences over any extension of the evaluation field. Interpolation isolates each nonzero error weight at a root of the fixed locator. Its root complement is a common agreement core. Two distinct bad scalars determine a shared pair of polynomials there, and the fresh agreements bound the number of selected bad scalars by the locator degree. A zero-degree locator rules out even a two-scalar genuinely bad family. All three audited theorems use only the standard axioms. [Fixed-support proof](../../../ArkLib/Research/ProximityGap/Frontier/ApolarFixedSupport.lean)

## 2026-11-21 · Coefficient variation forced by the dyadic evaluation subgroup

At rate one half and $e=2^{28}-1$, a putative locator with more than $e+1$ bad parameters must vary its normalized coordinate coefficients over a wide range of exponents. At the boundary field, at most $l=e/3$ bad fibers can have fixed normalized leading coefficients above $v$ and fixed normalized trailing coefficients below $u$ if $v-u\le165191046$. The corresponding cutoffs at the first and second designated primes are **166497938** and **167139054**. Newton identities give long equal positive and negative power-sum intervals. Parseval and a split cyclotomic norm lift those equalities to identical signed occupancies of every antipodal pair. The fibers have odd size, so a shared signed occupancy pattern forces a common coordinate. Its parameter degree limits the subfamily to $l$. This excludes every separated polynomial or Laurent locator $A(X)-R(T)X^j$ at these three smooth domains, including high-genus cases. The norm step is a written proof. Lean checks the common-site obstruction, its parameter-degree bound and all three numerical comparisons. [Proof](../../../docs/research/proximity-gap/cubic-apolar-sharpness.md) · [Lean](../../../ArkLib/Research/ProximityGap/Frontier/ApolarAntipodalFiber.lean)

## Arbitrary evaluation domains · multiplicity of failed interpolation checks

For any finite field, any injective evaluation domain of length n, and any received pair, suppose every eligible agreement set has at least t>0 coordinates. If M is the number of affine-line MCA-bad scalars for the dimension-k Reed–Solomon code, then **M·choose(t−1,k) ≤ choose(n,k+1)**. This counts the literal MCA event, including received pairs that already admit some joint agreement. The bound applies to every smooth prime-field domain.

Fix a coordinate x in a witness S on which the second row fails interpolation. Each k-subset T of S minus x determines a failed (k+1)-check. If the row fails on T plus x, use that set. Otherwise choose a failure y of its unique fitted codeword and use T plus y. In the second case two different omitted positions would force the two fitted codewords to agree on x and the other k−1 positions, hence coincide on the whole check. This proves injectivity. Checks produced for distinct bad scalars are disjoint because subtracting two interpolants on the same check would supply a second-row interpolant there. The density factor is sharp for a witness with one erroneous coordinate. At t=k+2 the resulting uniform ceiling is floor(choose(n,k+1)/(k+1)). For fixed positive code rate and a fixed positive error fraction, the quotient can still be exponential in n. The full prime-field proximity gap remains open. Both counting declarations passed focused Lean verification with only propext, Classical.choice and Quot.sound. [Circuit density](../../../ArkLib/Research/ProximityGap/Frontier/CircuitDensity.lean)

## Prime-field line MCA at fixed capacity slack

The earlier exact list thresholds for particular codes do not determine the general prime-field MCA radius. The canonical DKT capacity theorem does handle every prescribed domain without a character-sum estimate. For fixed slack g > 0 and n ≥ N(g), its line bound at radius 1 − k/n − g is C(g)n^(d(g)+1)/p. In a prime field an evaluation embedding gives k ≤ n ≤ p, so the characteristic condition follows. The affine-space version has denominator p−1 independently of the number of directions.

[PrimeFieldCapacityGap.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrimeFieldCapacityGap.lean) now specializes the theorem to every prime-field domain and derives the 128-bit line guarantee at every smaller radius when 2^128 C(g)n^(d(g)+1) ≤ p. Both declarations and the three underlying capacity declarations passed the Lean kernel axiom audit with only propext, Classical.choice and Quot.sound. This is a sufficient field-size test. It does not identify the first failing radius or supply the tighter exceptional counts needed when p/2^128 is only of order n. [DKT paper](https://eprint.iacr.org/2026/2056)

The rank bound can now be checked without determinant multiplicities. Lean selects a full square minor of the preceding injective catalecticant and a parameter where the minor is regular. After normalizing there, kernels at distinct parameters belong to distinct eigenspaces of one linear map. Their total dimension is at most the matrix size. The verified counting theorem then combines sparse error moments, ordinary polynomial root counts and both orders of incidence counting to give $|S|r'\le |H'|l+r'$. The competing fixed branch now cancels an arbitrary nonzero scalar parameter factor in the polynomial moment equations before applying the code-level bound. [Eigenspace and incidence count](../../../ArkLib/Research/ProximityGap/Frontier/ApolarPencilNullity.lean) · [Sparse moment matrix](../../../ArkLib/Research/ProximityGap/Frontier/ApolarSparseRankBound.lean) · [Constant quotient on actual errors](../../../ArkLib/Research/ProximityGap/Frontier/ApolarFixedPencil.lean)

### DEEP transfer from scalar list size to MCA on an arbitrary finite-field domain

For an injective evaluation map of size $n$ into a field of size $q$, suppose a received word has at least $L+1$ Reed–Solomon codewords of dimension $k+1$ at $t>k$ agreements. If $k\binom{L+1}{2}<(q-n)(L+1-B)$, there is a stack with more than $B$ actual MCA-bad challenges for dimension $k$ at the same agreement threshold. The proof averages the deficit in the number of distinct evaluations over all off-domain points. Each pair of distinct source polynomials collides at most $k$ times. At the chosen point $z$, the two rows are $u(x)/(x-z)$ and $1/(x-z)$. The divided difference for each source polynomial gives a folded codeword, and a degree-below-$k$ polynomial cannot match the second row on its witness. This removes the simultaneous-separation assumption from the dimension-one descent. The new generic theorem was kernel checked with only standard axioms. [Lean transfer](../../../ArkLib/Research/ProximityGap/Frontier/DeepListMcaTransfer.lean)

## Exact endpoint test over arbitrary prescribed domains

Put D = 2^128 and let q be the field size. For 1 ≤ k < n and q < D², every injective domain has operational line-MCA supremum one **if and only if** D·binom(n,k+1) ≤ q. This covers smooth cosets uniformly. In the opposite case the radius 1−(k+1)/n already fails. The proof decides whether the entire interval is secure. When the binomial test fails it does not identify the first failing step in the interior.

The same equivalence holds for any positive integer security denominator D and at any radius requiring exactly k+1 agreements. Write N = binom(n,k+1) and B = floor(q/D). The existing second-moment argument gives a stack with Nq ≤ M(q+N−1), where M is its number of bad scalars. Since B² < q, this inequality forces M > B whenever N > B. The circuit upper bound handles N ≤ B. Equality of the canonical and campaign MCA errors and the radius-one plateau put both directions on the canonical code. No assumption on the square of N is needed. [BoundarySecurityBudget.lean](../../../ArkLib/Research/ProximityGap/Frontier/BoundarySecurityBudget.lean)

The prime-field capacity result above also now handles every positive block length. Below N(g), the exceptional count is at most 2^n by witness-set pinning. At or above N(g), the DKT polynomial bound applies. Both branches and the boundary equivalences were compiled in Lean with only the three standard axioms.

## 2026-11-21 · Unconditional four-rate MCA theorem over a field-budget interval

At $n=2^{30}$, for every split prime $p$ with $1\le B=\lfloor p/2^{128}\rfloor\le181823221$ and every dimension $1\le k\le n/2$, the first bad MCA error count is exactly $B$. The full good real-radius interval is $[0,B/n)$ for every positive interleaving width. At every $e\le181823220$ the actual scalar numerator is exactly $e+1$, by the sixteen-witness pair count and the universal spike, using the ordinary staircase when $e<14$. The prime **61250826226543930850155988052636038260206862337** has budget $180000000$ and a certified order-$2^{30}$ generator. All four prize rates therefore have operational supremum **$180000000/1073741824$** on that single subgroup. All eight Lean axiom audits were standard. The underlying exact count on this interval also follows from the published BCHKS estimate and the integral form of Chojecki, Theorem 5.2. [Proof and prior-work comparison](../../../docs/research/proximity-gap/four-rate-pair-budget.md) · [Complete Lean four-rate theorem](../../../ArkLib/Research/ProximityGap/Frontier/FourRatePairBudget.lean)

### 2026-11-21 — Unconditional apolar incidence bound on actual bad scalar families

For any injective Reed–Solomon evaluation domain of size $n$, parity test degree $d$ with $k+d<n$, and bad-scalar family of size $M$ at a threshold allowing at most $e$ errors, Lean proves $M\le e+1$ or $(M-1)(d+2-2e)\le n$ when $e\le d$ and $2e\le d+1$. This starts with the actual MCA event and discharges both the fixed and moving support cases. If the primitive locator has coordinate degree $s$ and $c<s$ fixed evaluation sites, the checked sharper estimate is $(M-1)(d+c+2-2s)\le n-c$. The argument removes the fixed-site vanisher from the actual syndrome pencil, gives the resulting locator parameter degree $\ell$ the bound $(d+c+2-2s)\ell\le s-c$, and counts incidences through a regular minor's summed rank defects. At $n=2^{30}$, rate $1/2$ and $e=n/4-1$, this yields $M\le357913942$. All composed axioms were `propext`, `Classical.choice`, and `Quot.sound`. [Actual MCA theorem](../../../ArkLib/Research/ProximityGap/Frontier/ApolarMovingCount.lean) · [Scalar specialization](../../../ArkLib/Research/ProximityGap/Frontier/ApolarSparseSpecialization.lean) · [Fixed-coordinate reduction](../../../ArkLib/Research/ProximityGap/Frontier/ApolarFixedFactors.lean) · [Rank-defect incidence bound](../../../ArkLib/Research/ProximityGap/Frontier/ApolarSparseRankBound.lean)

## 2026-11-21 · The logarithmic factor is necessary on dyadic prime-field subgroups

For arbitrarily large powers of two $n$, there is a prime $p$ with $6^n<p\le 6^{2n}$, a subgroup $H\le\mathbb F_p^\times$ of order $n$, and a nonzero frequency $b$ with $|\eta_b|>n/2$. These examples satisfy $n^2\le p$. In particular, $|\eta_b|>\sqrt{n\log_2(p/n)}/5$. A uniform estimate with $o(\log(p/n))$ in place of the logarithm under the square root therefore fails, even when the order is dyadic. The proposed upper estimate with the full logarithm and the MCA thresholds in the interior remain open.

For a domain covered by $d$ signed representatives, partition the $p$ frequencies according to the six equal bins containing their $d$ phases. If $p>6^d$, two frequencies share a signature. At their nonzero difference every phase has real part greater than one half. To synchronize prime and order, take a prime divisor $p$ of $2^{2^j}+1$ for large $j$. Its congruence modulo $2^{j+1}$ forces $p\to\infty$. Let $n$ be the largest power of two with $6^n<p$. The upper bound on the Fermat number gives $n\mid p-1$, and maximality gives $p\le6^{2n}$. The proof uses elementary prime divisors and yields an explicit exponential window as both the order and field grow. Lean 4.35 verified the two-sided window, the nonzero period, and the lower bound at the exact logarithmic scale. [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/PrimeFieldPeriodAlignment.lean) · [Duke, Garcia and Lutz, Theorem 6.3, for fixed-order torus density](https://arxiv.org/abs/1212.6825)

### Four exact MCA thresholds on smooth cosets at length 128

For any finite field of order $q$ on which a smooth coset of length 128 exists, let $B=\lfloor q/2^{128}\rfloor$. Whenever
$$10994250290001056506599803605439163\ \le B\le\ 175865058349821587478617952204192862,$$
the four 128-bit operational MCA suprema at rates $1/2,1/4,1/8,1/16$ are respectively **$62/128,1,1,1$**. At half rate, 61 errors are safe and 62 errors already fail. At the other three rates radius one itself is safe. This classification covers every smooth coset of this length and every positive interleaving width. The prime $65\cdot2^{239}+1$ with its certified order-128 generator lies in the interval. At that prime and subgroup the prior four-rate list classification and the new four-rate MCA classification are jointly kernel checked. [Exact operational thresholds](../../../ArkLib/Research/ProximityGap/Frontier/FourRateSmoothMca128.lean)

At 67 required agreements, the circuit packing upper bound is $\lfloor\binom{128}{65}/\binom{66}{64}\rfloor$, the left endpoint above. At 66 agreements the prescribed-product codeword list in dimension 65 has more than $B$ elements. The off-domain evaluation argument transfers this into more than $B$ actual MCA-bad challenges at dimension 64. The total number of detecting circuits is already within budget in dimensions 32, 16 and 8. The general theorem applies at any length and $t=k+2+a$ when its explicit binomial and collision inequalities hold. [General smooth-domain criterion](../../../ArkLib/Research/ProximityGap/Frontier/SmoothDeepMcaThreshold.lean) · [Circuit packing](../../../ArkLib/Research/ProximityGap/Frontier/CircuitDensity.lean)

The actual cubic syndrome now has a polynomial representative that commutes with parameter specialization. The locator divides its product with the domain vanisher on an entire nearby-word fiber, including multiplicities. This gives the small-parameter-degree interpolation identity on a family of neighboring words. On the coordinate charts, the two explicit divided representatives satisfy the reciprocal law in the generic root algebra. The primitive bivariate locator descends such identities back from the generic field. [Divisibility and coprimality](../../../ArkLib/Research/ProximityGap/Frontier/ApolarDividedPolynomial.lean) · [Cubic interpolation](../../../ArkLib/Research/ProximityGap/Frontier/ApolarSyndromeInterpolation.lean) · [Reciprocal representatives](../../../ArkLib/Research/ProximityGap/Frontier/ApolarRootTransition.lean) · [Bivariate descent](../../../ArkLib/Research/ProximityGap/Frontier/ApolarChartDescent.lean)

The unconditional four-rate equality for budget 180000000, its width-uniform real good-radius predicate over the entire interval through budget 181823221, and the exact integer-error probability passed independent con-leche replay of 31,071 declarations. The focused locked Lake build also passed for the boundary prime's three unconditional rates, the conditional half-rate wrapper, the cubic interpolation and the polynomial chart cancellation.

At $p=137015778580855056324475321314283763769844695041$, an unconditional Lean theorem now determines all four length-$2^{30}$ thresholds on the same smooth subgroup. The exact rate-half cutoff is $1/4$. At every positive dimension up to $2^{28}$ it is $3/8$, covering the quarter, eighth, and sixteenth rates. For every positive interleaving width the good-radius predicate is strict at the same cutoff. The proof combines the checked apolar rank and incidence construction at the preceding integer count with the actual spike or bisimplex attack at the endpoint. All five endpoint audits list only the standard axioms. [Four-rate theorem and interleaved interval](../../../ArkLib/Research/ProximityGap/Frontier/QuarterBudgetFourRates.lean)

## 2026-11-21 · A uniform failure region at the four production rates

For **every** field with $2^{128}\le q<2^{256}$ and **every** injective evaluation domain of length $n=2^{30}$, the canonical affine-line MCA error exceeds $2^{-128}$ by the following Hamming counts. The entries are upper bounds on the first bad count. An individual domain may fail earlier.

| Rate | Dimension | Errors sufficient for failure | Agreements above dimension |
| --- | ---: | ---: | ---: |
| 1/2 | 536870912 | 532709122 | 4161790 |
| 1/4 | 268435456 | 803225473 | 2080895 |
| 1/8 | 134217728 | 938483649 | 1040447 |
| 1/16 | 67108864 | 1006112736 | 520224 |

For a general dimension $k$, agreement count $t>k$, and scalar budget $B$, the average list size in dimension $k+1$ is $q^{k+1-n}\sum_{i=0}^{n-t}\binom ni(q-1)^i$. If that quantity exceeds $L$, choose $L+1$ list polynomials. Evaluating outside the domain loses fewer than $L+1-B$ distinct values somewhere whenever $k\binom{L+1}{2}<(q-n)(L+1-B)$. Each retained value gives a distinct bad scalar by the DEEP quotient. The exact volume criterion works with integer arithmetic alone. A simpler sufficient condition is $2Lq^{t-k-1}<\binom nt$ and $2(n-t)\le q$ with the same off-domain inequality. At production length choose $L=2\lfloor q/2^{128}\rfloor$ and use $4^{k-s}\le(2(k-s)+1)\binom n{k+s}$ for $t=k+s$, $1\le s\le k$, $2k\le n$. This yields every row, including arbitrary smooth prime-field cosets. The formal proof evaluates neither a billion-term sum nor a billion-row code. The all-radii upper count at fixed dimension and the normalized circuit-density upper bound also now use the canonical generator definition. [Volume criterion and four canonical error bounds](../../../ArkLib/Research/ProximityGap/Frontier/SphereVolumeMCA.lean) · [DEEP reduction](../../../ArkLib/Research/ProximityGap/Frontier/DeepListMcaTransfer.lean) · [Upper counts](../../../ArkLib/Research/ProximityGap/Frontier/CircuitDensity.lean)

All five volume declarations audited by Lean depend only on propext, Classical.choice and Quot.sound. These results bypass square-root cancellation on the failure side. Determining the safe predecessor for arbitrary prime-field domains remains open.

**Full repository validation passed.** On commit `f271a9dd4682d7c8e68238cf273e037047324c87`, `./scripts/validate.sh` exited successfully. The 17,985-job default build included the combined Research library and workbench. The compile-time acceptance clients, runtime checks, source and axiom gates, generated imports, documentation integrity and knowledge-base checks passed. The Python regression run reported 749 tests with 10 skips. The shared checkout contains the same fourteen proof modules and proof note as the validated commit. [Read the proof](../../../docs/research/proximity-gap/rate-sixteenth-mca-threshold-curve.md)

## 2026-11-21 · Kernel-checked reciprocal parameter transition for the sharp MCA bound

The reciprocal parameter chart now works directly over the coordinate polynomial ring. The literal divided polynomial of the exchanged received rows is the coefficientwise reversal of the forward divided polynomial with weight $l+1$, so its cubed numerator has weight $3(l+1)$. The forward interpolation identity supplies interpolation at every inverse bad parameter by specialization and inversion of units. With $M=3(l+1)+k$, reflecting the reciprocal identity at common degree $M+m$ and cancelling the parameter vanisher yields $f\mid\operatorname{reflect}_m(\widetilde B)-T^{m+k}B$ in parameter-outer variables, with the explicit unit normalization for the monic inverse-site vanisher. If $k>0$ and both remainders have coordinate degree below that of the locator, they both vanish. The focused Lean build checked twelve declarations with only standard axioms. These theorems prove the reciprocal parameter step; applying the two coordinate-chart degree bounds is a separate input. [Parameter transition](../../../ArkLib/Research/ProximityGap/Frontier/ApolarParameterTransition.lean) · [Polynomial proof](../../../docs/research/proximity-gap/rate-half-apolar-polynomial-proof.md)

## Exact arbitrary-domain radius in an integer budget interval

For every field of size q < D², dimension 1 ≤ k < n, and every injective evaluation domain, put N = binom(n,k+1), B = floor(q/D). Assume floor(N/(k+1)) ≤ B < N. Then the complete affine-line MCA security predicate at nonnegative radius δ is exactly (1−δ)n > k+1. Its operational supremum is 1−(k+1)/n, and this boundary radius fails. On the safe side a witness needs k+2 points and at least k+1 distinct detecting circuits. On the failure side the second-moment bound forces at least B+1 bad scalars and the error is constant through radius one. Both the predicate and the supremum were kernel verified. [CircuitBudgetRadius.lean](../../../ArkLib/Research/ProximityGap/Frontier/CircuitBudgetRadius.lean)

For fixed field and length all smooth cosets have identical canonical MCA errors at every radius, dimension, and generator. Dividing a domain by its coset representative gives the entire subgroup of n-th roots of unity, since it contains n roots and Xⁿ−1 has at most n roots. Changing the coset only changes the polynomial variable by a unit and permutes the coordinates. This removes coset choice and ordering from a worst-case proof. Choosing the field, length or received words still affects the problem. The two normalization and error-equivalence declarations passed Lean's standard-axiom audit. [SmoothDomainMcaEquivalence.lean](../../../ArkLib/Research/ProximityGap/Frontier/SmoothDomainMcaEquivalence.lean)

### Low rational multipliers at polynomial-size primes

At both named primes, the residues $a^{2^{30}}\bmod p$ for $1\le a\le 2^{20}$ are pairwise distinct by exhaustive modular arithmetic. Thus the only signed rational multipliers in the smooth subgroup with numerator and denominator of absolute value at most $2^{20}$ are $1$ and $-1$. The exact order of $2H$ in $\mathbb F_p^\times/H$ is $42535295865117307932921825928971026456$ at the first prime (eight orbits) and $680564733841876926926749214863536422925$ at the second (one orbit). In particular doubling changes the coset on each step of any 160-step window at either prime. [Exact integer probe](../../../scripts/probes/probe_prime_field_multiplier_height.py)

For any finite set $S$ of primes $p\ge P$ admitting a collision $a^n\equiv b^n\bmod p$ with $1\le a<b\le B$ and $n>0$, Lean proves $P^{|S|}\le B^{n\binom B2}$. All primes in $S$ divide the same positive product of integer power differences. At $n=2^{30}$, $P=2^{158}$ and $B=2^{40}$ this implies $32000|S|<2^{122}$. Combining with the recorded split-prime count above shows fewer than one in 32,000 of the split primes in the production band have any such rational multiplier. The individual $2^{20}$ tests are computational, and the exceptional-count theorem uses only standard Lean axioms. [Lean counting theorem](../../../ArkLib/Research/ProximityGap/Frontier/PrimeFieldMultiplierHeight.lean) · [Bourgain, Konyagin and Shparlinski on small rational heights in cosets](https://arxiv.org/abs/1103.0567)

For every length-$2^{30}$ prime-field subgroup and every $1\le k\le2^{29}$, all budgets $1\le B\le268435455$ now have a checked first bad count of $B$. This extends the previous direct four-rate Lean interval ending at 181823221. For even redundancy $n-k=2a$ with $k\ge2$ and $n<3a$, the same module proves the exact count $\min(B,a)$ for all $1\le B\le2a+1$. This covers the full unique-decoding plateau of all three lower prize rates and relies on the actual MCA rank estimate and the known bisimplex construction. The broader interval is also consistent with earlier analytic BCHKS bounds. [All-field threshold profiles](../../../ArkLib/Research/ProximityGap/Frontier/ApolarSpikeBudgetRange.lean)

Generic coprimality and removal of the fixed vanisher in the cubic proof now have complete kernel-checked interfaces. A maximal-column minor transfers the preceding apolar minimality from the polynomial coefficient ring to the geometric fraction field. At a root of the minimal locator, vanishing of the divided polynomial would then produce an apolar polynomial of one lower degree. The resulting coprimality cancels the divided factor in the fraction field. Gauss's lemma and variable exchange force every integral divisor of a fixed nonzero coordinate polynomial to have parameter height zero. This contradicts a positive-height locator. [Geometric minimality and coprimality](../../../ArkLib/Research/ProximityGap/Frontier/ApolarGenericCoprime.lean) · [Cancellation and constant height](../../../ArkLib/Research/ProximityGap/Frontier/ApolarFixedTarget.lean)

## Four-rate MCA upper bounds on longer smooth domains

At the second integration snapshot on November 21, the locked build checked an extension from the short smooth domain to every smooth domain of length divisible by 512 in the same explicit field-budget interval. In prize-rate order the upper bounds on the operational suprema are $31/64$, $95/128$, $111/128$ and $239/256$. In particular they apply over $65·2^{239}+1$ at length $2^{30}$ and every positive interleaving width. Above the lower three rates’ failure points, the length-128 power image still passes its budget although the larger code fails. The four printed declarations report only `propext`, `Classical.choice` and `Quot.sound`. Matching good predecessors for the longer domains remain open. [Four-rate lift](../../../ArkLib/Research/ProximityGap/Frontier/FourRateSmoothMcaLift.lean)

At the 17:11 UTC snapshot the operational theorem on the separate budget-268435458 field still took the sharp predecessor as an assumption. The 17:18 UTC verification below includes the proof of that assumption.

## 2026-11-21 · Sharp production-length MCA plateau and named-prime bounds

The cubic obstruction gives $|G|≤3(ℓ+1)$ for the normalized chart extracted from actual received rows. At length $2^{30}$ and half rate, it bounds every received pair by 268435458 bad scalars at 268435455 errors. Combining this with the bisimplex failure at 268435456 proves the exact first bad count throughout the budget interval from 268435458 through 536870913. The lower three rates have the exact counts in the table above. The locked Lean build and the axiom checks of the sharp predecessor, the four-rate theorem and the named boundary specializations passed using only `propext`, `Classical.choice` and `Quot.sound`. [Cubic obstruction](../../../ArkLib/Research/ProximityGap/Frontier/ApolarCubicObstruction.lean) · [Sharp four-rate theorem](../../../ArkLib/Research/ProximityGap/Frontier/SharpApolarMCA.lean)

At the next Hamming step, exactly 268435456 errors, the general half-rate cap is 805306371. Every budget at least that large gives operational supremum at least $268435457/2^{30}$, including the repository’s two named primes with budgets $n$ and $2n$. Their thresholds still need matching endpoints. At rate 1/16 on the second prime the written quadratic proof raises the floor to $648718871/n$. The checked Lean bracket remains $[647627102,715827882]/n$. [Half-rate mass and named floors](../../../ArkLib/Research/ProximityGap/Frontier/ApolarHalfBreakpoint.lean) · [Formal rate-1/16 bracket](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeConditionedThreshold.lean) · [Written quadratic improvement](second-prime-quadratic-discriminant.md)

For larger prime fields, a separate interpolation theorem proves line MCA security at $39/128,67/128,86/128,99/128$ in prize-rate order whenever $n$ is a positive multiple of 128 and $p≥2^{165}n^2$. At the same radii the scalar worst-center lists contain at most $173373n,113975n,58872n,52349n$ codewords respectively on any injective domain of that length over a prime field. The former condition includes the 246-bit field at $n=2^{30}$. The three audited declarations report only the standard axioms. [Line MCA and scalar lists](../../../ArkLib/Research/ProximityGap/Frontier/ScaledFirstOrderSecurity.lean)

## 2026-11-21 · The support-counting relaxation fails at the rate-half predecessor

At $n=2^{30}$, $k=n/2$ and $e=n/4-1$, there are **$n+1$ abstract agreement supports** of size $t=805306369$, each owning at least $\binom{t-1}{k}$ private $(k+1)$-subsets. Every pair intersects in at most 603979778 sites. Every triple intersects in at most 469762051 sites, strictly below $k-1$. Thus the sharp circuit count and the secant triple-root cap together permit more than $n$ labels at this predecessor.

The coordinate set is $\mathbb F_4^{14}\times\mathbb F_4$. Start with the graphs of all affine scalar functions on $\mathbb F_4^{14}$, plus one set $W\times\mathbb F_4$ with $|W|=4^{13}$. Each has $n/4$ points and every two share at most $n/16$. Remove one point from each and take complements. Inclusion–exclusion gives the pair and triple bounds. For a fixed support, all shared circuits lie in pair intersections. As the top argument of $\binom{b}{k+1}$ increases from 603979778 up through the next 31 positions, its value at least doubles at every step. Consequently all overlaps together occupy at most $\binom{t-1}{k+1}$ circuits. Pascal's identity gives the required private remainder. The kernel checked the construction and all the finite bounds with only standard axioms. The supports are a model of these counting restrictions. They carry no received words or decoding polynomials. [Formal construction](../../../ArkLib/Research/ProximityGap/Frontier/SupportObstruction.lean)

The volume argument uses [Crites and Stewart’s list-decoding reduction](https://eprint.iacr.org/2025/2046).

The reciprocal-coordinate interpolation is now kernel-checked as well. For a sparse apolar pencil on any zero-free field domain, `paired_coordinates` constructs both signed cubic interpolation equations, with the same parameter vanisher and both remainders of parameter degree below $l$. Inverting a site $y$ changes its weight by $y^d$ and reverses the degree-$d$ test polynomial, including fibers whose affine locator degree drops. The result accepts an arbitrary multiple of the domain vanisher, retains root multiplicities and applies on either parameter chart. The global reversed-parameter apolarity and nonvanishing of every reversed locator fiber, including the origin, are independently kernel-checked from the original hypotheses. All audits report only standard axioms. [Coordinate interpolation](../../../ArkLib/Research/ProximityGap/Frontier/ApolarInverseCoordinates.lean) · [Global parameter reversal](../../../ArkLib/Research/ProximityGap/Frontier/ApolarParameterTransition.lean)

Crites and Stewart's original list-decoding reduction, used in the volume work above, is available locally.  · [Cryptology ePrint 2025/2046](https://eprint.iacr.org/2025/2046)

## Uniform 128-bit line MCA beyond Johnson at the four prize rates

For every length n=128b with b≥1, every prime p≥2^165 n² and every injection of n evaluation points into F_p, Lean now proves line-MCA error at most 2^-128 at the following radii.

| rate | certified safe radius |
| --- | --- |
| 1/2 | 39/128 |
| 1/4 | 67/128 |
| 1/8 | 86/128 |
| 1/16 | 99/128 |

These are closed-ball bounds. At length 2^30 the condition is p≥2^225. They apply to the 246-bit prime 65·2^239+1. They exceed the finite-length Johnson radius in each row, including at length 128. Each of the four integer interpolation certificates has a strict surplus at length 128. The four source-minus-constraint surpluses are 546, 2576, 2520 and 116. The normalized column count grows at least linearly with b and the row bound grows at most linearly, so each surplus persists at every multiple. The closed DKT exceptional count is ≤2^37 n². Conservative rounding simplifies the common field-size hypothesis. Computing a smaller upper bound on the error or a matching first bad radius remains a separate problem. [Formal theorem](../../../ArkLib/Research/ProximityGap/Frontier/ScaledFirstOrderSecurity.lean) · [DKT method](https://eprint.iacr.org/2026/2056)

### An isolated Fourier peak survives the production fourth, sixth and eighth moment tests on symmetric sets

At each of the two designated primes there exists a genuine antipodal subset $D\subset\mathbb F_p^\times$, $|D|=n=2^{30}$, with $\eta_1\ge n/2-4\sqrt{n\ln p}$ and $|\eta_b|\le4\sqrt{n\ln p}$ for every $b\notin\{0,\pm1\}$. Its fourth additive moment is exactly $E_2(D)=3n(n-1)$, and $E_3(D)\le15n^3$, $E_4(D)\le105n^4$. One can additionally require $aD\cap bD=\varnothing$ for $1\le a<b\le2^{20}$ and $D\cap2^jD=\varnothing$ for $1\le j\le160$. Thus even simultaneous control at *every other* nontrivial frequency, the three energy tests, and the tested multiplicative disjointness properties permit a peak of linear size. Full multiplicative closure is essential to distinguish a smooth subgroup from this example.

For the written existence proof, choose $m=n/2$ independent anchors $X_i$ with mass $(1+\cos(2\pi x/p))/p$ at $x$, and take all $\pm X_i$. Orthogonality gives expected period $n/2$ at $\pm1$ and zero at every other nonzero frequency. Each anchor contributes a real summand in $[-2,2]$. Hoeffding's inequality and a union bound give exceptional probability at most $2p^{-3}$ for the claimed simultaneous deviations. Zero anchors or coincidences up to sign cost at most $2n^2/p$. For a labeled signed word of length $2r$ whose formal coefficients of the independent anchors are not all zero, condition on all but one anchor with a nonzero coefficient. The probability its sum vanishes is at most $2/p$, since $2r<p$. There are at most $n^{2r}$ words. For $r=2$, excluding every such relation costs at most $2n^4/p$; the three pairings then give exactly $3n(n-1)$ solutions by inclusion-exclusion. For $r=3,4$, the pairable labeled words consume at most $(2r-1)!!n^r-n^{r-1}$ solutions. The pairing count overcounts at least the $n^{r-1}$ words beginning $(x,-x,x,-x)$ and continuing in opposite pairs. Markov's inequality bounds the chance of exhausting this slack by $2n^{r+1}/p$. For the multiplicative tests, consider each forbidden ratio and ordered pair of signed anchors; the same one-variable bound costs at most $2n^2(2^{40}+160)/p$ in total, after removing zero anchors. No tested double power is $\pm1$ at either prime. Summing the exceptional probabilities gives less than $1/64$. These sets cannot be subgroup cosets, since every multiplier in their stabilizer replicates the peak at another frequency. This probabilistic existence proof has not been formalized in Lean.

### Three almost saturated cores exclude every earlier second-prime witness

At the second production prime set $n=2^{30}=3r+1$, $k=2^{26}$ and $d=k-1$. Suppose the received row pair has **three distinct polynomial head pairs whose joint cores have total size at least $3t-15$**, where $t=n-e$ and $e\le2r-1$. Then the entire row pair has at most $2n$ bad scalars. This includes scalars decoded by other polynomials. In particular, enlarging the previous three-core construction by arbitrarily many further heads cannot produce an earlier violation while those original cores each have size at least $t-5$.

Choose one folding polynomial and bad witness for each scalar. A point $(\gamma,P)$ lies on head $(A,B)$ if $P=A+\gamma B$. A point outside a given head agrees with the fold on at most $d$ positions in its joint core, by polynomial root counting. Write $h$ for the number of sites outside all three cores. If the three head pairs are noncollinear over $F(X)$, their nonzero determinant has degree at most $2d$. A site in $m$ cores charges at least $m-1$ to its vanishing multiplicity. Thus $h\le n-3t+15+2d$. Every point outside the three lines has at most $3d+h<t$ agreements, since $4t>n+5d+15$. The three lines together carry at most $3(e+1)\le 2n-2$ scalars.

If the head pairs are collinear over $F(X)$, pair intersections give $h\le n-3t+15+3d$. The three lines together contribute at most $n+2h$ distinct labels. At any occupied site, specialized collinearity permits at most one genuinely fresh scalar across these lines, and every unoccupied site supplies at most three. Each selected point outside these lines agrees on at least $t-3d$ of the $h$ sites. Three outside points consequently agree together on at least $3(t-3d)-2h>d$ sites. Their interpolation determinant has degree at most $d$, so the outside points all lie on a single fourth line as soon as there are at least two. At the limiting $t=r+2=357913943$, the common-site lower bound is $67108864=d+1$. It increases with $t$.

To violate $2n$, this fourth line would have to hold more than $n-2h\ge671088626$ labels. A line with core size $z\le t-2$ has at most $1+\lfloor e/2\rfloor\le357913941$ labels from disjoint fresh agreements. Hence the fourth core would have size at least $t-1$. The four cores would now have total incidence $I\ge4t-16>n+9d/2$, forcing rational collinearity of all four heads by the earlier four-head determinant bound. Their union has size at least $I-6d>2n/3$, so all four together provide fewer than $2n$ labels. This gives a necessary condition for an earlier violation even when the proposed additional witnesses have millions of fresh agreements.

### Four below-capacity failures at production length, and a failure of reverse transfer

A polynomial map of degree $m$ with exactly $m$ evaluation sites above each base site transports every base MCA bad scalar into the code of dimension $mk$ at the same relative radius. On the base witness $S$, interpolate a row as $p$ of degree below $|S|$. If $|S|>k$, an upstairs polynomial $Q$ of degree below $mk$ agreeing with the pulled-back row on every lift coincides with $p\circ P$ on $m|S|$ distinct sites. The degree bound forces polynomial equality, so $p$ has degree below $k$. For $|S|\le k$ direct interpolation suffices. This proves joint refusal on the lifted witness and requires no loss of rate. The power image of every smooth coset of length $mh$ is again smooth of length $h$ when $h$ is dyadic. [Polynomial fiber transfer](../../../ArkLib/Research/ProximityGap/Frontier/FullFiberMcaLift.lean) · [Power projection on arbitrary smooth cosets](../../../ArkLib/Research/ProximityGap/Frontier/SmoothPowerMcaDescent.lean)

In the field-size interval of the preceding length-128 result, **every smooth domain of size $512r$**, including $2^{30}$, violates the 128-bit target at or above the radii **$31/64,95/128,111/128,239/256$** at rates $1/2,1/4,1/8,1/16$, respectively. These are upper bounds on the operational suprema at large lengths. All four are strictly below the corresponding capacities. The proof lifts prescribed-product witnesses on smooth base lengths 128, 256, 256 and 512. The bounds hold for every positive interleaving width. At the three lower rates the actual length-128 power image remains within budget through radius one while arbitrary stacks upstairs violate that same budget. Thus a reverse implication from safety on this quotient to safety upstairs fails, including at the common Hamming-grid points $95/128,111/128,120/128$. The new rate and strict-separation statements are kernel checked with the standard axioms. [All four production bounds and reverse counterexample](../../../ArkLib/Research/ProximityGap/Frontier/FourRateSmoothMcaLift.lean)

### A checked upper bound for every consecutive string of doubled frequencies

For any antipodal $n$-point subset of $\mathbb F_p$ and $b\ne0$, write $A_j=|\eta_{2^jb}|$. If $p\le2^{m+1}$, then for every integer $t\ge0$,
$$
\sum_{j=0}^{m-1} A_j + tn \ \le\ mn + 2\sum_{u=0}^{t-1}\binom{m}{u}(t-u).
$$
At the first designated prime, every chain of 158 frequencies has mean at most $2^{30}-5316069514/158$. At the second, every chain of 159 has mean at most $2^{30}-5314729034/159$. If the domain is closed under doubling, the same bound holds for each individual frequency because the periods in a chain are identical. This condition fails on both designated subgroups. All four declarations, including the finite-field character evaluation, passed the Lean kernel and standard-axiom audit. [Lean upper bounds](../../../ArkLib/Research/ProximityGap/Frontier/PrimeFieldDoublingChain.lean)

The first $m+1$ binary digits of $bx/p$ identify the field element $x$. Its $j$th digit transition records whether $\cos(2\pi\,2^j bx/p)$ is nonpositive. Choose the preferred transition in column $j$ from the sign of the real period. Every mismatch contributes at least one to $n-A_j$. The initial bit and the set of mismatches recover the word, so at most $2\binom m u$ points have $u$ mismatches. Summing the deficit below $t$ yields the bound. The separate symmetric-set example above gives a large isolated coefficient in spite of small neighbors and simultaneous moment control.

### What the period field discriminant and first two traces determine

Let $H\le\mathbb F_p^\times$ have even order $n$, put $K=\mathbb Q(\zeta_p)^H$, and let $\eta_c=\sum_{x\in cH}\zeta_p^x$ with $c$ ranging over multiplicative cosets. If an algebraic integer $\alpha\in\mathcal O_K$ has $\operatorname{Tr}(\alpha)=-1$ and $\operatorname{Tr}(\alpha^2)=p-n$, then $\alpha$ is one of the actual Gaussian periods. Indeed $\zeta_p,\ldots,\zeta_p^{p-1}$ form an integral basis of $\mathbb Z[\zeta_p]$ permuted by $H$. Invariance forces coefficients constant on each coset, hence the $\eta_c$ are an integral basis of $\mathcal O_K$. Each has trace $-1$. Expanding the product and summing over all dilations gives $\operatorname{Tr}(\eta_c\eta_d)=p\,\mathbf1_{c=d}-n$, since $-H=H$. Writing $\alpha=\sum_c z_c\eta_c$ gives $\sum_c z_c=1$ and $p\sum_c z_c^2-n=p-n$. An integral vector with sum and squared length both one is a positive coordinate vector. Thus the first two traces within the specified period field recover the orbit exactly. Estimating its largest real embedding still requires further information. This is a written argument.

The cubic obstruction now checks as a single theorem. On a normalized length-$n$ domain, a moving primitive locator of coordinate degree $r$ and parameter degree $l$ with minimal apolar syndrome through degree $d$ has at most $3(l+1)$ selected sparse fibers if $n<3(d+2-r)+r$ and those fibers use at most $d-r+1$ sites. The formal statement takes generic coprimality; minimal apolarity implies it by the checked companion theorem. Its proof constructs the cubic interpolation polynomial in each of four charts, compares the coordinate degrees, and uses the strictly negative parameter twist to force divisibility of the fixed domain vanisher. Both the cardinality theorem and the coprimality input passed the pinned Lean kernel with standard axioms. [Cubic obstruction](../../../ArkLib/Research/ProximityGap/Frontier/ApolarCubicObstruction.lean) · [Coprimality from minimality](../../../ArkLib/Research/ProximityGap/Frontier/ApolarGenericCoprime.lean)

The rank bound and four concrete scalar endpoints on the 402653184-budget field passed independent con-leche replay of 37,845 declarations, including the unconditional worst-case count. The locked Lake build of the four-rate modules completed successfully.

## 2026-11-21 · Sharp rate-half and four-rate field window checked end to end

The pinned Lean kernel now proves the unrestricted bad-scalar cap **268435458** on every injective length-$2^{30}$ evaluation domain at dimension $2^{29}$ and **268435455** errors. The proof starts with the actual MCA bad event and discharges sparse syndrome extraction, primitive normalization, chart changes, generic minimality, cubic interpolation and the final fixed-polynomial contradiction. At the next Hamming step the two-line attack supplies 536870914 bad scalars. All six endpoint audits reported only `propext`, `Classical.choice`, and `Quot.sound`. [End-to-end proof](../../../ArkLib/Research/ProximityGap/Frontier/SharpApolarMCA.lean) · [Polynomial argument](rate-half-apolar-polynomial-proof.md)

For every prime-field subgroup of this length whose budget $B=\lfloor p/2^{128}\rfloor$ is in **[268435458, 536870913]**, the exact first bad counts at rates $1/2,1/4,1/8,1/16$ are respectively **268435456**, $\min(B,402653184)$, $\min(B,469762048)$, and $\min(B,503316480)$. The explicit lower endpoint $p=91343853062927602073649116268957764822404956161$ and its companion $p=91343853369979269099964682909737195747164553217$ both have exact rate-half operational supremum $1/4$. The half-rate good predicate is strict at $1/4$ for every positive interleaving width. Budgets $1\le B\le268435455$ have first bad count $B$ at all four rates. The remaining two intervening smooth-domain budgets are 268435456 and 268435457. The designated first and second production examples have larger budgets, $2^{30}$ and $2^{31}$. [All-field interval proof](../../../ArkLib/Research/ProximityGap/Frontier/ApolarSpikeBudgetRange.lean) · [Four-rate profiles](apolar-unique-range-all-rates.md)

### What prevents the optimized first-order estimate from reaching linear budgets

For 1 ≤ M, μ ≥ 2 and D < A ≤ n, the optimized numerical exception charge in DKT, including its minimization over every allowed split, is at least (n−A)(1+max(2D−3,0)). The degree-one derivative stage contributes a fiber degree of at least 1+max(2D−3,0). Its fixed-coordinate ratio is at least one and every split retains at least n−A sites in that term. At n=2^30, k=2^29, and radius 39/128, Lean verifies that this charge is greater than 2^58 for every height and every such choice of caps. A field whose 128-bit budget is around 2^30 therefore needs a sharper mathematical count. This lower bound concerns the proof's numerical estimate, not the actual MCA error. [Kernel-checked lower bound](../../../ArkLib/Research/ProximityGap/Frontier/FirstOrderChargeFloor.lean)

The strict finite-length Johnson comparisons in the four-rate result have also been checked in Lean for every multiplier b≥1. See the [hidden-derivative paper by Brakensiek et al.](https://arxiv.org/abs/2609.08005).

### A single doubling admits no uniform reverse MCA factor

At half rate, for every natural number $R$ there is a prime-field smooth domain of length $4k$ such that its MCA error exceeds $R$ times the error of its actual length-$2k$ squaring image. Both codes use the same Hamming-grid radius $(k-1)/(2k)$. The base numerator is at most $M=\binom{2k}{k+1}$. At $2k+2$ upper-domain agreements, Vandermonde gives $\binom{4k}{2k+2}\ge M^2$. The common-product fiber therefore has more than $RM$ elements once $M>4kR$. Lagrange interpolation and the DEEP transfer yield the required bad scalars on a sufficiently large prime $p\equiv1\pmod{4k}$. This rules out a reverse multiplicative factor depending only on the covering degree, even when that degree is two. A separate theorem fixes the radius at $1/4$ and varies the degree $m$: the length-four base has numerator at most four and the lift of length $4m$ has numerator at least $m+1$. Both existence theorems have only the three standard Lean axioms. [Reverse-transfer obstructions](../../../ArkLib/Research/ProximityGap/Frontier/FiberReverseRatio.lean)

## 2026-11-21 · A quadratic interpolant improves the second-prime lower endpoint

For $n=2^{30}$ and dimension $2^{26}$, every received pair on any injective length-$n$ domain in prime characteristic $p>2n$ has at most **1,867,863,086** MCA-bad scalars at **648,718,870 errors**. This is below the second named prime's budget of 2,147,483,648. Its operational supremum therefore lies between **648718871/n and 715827882/n**. The lower endpoint improves the preceding kernel-checked one by 1,091,769 Hamming steps. The new lower endpoint is a written proof with independently executable integer arithmetic.

At agreement 425022954, a multiplicity-one interpolation polynomial, quadratic in the folded value and of total degree at most $2^{21}$ in the folded value and challenge, exists with a surplus of 2,097,150 coefficients. Every witnessing polynomial gives a global polynomial root upon specialization. If the discriminant has a nonconstant squarefree part in the coordinate variable, an all-square specialization loses at least half its degree in Sylvester matrix rank, which bounds the number of such challenges independently of the coordinate degree. Otherwise the roots are carried by at most two parameter components. For each large component, the norm of a nonidentity in the quadratic parameter extension bounds the number of accidental agreements at each coordinate. This gives a common set of at least 127,275,425 sites, with at most 268,435,456 witness polynomials missing more than 8,388,607 sites there. The rest agree sufficiently often to lie on a single secant. The higher-degree fiber problem at the last predecessor remains open. [Written proof](second-prime-quadratic-discriminant.md) · [Exact checker](../../../scripts/probes/probe_second_prime_quadratic_discriminant.py) · [Earlier kernel theorem](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeConditionedThreshold.lean)

The single squaring step can also cross the literal $2^{-128}$ tolerance. In the established field-size window, every smooth length-256 quarter-rate code exceeds that tolerance at $95/128$, while its length-128 quarter-rate square image is within tolerance at the same grid point. [Kernel-checked tolerance crossing](../../../ArkLib/Research/ProximityGap/Frontier/FourRateSmoothMcaLift.lean)

### Linear scalar list bounds at those same four radii

The same scaled interpolation certificates bound the worst-case scalar lists at the four radii by 173373n, 113975n, 58872n and 52349n respectively. This bound holds for every prime field admitting the chosen n evaluation points without the stronger MCA field-size hypothesis. In particular p ≥ 173373·2^128·n suffices for the scalar 128-bit list test at all four radii. The constants use the finite first-order polynomial list weight and its linear scaling with the message dimension. Lean checked the conversion from lists of polynomials to the code's actual worst-case list function. [Proof](../../../ArkLib/Research/ProximityGap/Frontier/ScaledFirstOrderSecurity.lean)

### Two cores with total size 713031680 already exclude an earlier second-prime violation

Keep $n=2^{30}$, $d=2^{26}-1$, $t=n-e\ge357913943$. If the received pair has any two distinct joint cores of total size $Z\ge85n/128=713031680$, it has at most $2n$ bad scalars. This also allows witnesses outside those heads. Two cores each of size $t-1$ exceed this sufficient bound by at least 2,796,204 sites in total.

First suppose three distinct cores have total size $I\ge31n/32$. At most $n-I+3d\le H=7n/32$ sites lie outside them by the pair root bound. Every point outside their scalar lines has at least $t-3d\ge2H/3$ agreements on those sites. Pad the uncovered sites to a set of size $H$ and count agreements there. In any family of $M=65536$ such points, the average common agreement count of three distinct points is at least
$$
H\,\frac{v(v-1)(v-2)}{M(M-1)(M-2)},\qquad v=2M/3.
$$
This follows from the cubic tangent at $v$ applied to the coordinate multiplicities. If each secant has at most 255 of these points, the collinear triple fraction is at most $253/(M-2)$; all other triples share at most $d$ sites. The resulting upper bound $d+253H/(M-2)$ is less than $68015643$, whereas the lower bound exceeds $69592784$. Therefore every such family contains a fourth secant of at least 256 points. Its full joint core has size at least $z=t-\lfloor e/255\rfloor\ge355106775$, by disjoint fresh agreements on that line.

These four cores have total size $I+z>n+9d/2$, so their heads are rationally collinear by the earlier determinant bound. Their union has size at least $I+z-6d$. By the fresh-site argument the four heads contribute at most $4n-3(I+z-6d)\le1317044329$ distinct labels. A budget violation therefore has at least $M$ points outside all four. Those points are also outside the original three, so the same argument yields a fifth distinct secant with core size at least $z$. Now $I+2z\ge1750400942>n+10d=1744830454$, contradicting the five-head bound. If there were fewer than $M$ outsiders to the original three in the first place, either all three have core size at least $t-1$ and the preceding three-core obstruction applies, or one has at most $1+\lfloor e/2\rfloor$ bad scalars. Together with two lines of at most $e+1$ each and the fewer than $M$ outsiders, this gives at most 1789635240 labels.

For the two-core statement, suppose there are more than $2n$ selected points. Two lines carry at most $2(e+1)$, leaving at least 715827885 outsiders. Choose $M=2^{20}$ of them. Let $s\le d$ be the two cores' intersection size. Write $u_x$ for the selected incidence fraction at a coordinate, $a$ for its sum on the intersection and $b$ for its sum on the sites in exactly one core. Each outside point agrees on at most $d$ sites of each core, giving $2a+b\le2d$. The total incidence fraction summed over the domain is at least $t$. Apply $u^3\ge3c^2u-2c^3$ with $c=0$ on the intersection, $c=1/4$ on the $Z-2s$ sites in exactly one core and $c=1/2$ on the $n-Z+s$ uncovered sites. These inequalities yield
$$
\sum_xu_x^3
\ \ge\ \frac{3t}{4}-\frac{3a}{4}-\frac{9b}{16}
           -\frac{n-Z+s}{4}-\frac{Z-2s}{32}
\ \ge\ \frac{3t}{4}-\frac n4+\frac{7Z}{32}-\frac{21d}{16}.
$$
The mean triple common agreement count is at least this last expression minus $3n/M$. Indeed $j(j-1)(j-2)\ge j^3-3M^2$ for every site of multiplicity $j\le M$, and the nonnegative triple numerator is divided by at most $M^3$. The resulting lower bound exceeds $67892226$. If every line had at most 255 points, the same collinear-triple estimate would give an upper bound $d+253n/(M-2)<67367936$. Consequently a third distinct head has a core of size at least $355106775$. The three cores have total size at least $1068138455>31n/32$, which is impossible for a budget violation by the preceding argument. The remaining early-witness search must handle received pairs for which *every* two distinct joint cores have total size below $713031680$.

### Rational multipliers, corrupted sites and the full monomial test at length 64

Let a received row pair on $n$ distinct sites, after subtracting two degree-at-most-$d$ polynomials, have the form $(Q_0(x)w(x),Q_1(x)w(x))$ on $m=n-z$ sites, where $\deg Q_i\le s$. Remove their common factor and absorb it into $w$ so the multipliers have no common zero; if they both vanish identically, use $(1,0)$ with $w=0$. There is no assumption on the remaining $z$ sites or on $w$. Put $v=t-z$, $D=d+s$ and assume $0<v\le m$ and $v^2>mD$. Set $E=\{\gamma:Q_0(x)+\gamma Q_1(x)=0\text{ at some regular site}\}$, so $|E|\le m$. The number of distinct bad scalars is at most
$$
|E|+\max(1,z)\left\lfloor\frac{m(v-D)}{v^2-mD}\right\rfloor .
$$
For each bad $\gamma\notin E$ choose a witnessing folded polynomial $P_\gamma$. The rational function $R_\gamma=P_\gamma/(Q_0+\gamma Q_1)$ agrees with $w$ on at least $v$ regular sites. Distinct rational functions agree on at most $D$ sites by cross multiplication. Selecting exactly $v$ agreements per function and applying Cauchy–Schwarz to the coordinate multiplicities gives the displayed Johnson count on distinct functions. If two scalars have the same rational function $R$, subtract their two polynomial identities to obtain that $Q_1R$ and then $Q_0R$ are polynomials of degree at most $d$. On every regular site of folded agreement these two polynomials jointly explain the received rows. Badness requires a differing row pair at an exceptional site where folded agreement holds. Each such site supplies at most one scalar for these two fixed polynomials, so this rational function accounts for at most $z$ scalars. Singleton groups contribute one each.

At the second production prime and $t=357913943$, the result gives fewer than $2n$ bad scalars for exact multiplier pairs of degree $s\le52195785$. This includes monomial row pairs whose exponents differ by at most this much modulo $n$ in either direction. At $s=1$ the exact uncorrupted bound is $n+5$. Even if 73926474 sites are arbitrary, deleting that many sites gives a Johnson count of at most 15 and hence at most $n+14\cdot73926474<2n$ labels. These are guarantees for a class of received pairs at the production length.

Separately, on the actual second field's subgroup of length 64 at dimension 4, no monomial pair supplies more than 64 bad scalars at 23 agreements. All $64^2$ ordered exponent pairs were tested. The bad counts $0,1,2,4,5,32,64$ occurred for respectively $3496,516,48,16,8,4,8$ pairs. An independent enumeration gave exactly this histogram over $\mathbb F_{257}$ as well. For reproducibility, partition the exponents into seven consecutive blocks of at most ten positions. Every 23-point witness contains four points in one block. Rotation moves the first to 1, leaving only $\binom{9}{3}=84$ interpolating supports. On each support compute the degree-three interpolation residuals $U,V$ for the two rows. Joint sites have $U=V=0$, and all other folded agreements at scalar $\gamma$ have $V\ne0$ and $\gamma=-U/V$. A scalar is bad on this support exactly when the two counts sum to at least 23 and the latter count is positive. The four anchor sites uniquely determine both candidate row polynomials. Rotation supplies the multiplicative orbit of each nonzero scalar under the subgroup of order $64/\gcd(64,a-b)$. This includes arbitrary witness sets and many-fresh-site folds at length 64. [Exact monomial census](../../../scripts/probes/probe_monomial_mca_length64.py) Run `python3 -B scripts/probes/probe_monomial_mca_length64.py` to reproduce both histograms.

## A quartic through every rich fold at the second-prime predecessor

At $n=2^{30}$, $d=2^{26}-1$, $t=357913943$ and $e=n-t=715827881$, every received pair on any injective domain admits a nonzero trivariate $Q(X,\Gamma,Y)$ with
$$
\deg_Y Q\le4,\qquad i+j\le34,\qquad a+jd<t
$$
for each nonzero monomial $X^a\Gamma^iY^j$. For every scalar $\gamma$ and every degree-at-most-$d$ polynomial $q$ whose fold agrees at least $t$ times, $Q(X,\gamma,q(X))$ vanishes identically. This classifies all such candidates simultaneously, even when several candidates have the same scalar.

For each $0\le j\le4$ and $0\le i\le34-j$, give the coefficient of $\Gamma^iY^j$ all $t-jd$ possible coordinate coefficients. There are $165t-320d=35n+595$ unknowns. At each domain point $x$, demand that $Q(x,\Gamma,u_0(x)+\Gamma u_1(x))$ be the zero polynomial in $\Gamma$. Its degree is at most 34, giving at most $35n$ scalar constraints overall. A nonzero kernel vector exists. At a rich specialization the polynomial in $X$ has degree less than $t$ and at least $t$ distinct roots. The resulting plane curve is defined over $\mathbb F(X)$; converting containment to the required $2n$ scalar bound remains open. This is an explicit finite Guruswami–Sudan interpolation count. [Kernel-checked polynomial and support theorems](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeQuarticInterpolation.lean) · [BCHKS25, §3.1](https://www.math.toronto.edu/swastik/rs-proximity-gaps-2025.pdf)

## 2026-11-21 · The half-rate bad-scalar count at the unique-decoding endpoint

For every injective evaluation domain of size $n=4h$ over a finite field, at dimension $k=2h$ and exactly $h$ errors, at most **$3(h+1)$** scalars can give an individual word close to the code while the pair lacks joint agreement. Substitute $e=h$ and $d=2h-1$ in the verified cubic interpolation bound. At $n=2^{30}$ this gives **805306371**, improving the earlier uniform bound $n=1073741824$. Consequently every length-$2^{30}$ prime-field subgroup with budget $B=\lfloor p/2^{128}\rfloor\ge805306371$ has operational supremum at least **268435457/1073741824**. The new budget interval reached by this argument is **805306371 through 1073741823**. The previously known $n/|F|$ bound already gives the same radius floor on both originally nominated primes, which have budgets $n$ and $2n$. All four new Lean declarations report only `propext`, `Classical.choice` and `Quot.sound`. [Endpoint, mass and operational bounds](../../../ArkLib/Research/ProximityGap/Frontier/ApolarHalfBreakpoint.lean) · [Ben-Sasson et al., Theorems 1.2 and 1.4](https://www.math.toronto.edu/swastik/GS-FRI.pdf)

### A polynomial compatibility test for four fits on a smooth cyclic domain

At half rate, length $n=2^{30}$ and $n/4-1$ errors, the abstract support construction above accommodates $n+1$ labels. The matching `actual_count_upper` certificate bounds the number of literal MCA-bad labels by 357913942 on every injective evaluation domain; the separate `SharpApolarMCA` theorem above strengthens that bound to 268435458. These two results exhibit the missing content in intersection and private-circuit counts alone. [Support model and genuine RS bound](../../../ArkLib/Research/ProximityGap/Frontier/SupportObstruction.lean)

A separate compatibility inequality uses the cyclic order of the evaluation points. Fix four distinct scalars and four decoding polynomials of degree at most $d$, and let $g$ be a multiplicative shift of order greater than $d$. Let $Z$ be any set of common agreement sites. Count in $A$ the starts $x$ of consecutive pairs $(x,gx)$ outside $Z$ for which the same three decoders agree with their received words at both endpoints. If two distinct scalars each have a genuine singleton error somewhere, then $2|Z|+|A\cup\{0\}|< 2d$. For nonzero evaluation sites this gives $2|Z|+|A|\le 2d-2$. Two independent parity checks for the four scalar labels give check polynomials $P,Q$. Their projective value at each singleton error identifies its label. Removing the common nodal factor from $P,Q$ leaves a nonzero folded determinant $P(gX)Q(X)-P(X)Q(gX)$ whose roots include $A$. Its value at zero is zero and its top coefficient cancels, giving two extra units of saving. Nonvanishing only needs the order of $g$ to exceed the degree. [General four-fit theorem](../../../ArkLib/Research/ProximityGap/Frontier/SyndromeMotion.lean)

In particular take **any field and coset of order $4h$**, $h\ge2$, in its multiplicative order, and cut the coset into four consecutive blocks of length $h$. Suppose four degree-$<2h$ polynomials each agree off their assigned block, and all four also agree at the first site of **one** block. Here $|Z|=1$ and $|A|=4(h-1)-1$, contradicting the bound as soon as two distinct decoders each have a genuine error. At least two distinct scalar words thus belong to the code globally, putting both received rows in the code. `not_mca_of_four_arcs` directly excludes the literal MCA event at **every** radius for every scalar under these fits. The locations of the four error sets matter to this conclusion. The kernel checked all seven audited theorems in the cyclic argument with `propext`, `Classical.choice` and `Quot.sound`. [Literal MCA corollary](../../../ArkLib/Research/ProximityGap/Frontier/SyndromeMotion.lean)

**Quartic obstruction at the last predecessor.** At 715827881 errors any overbudget family of $2n+1$ bad scalars forces each available degree-four interpolant of the indicated weighted support to have identically zero coordinate discriminant or generic gcd degree at least **290804865** between that discriminant's two binary first partials. A squarefree generic discriminant permits at most **1772** witness parameters. In a witnessing fiber the polynomial root $P_z$ supplies a squared binary factor of degree 290805079 in the quartic discriminant, including all contacts at infinity. A nonzero Sylvester minor bounds the number of fibers with so much extra multiplicity. The lower-degree and generically highly singular possibilities remain. [Proof and exact constants](second-prime-quadratic-discriminant.md)

**Number of heads needed in any earlier second-prime counterexample.** In a putative overbudget selection at $e\le2r-1$, a secant carrying 513 chosen witnesses has core size at least $t-\lfloor e/512\rfloor\ge356515842$. Two such secants exceed the two-core total cutoff by at least four. Thus at most one secant contains more than 512 chosen witnesses. It contains at most $e+1$; all other lines contain at most 512. Covering the $2n+1$ witnesses would require at least $1+\lceil(2n+1-(e+1))/512\rceil\ge2796204$ distinct affine decoded heads. The conclusion counts actual affine lines in the scalar-polynomial space and allows arbitrarily many fresh sites per witness.

### Exact degree-one boundary for shifted first-order interpolation

For the actual shifted DKT slot inequality with positive multiplicity, a positive first-derivative cap and total jet degree one, the first graded rank is one at multiplicity one and $2m-2$ at multiplicity $m\ge2$. The zeroth graded rank is $m$. A strict slot surplus at any challenge weight requires $3A\ge 2n+D$, which implies $A^2\ge nD$. At line weight one this condition is also sufficient: multiplicity two and height $2(n-A)+1$ already give the surplus. Degree zero cannot have a surplus when $A\le n$.

Consequently every successful positive-cap certificate with $A^2<nD$ incurs the optimized exception-charge floor $(n-A)(1+\max(2D-3,0))$, including its minimization over every permitted split. At the production half-rate test with $n=2^{30}$, $D=2^{29}-1$ and $A=89\cdot2^{23}$, the numerical charge exceeds $2^{58}$ for every such passing certificate. The rank evaluation, exact degree-one classification and charge implications all pass the kernel with standard axioms. [Degree-one boundary and optimized charge](../../../ArkLib/Research/ProximityGap/Frontier/FirstOrderDegreeOneBoundary.lean)

**Double multiplicity reduces the total degree to twelve.** Choose $0\le j\le10$, $0\le i\le12-j$ and $0\le a<2t-jd$. Impose vanishing of $Q$, $Q_X$ and $Q_Y$ on each entire received line. These restrictions have scalar degree at most 12, 12 and 11, so the constraint count is $38n$. The $88(2t)-330d$ variables exceed it by exactly $44,739,866$. For a rich fold, $W(X)=Q(X,\gamma,q(X))$ and $W'(X)$ both vanish at its $t$ agreements, by $W'=Q_X+q'Q_Y$. Each agreement supplies a double root, including over fields of positive characteristic. The bound $\deg W<2t$ proves $W=0$. Lean verified the literal polynomial both here and in the quartic statement, with standard kernel axioms. [Second-order interpolation theorem](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeQuarticInterpolation.lean)

Over $K=\mathbb F(X)$, take the greatest common divisor of the quartic and the degree-twelve polynomial in $K[\Gamma,Y]$. After cancelling it the residual curves are coprime. Projective Bézout bounds their affine common points by $34\cdot12=408$. Consequently a single divisor of value degree at most four **and** total degree at most twelve covers all but 408 of any family of distinct rich labels. For a family of at least $2n+1$ this divisor is nonconstant. This Bézout corollary is a written deduction from the two formally checked interpolation theorems.

For first-order interpolation with $j\le v$ and $i+j\le s$, the exact surplus is $\sum_{j=0}^{v}(s+1-j)(t-jd)-(s+1)n$ when $v\le s$ and $vd<t$. At the predecessor the coefficient of $s+1$ is negative for $v=1,2,3$, and the subtracted term $\sum_j j(t-jd)$ is nonnegative. Thus none of those three value-degree caps passes this particular dimension test. For $v=4$ the first passing total degree is $s=34$, with surplus $595$. The interval where the first-order degree-three count eventually passes starts at $t=369098751$ ($e\le704643073$), obtained from $4t>n+6d$. This is an interpolation feasibility criterion.

### Approximate multipliers with coordinate-dependent shifts

At either designated production prime, fix any nonzero slope $a$ and nonzero scale $v$. At most **47,980,317** points $x\in H$ allow $ax+vt\in H$ for some $1\le t\le 2^{20}$. Even allowing either sign of $t$ covers at most **95,960,634** points, less than 9% of the subgroup. For any single nonzero shift in the field the corresponding cap is **46,341**. This rules out transporting a period by matching a dense fraction of the domain after such coordinate-dependent corrections.

Here is the general count. Write $M_t=|\{x\in H:ax+t\in H\}|$ and let $T$ be a set of nonzero shifts lying in distinct multiplicative $H$-cosets. With $H=-H$ and the fourth additive-energy floor, the exact Sidon implication gives at most two representations of each nonzero difference. For every $t\in T$, ordered unequal solutions $x,y$, and $h\in H$, form the quadruple $(hx,hy,h(ax+t),h(ay+t))$. The first two entries are distinct. Their difference times $a$ fixes the difference of the last two entries, giving at most two possibilities. The first and third entries recover $ht$. Transversality recovers $h,t$ and then $x,y$. Thus $\sum_{t\in T}M_t(M_t-1)\le2(n-1)$. Cauchy–Schwarz gives $S^2\le |T|(S+2(n-1))$ for $S=\sum_{t\in T}M_t$. The single-shift bound also follows by counting unequal pairs by $(ax+t)/(ay+t)$. The Lean kernel checked the pair injection, incidence bound, constants, and fourth-floor implication. Specialization to the two named primes uses the prior exhaustive fourth-moment computation and the exact modular distinctness check through $2^{20}$. [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/AffineMultiplierOverlap.lean) · [Power-residue check](../../../scripts/probes/probe_prime_field_multiplier_height.py)

The same injection now gives a kernel-checked bound over every finite field, with no fourth-energy-floor assumption. For every nonzero slope, $n^2+n\sum_{t\in T}M_t(M_t-1)\le E_2(H)$. In fact the off-diagonal weighted bound is $\sum_{r\ne0}r_H(r)r_H(ar)$, with $r_H$ the signed difference profile. Dilation permutes all residues, so $2uv\le u^2+v^2$ bounds its full mixed energy by $E_2(H)$. The zero difference contributes exactly $n^2$. Hence any independent energy bound $E_2(H)\le Cn^{2+\alpha}$ excludes a positive fraction of successful coordinate-dependent shifts when $|T|=o(n^{1-\alpha})$, by Cauchy–Schwarz. Shift transversality remains a hypothesis. [General weighted bound](../../../ArkLib/Research/ProximityGap/Frontier/AffineMultiplierOverlap.lean)

### An unconditional half-rate bound beyond unique decoding by puncturing

For every finite field and every injective Reed–Solomon domain of length $n$ and dimension $k$, let $M$ be the actual bad-scalar count at $e$ errors. For $c<e$, $k+1\le n-e$ and $n-c=k+2(e-c)$, Lean proves $M\binom ec\le\binom nc U(n-c,e-c)$, where $U$ is the exact unrestricted endpoint numerator above. The proof retains a noninterpolable $(k+1)$-subset while shrinking an MCA witness to exactly $n-e$ sites. Erasing any $c$ of its other sites gives a witness on the punctured code, and counting these incidences proves the inequality. At $n=4h=2^{30}$, $k=2h$, $e=h+1$ and $c=2$, this gives **$M\le48h-60=12884901828$** for every row pair, with no condition on a locator or an affine decoder head. The number exceeds the two named budgets $n$ and $2n$, so their smooth-domain threshold brackets stay open. Both the general theorem and the numerical consequence passed Lean and the two admission gates with only its standard axioms. [Puncturing theorem and production bound](../../../ArkLib/Research/ProximityGap/Frontier/ApolarEndpointPuncture.lean)

The local multiplicity has an explicit obstruction on the named smooth domain. Partition $H=\mu_{4h}$ into four $h$-power fibers. For either named prime these are the full fibers in the whole field. Puncturing two points in one fiber leaves three complete fibers, and the power-fiber rows attain the $3h$ local upper. If the two points lie in different fibers, two complete fibers remain; each omitted point is also a bad label because every other site of its fiber is still present. Thus the *independent* local worst-case counts are at least $3h$ for $4\binom h2$ pairs and $2h+2$ for $6h^2$ pairs. Their sum divided by $\binom{h+1}2$ is at least $36h-24+24/(h+1)$. Even replacing each local bound with its exact domain-specific maximum cannot make this double count certify either named budget. Different punctures may require different row pairs in this lower calculation. [Full and singly erased power fibers](../../../ArkLib/Research/ProximityGap/Frontier/PowerFiberEndpoint.lean)

### General-multiplicity Hodge bound at half rate

A written argument gives at most $2n$ MCA-bad labels through **298,250,000 errors** at half rate in the second named prime, on every injective domain of production length and at every positive interleaving width. At a coordinate fibre on the normalized cover, truncate the valuations of the received function between zero and the fibre multiplicities. The resulting divisor has negative self-intersection bounded by its parameter degree times the scalar/value height. The Hodge index theorem compares its deviation from the agreement indicator with the total horizontal ramification. A triple of sections off one affine line has at most $d$ common agreements, yielding a lower variance bound even when the entire coordinate fibre maps into the received line. Two simultaneous mixed interpolants and an eight-head count give the numerical claim. The finite certificate validates the two interpolation ranks, seven factor limits, all degree partitions, and the final fresh-agreement count. The focused locked build passed 3,156 jobs, and independent kernel replay accepted the 18,827 transitive declarations for the six formal components. [Proof and geometric hypotheses](hodge-section-variance.md) · [Exact arithmetic](../../../scripts/probes/probe_hodge_section_variance.py)

### Half-rate safety at 282,513,456 errors

The final good count for the second named half-rate field is now at least **282,513,456**, giving the first-failure floor **$282513457/1073741824$**. The written upper bound is universal on injective domains of this length in characteristic greater than 468. A multiplicity-three quartic of total degree 58 contains every rich section. For a factor of value degree $b=2,3,4$, a reverse Hessian bounds the total local multiplicity. A second interpolation with unrestricted value degrees subtracts the exact dimension of all multiples of this factor. The resulting surplus is concave in the factor's weight and is positive at each of its six required endpoints. Hence the factor carries at most $b n/2$ bad labels, bounding the complete quartic by $2n$. The least surplus is exactly $46546415372454784/19$. Independent kernel replay accepted all 16,737 transitive declarations for the formal interpolation and arithmetic, and the locked target build passed 1,978 jobs. The finite checker evaluates the capacity both by direct summation and by a closed formula. [Written proof and exact certificate](half-rate-unrestricted-jets.md)

### The half-rate predecessor and its operational floor pass Lean

At 282,513,456 errors, every received pair on every injective half-rate domain of length $2^{30}$ in characteristic greater than 468 has at most **2,147,478,658** MCA-bad scalars. A nonlinear factor of value degree $b=2,3,4$ carries at most $536870912b-5048$ labels. The proof bounds the jet constraints using the received Hessian orders, bounds the subspace of multiples in both degree windows, and constructs a section outside that subspace. The linear cap is 282,513,457 labels. The sum of the value degrees is at most four and the vertical part adds at most 58 exceptional labels. On the second production prime the resulting count is 4,990 below budget, which proves the operational lower bound **282513457/1073741824** for every positive interleaving width. Lean reports only the three standard axioms for the family cap, error probability, and threshold floor. Independent con-leche replay accepted all 34,249 transitive declarations in verified mode. [Population and floor](../../../ArkLib/Research/ProximityGap/Frontier/HalfRatePopulationCover.lean) · [Proof and exact arithmetic](half-rate-unrestricted-jets.md)

### Half-rate MCA safety beyond unique decoding at the second named prime

For the second named field at $n=2^{30}$ and dimension $2^{29}$, the good half-rate MCA counts now extend through **269,812,048 errors**, giving an operational supremum of at least **$269812049/n$**. This is an unconditional written proof for every injective evaluation domain of this length over either named field. For $268435457\le e\le269812048$, it bounds the number of bad scalars by $4(e+1)$, always less than the second field's budget $2n$. At the first successor $e=268435457$ the sharper uniform cap **$n+3=1,073,741,827$** replaces $12n-60$. An over-budget first-field example at this successor would require four collinear affine heads with a degree-one common direction and exactly one uncovered coordinate.

A value-quartic, total-degree-14 polynomial interpolates all bad-scalar decoders with multiplicity three on each received site line. For any factor carrying more than 14 million labels, a larger space of interpolants forces a high-dimensional residual polynomial module. Its basis weights, horizontal factors and local intersections exclude all nonlinear factors of value degree two through four by the reverse Hessian bound. A large linear factor is an affine head, giving the four-head count. The exact checker passes all 23 finite margins. The multiplicity and residual-module proof is written mathematics; earlier apolar and puncture bounds remain the kernel-checked general upper results in this range. [Proof and numerical certificate](half-rate-successor-multiplicity.md)

The interpolation step of this upper bound now passes the Lean kernel. For arbitrary received rows, the code produces the actual nonzero weighted trivariate surface, proves that it contains every decoder with 803,929,776 agreements, and certifies a base-field interpolation dimension of at least $247782756\cdot1000001$ at the larger cutoff. Independent `con-leche --verified` replay accepted 17,358 declarations for five public endpoints. [Mixed Hasse jets and production specialization](../../../ArkLib/Research/ProximityGap/Frontier/HalfSuccessorJetInterpolation.lean)

The same actual jet kernel has rank at least **247,782,756 over the rational function field in the scalar**. A full square minor selects coordinate slots separating the span. Each selected slot is an injective encoding of at most 1,000,001 base-field coefficients, so the proved base-field dimension transfers across the change of field. [Kernel-checked function-field rank](../../../ArkLib/Research/ProximityGap/Frontier/HalfSuccessorJetRank.lean)

### A smooth-domain successor bound from the product of the errors

At $n=4h$ and dimension $2h$, let $L_T$ be the actual affine syndrome of the two received rows on $\mu_n$. Suppose its apolar locator is $Xq(T,X)$ through multiplier degree $h-1$, with $\deg_X q\le h-2$ and $\deg_Tq\le l$. These hypotheses place two specified roots of the homogeneous degree-$h$ locator at $0,\infty$. Define $C(T)=L_T(qX^{h+1})$ and $Z(T)=L_T(q)$. Unless $C=\zeta Z$ identically for one $\zeta\in\mu_n$, the total number of actual bad scalars at **$h+1$ errors** is at most **$(l+1)n$**. Thus a fixed such locator meets **both** named budgets and a parameter-degree-one such locator meets the **second** named budget. No common affine decoder head or prescribed numerator ratio is required. The necessary fixed roots and moment condition are hypotheses on the received pair.

Indeed any witness can be represented by $h+1$ error sites, including zero weights when necessary. With $G_E$ their vanisher, the checked atomic identity gives $G_E(0)Z(t)=-C(t)$. Both sides come from global syndrome tests of degrees at most $2h-1$, so there is no decoder-dependent leading moment. As $G_E(0)^n=1$, all bad scalars are roots of $C^n-Z^n$. Its degree is at most $(l+1)n$. The proof also checks over the rational function field that an identically vanishing polynomial is exactly the exceptional proportionality above. The focused locked Lake build completed 9352 jobs. An independent `con-leche --verified` replay accepted all 23,869 declarations for both public conclusions. The source and axiom-output gates passed with only the standard axioms. [Actual smooth-family bound and degeneracy criterion](../../../ArkLib/Research/ProximityGap/Frontier/ApolarSmoothProduct.lean)

### Moving the two finite roots cannot preserve a small error-product fiber

At $n=2^{30}$ in either named prime field, choose distinct finite $a,b$ with $a\ne0$, and discard $a,b$ from the smooth evaluation domain. For every $1\le m\le2n$ and every $1\le r<|H\setminus\{a,b\}|$, the $m$-th powers of the products $\prod_{y\in E}(y-a)/(y-b)$ over the $r$-element subsets $E$ take at least two values. This includes the $h+1$ error sites at the first rate-half successor. Thus a coordinate change sending such a pair of roots to zero and infinity cannot yield a uniform product test meeting either named budget using the domain alone. Particular received rows may still constrain their actual error sets.

For any constant $K$, at most **99,090,433** eligible sites satisfy $(x-a)^m=K(x-b)^m$. For $m<262144$ this follows from injectivity and the ordinary $m$-th-root bound. For larger $m$ the cleared-derivative count gives $2048|S|\le4095+63n+63m$. If all $r$-site products had the same $m$-th power, exchanging one site at a time would put all $n-2$ or more eligible sites in a single fiber. The locked Lake build passed and an independent `con-leche --verified` replay accepted 17,722 declarations for the cardinality estimate and the product obstruction. Lean reported only its three standard axioms. [Verified uniform obstruction](../../../ArkLib/Research/ProximityGap/Frontier/ApolarSmoothProductObstruction.lean)

### Named prime fields, half rate, one error beyond unique decoding

At $n=4h=2^{30}$, $k=2h$ and $e=h+1=268435457$, one explicit stack on the smooth subgroup in **each named production field** has exactly **$3h+2=805306370$ MCA-bad scalars**. Its unique projective degree-$h$ apolar locator at every nonzero parameter is $Y^h$. For every bad scalar $t$, the divided polynomial at zero is $t/G_C(0)\ne0$, so the domain-vanisher divisibility used at the predecessor fails even as an ordinary point evaluation. For an arbitrary atomic support with $|E|=s+2$, Lean proves that all nonzero errors are roots or all are missed, and proves the replacement polynomial identity $G_EW_f+c=f\sum_y w_y G_{E\setminus\{y\}}$ with $c=\lambda(fY^{s+1})$. Its pinned axiom audit was standard. An independent exhaustive verifier considered all 28,048,800 size-nine error supports for $\mathrm{RS}(32,16)$ over $\mathbb F_{97}$, recovered exactly 26 scalars, and checked each original no-joint witness. The production count is a written proof. It stays within both budgets. [Three-coset family and exact proof](apolar-successor-three-cosets.md) · [Kernel-checked first-defect identity](../../../ArkLib/Research/ProximityGap/Frontier/ApolarSuccessorDefect.lean) · [Exhaustive verifier](../../../scripts/probes/probe_apolar_successor_three_cosets.cpp)

On the same successor step, any pair represented as $N_0/f,N_1/f$ with $\deg f=h$, no poles on the domain and $\deg N_i\le3h-1$ stays within the first budget $n$ whenever a single decoded affine head carries twelve bad parameters. This bounds **all** bad scalars of that pair, including the other decoders. The proof constructs a list of at most four ordinary low-degree polynomials and assigns all parameters from its nonsingleton classes to distinct original domain sites. The fixed-pole and twelve-label hypotheses remain necessary inputs to this result. [Auxiliary-list proof](apolar-successor-three-cosets.md#a-fixed-rational-pencil-with-a-twelve-point-secant-stays-within-the-first-budget)

For any received pair, Lean now proves a first-budget violation at this step requires **at least 268435454 new scalar witnesses**, and a second-budget violation requires **at least 1342177278**. On every new scalar the actual decoder has exactly $h+1$ errors, every nonzero middle apolar locator avoids every error, its projective kernel has at most one point, and the preceding catalecticant is injective. The actual-family proof passed the pinned kernel and forbidden-token gate. [Successor population and rank](../../../ArkLib/Research/ProximityGap/Frontier/ApolarSuccessorPopulation.lean)

For fixed off-domain rows $N_i/f$ with $\deg f=h$ and $\deg N_i\le3h-1$, a single affine decoder head carrying **five** labels now suffices for the whole-stack cap $M\le n$ on either named field. The written proof passes through scalar-normalized error-set polynomials. All nonsingleton classes consume distinct domain roots. Johnson counting controls the singleton classes up to reduced numerator degree $h/4-1$, including when no rich head was assumed and a reduced ratio of that degree is available. At the remaining five-label endpoint $j=h/4$, a larger agreement set for the known head permits a weighted count giving $M\le194$. Moving locators, domain poles, and higher-degree fixed pencils with heads of size at most four remain open. [Five-label proof and exact weighted arithmetic](apolar-successor-three-cosets.md#a-fixed-rational-pencil-with-a-five-point-secant-stays-within-both-named-budgets)

## Exact unrestricted rate-half extremum and a noncoset threshold

For every $l\ge2$, at length $n=4(3l+1)$, dimension $k=n/2$ and $e=3l$ errors, every pair on every injective finite-field evaluation domain has at most **$3l+3$ bad scalars**. Arbitrarily large prime fields attain equality. Choose three complete fibers of the $(e+3)$-rd power map, pad to $n$ sites, and cube the selected coordinates. Every cube label has three selected preimages, giving exactly $e+3$ labels. A single pair of received words witnesses the actual MCA event at each label. The kernel also checks the prime supply for every $l$. [Uniform upper bound and arbitrarily large primes](../../../ArkLib/Research/ProximityGap/Frontier/CubicApolarExtremum.lean) · [Finite power fibers and MCA witnesses](../../../ArkLib/Research/ProximityGap/Frontier/CubicApolarAttainment.lean)

For $n=2^{30}$ and $p=91343852673653315610116111617434743158930931713$, the union has 805306374 sites and leaves 268435450 padding sites. At $e=268435455$ the resulting code has exact worst-case MCA probability **$268435458/p$**. Its first 128-bit failure occurs at that error count, and its good radii at every positive interleaving width satisfy **$\delta<268435455/1073741824$**. The prime supports the official dyadic subgroup. The constructed domain contains 1 and a primitive cube root whose $2^{30}$-th powers differ, so it lies in no level set of $X^{2^{30}}$. The concrete count, exact probability, and real-radius threshold use only the standard Lean axioms. [Concrete extremum and threshold](../../../ArkLib/Research/ProximityGap/Frontier/CubicApolarExtremum.lean) · [Mathematical construction](cubic-apolar-sharpness.md)

### Beyond-Johnson list bounds at every interleaving width

For every positive integer $b$, every prime $p$, every injection of $n=128b$ points into $\mathbb F_p$, and every finite interleaving width, the respective worst-case list sizes at radii $39/128,67/128,86/128,99/128$ are at most $173373n,113975n,58872n,52349n$ at rates $1/2,1/4,1/8,1/16$. The proof establishes the scalar bounds over fields of characteristic zero or at least $n$. It then packs a received column into a polynomial in an indeterminate over the prime field and applies the scalar bound in the rational-function field. Distinct columns remain distinct, so agreement counts are preserved at every width. The four width-independent bounds passed the repository's focused Lean check with only the three standard kernel axioms. The line-MCA bounds at these radii still require a separate exceptional-parameter estimate. [Four interleaved list bounds](../../../ArkLib/Research/ProximityGap/Frontier/ScaledFirstOrderSecurity.lean)

### Low-degree factors of the quartic cannot carry a second-prime violation

At the last open predecessor $e=715827881$, put $t=357913943$, $d=67108863$, $n=1073741824$ and $T=t-1$. Factor the known interpolant in $\overline F[X,\Gamma,Y]$ after removing factors of $X$ alone. Each factor inherits weighted degree $\deg_X+d\deg_Y\le T$ on monomials and total $(\Gamma,Y)$-degree at most $34$, by additivity of the corresponding weighted degrees on products. Each selected witness $(\gamma,P_\gamma)$ belongs to at least one factor over $\overline F(X)$. A factor independent of $Y$ can accept only roots of any of its nonzero coefficient polynomials in $\Gamma$; all such factors together can account for at most 34 scalar labels.

An irreducible factor $D=A(X,\Gamma)Y+B(X,\Gamma)$ of degree one in $Y$ contains at most **184** selected witnesses unless it is itself an affine line over $\overline F(X)$. Indeed primitive normalization over $\overline F[X]$ makes $D(x,\Gamma,Y)$ nonzero at each site. Put $U=\{x:D(x,\Gamma,u_0(x)+\Gamma u_1(x))\equiv0\}$. Outside $U$ at most 34 scalars agree at each site. With $M=185$ chosen witnesses this gives $|U|\ge(Mt-34n)/(M-34)$. At every site of $U$, $A(x,\Gamma)$ is nonzero of degree at most 33, so at most 33 witnesses can miss it. The 35 witnesses with fewest misses on $U$ each miss at most $33|U|/(M-34)$. Any three of these share at least $1544756586828/22801>d$ positions. Their interpolation determinant in the scalar and polynomial coordinates vanishes, so all 35 lie on one nonvertical affine secant over $F(X)$. The restriction of $D$ to this line is a polynomial in the scalar of degree at most 34. Its 35 zeros force the line to divide $D$.

Lean bounds every irreducible factor of degree two in $Y$ by **330** chosen witnesses, including all degenerate scalar specializations. Let $D$ be its discriminant with coordinate $X$ as the outer polynomial variable. Since the coefficients of $Y^2,Y,1$ have parameter degrees at most $32,33,34$, the parameter degree of $D$ is at most $66$. Factor $D=E^2H$ with $H$ squarefree. When $\deg_X H>0$, each irreducible coordinate factor has nonzero derivative because its degree is below the characteristic. Thus the derivative resultant of $H$ is nonzero. Outside the at most 66 zeros of the coordinate-leading coefficient of $D$, any square specialization of $D$ gives a degree-preserving square specialization of $H$. Its Sylvester corank is at least half of $\deg_X H$, since a square root divides both $H$ and its derivative. Each corank contributes at least that much to the order of vanishing of the determinant. Summing these orders bounds the regular specializations by $4\deg_\Gamma H\le264$. The [matrix and Sylvester lemmas](../../../ArkLib/Research/ProximityGap/Frontier/SquareSpecialization.lean), [nonvanishing of the squarefree resultant](../../../ArkLib/Research/ProximityGap/Frontier/SquarefreeCoordinateResultant.lean) and [actual quadratic population bound](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeQuadraticFactor.lean) all pass Lean.

For the complementary case, Lean proves the stronger bound **184**, including all exceptional scalars, in [SecondPrimeParametricQuadratic.lean](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeParametricQuadratic.lean). Write the factor as $AY^2+BY+C$ and its discriminant as $s(\Gamma)V(X,\Gamma)^2$. At any coordinate where the received affine value $L$ solves the quadratic identically in $\Gamma$, one has $(2A_xL+B_x)^2=sV_x^2$. If $V_x$ were nonzero, clearing its denominator would make the global discriminant a square in the coefficient fraction field, contradicting irreducibility. Consequently $2A_xL+B_x=0$. Primitivity forces $A_x\ne0$, so every selected witness agrees there except possibly at the at most 32 roots of $A_x$. Every other coordinate permits at most 34 agreeing scalars. With 185 witnesses the preceding incidence argument gives 35 on one secant, while restriction to any secant has at most 34 roots for a nonlinear irreducible factor.

At the actual predecessor, Lean's `actual_cubic_or_quartic` now shows that any pair with more than $2147483648$ bad scalar labels produces an interpolant with either an irreducible cubic carrying at least $1431655733$ labels and weight at most $290805098$, or an irreducible quartic carrying at least $2147483615$ and weight at most $302954072$. The weight uses coordinate degree plus $67108863$ times the value degree.

Thus an overbudget row pair forces **every** such interpolant to have an irreducible factor of degree at least three in $Y$. If all positive-$Y$ factors had degree at most two, the nonlinear factors would each contribute at most 4128 witnesses, there would be at most four, and the affine line factors together could account for at most $e+1+3\cdot512$ by the two-core result. Adding the 34 parameter exceptions still falls below $2n$. In particular, for an actual degree-four interpolant the generic quartic discriminant cannot vanish identically: in this characteristic a repeated positive-$Y$ factor leaves no irreducible factor of $Y$-degree three or four. The persistent high-multiplicity discriminant of a separable cubic or quartic remains an open case.

## 2026-11-21 · Exact count at the rate-half unique-decoding endpoint

At $n=4h$, $k=2h$, $e=h$, $h\ge3$, the maximum over finite fields, arbitrary injective evaluation domains and received pairs is exactly $3(h+1)$. The universal cubic bound gives the upper side. To attain it choose three disjoint power fibers of size $h+1$ as part of the domain. Each site $t$ is a separate bad scalar: omit the other $h$ sites of its fiber. Polynomial division gives a folded neighbor on the complement, where the second row has degree one less than the witness size and at least $k$. The same rows work for all three fibers. At production length this gives **805306371** bad scalars, attained on an explicitly constructed domain over $p=267268857013743962100724606304616304664727519233$. Its 128-bit budget is **785432578**. The universal predecessor cap gives the first bad error count **268435456** on this domain. Exhaustive finite checks reproduced 12 and 15 bad scalars at lengths 12 and 16. [Derivation and verification](rate-half-apolar-endpoint.md) · [General constructive lower bound](../../../ArkLib/Research/ProximityGap/Frontier/PowerFiberEndpoint.lean) · [Universal upper bound](../../../ArkLib/Research/ProximityGap/Frontier/ApolarHalfBreakpoint.lean)

For the smooth subgroup of order $4h$, when $h$ is a power of two with $h\ge2$ and $p>(4(h+1))^2$, no degree-$(h+1)$ polynomial has two full fibers in that subgroup. The first $h$ power sums of two such fibers agree. Cyclotomic norm divisibility forces their signed difference to be antipodally invariant, contrary to their disjoint odd cardinalities. This written obstruction applies to both named primes. [Proof](rate-half-apolar-endpoint.md#why-a-different-polynomial-cannot-transplant-this-example-to-the-smooth-subgroup)

### The zero-derivative-cap shifted slot test has exactly the Johnson boundary

For $0<D\le A\le n$ and **each fixed challenge weight** $\ell$, there exist multiplicity, total jet degree and height giving a strict zero-cap slot surplus **if and only if $A^2>nD$**. This includes the integer rounding at the final column layer. Writing $r=mA\bmod D$, twice $D$ times the full source count is $(mA)^2+DmA+r(D-r)$. Since $r\le m(A-D)$, the full count is at most $m(m+1)A^2/(2D)$. Every source prefix is dominated by its row prefix when $A^2\le nD$, and Abel’s inequality preserves this domination under the actual decreasing height weights. Conversely, $m=D(n+1)$ and total jet cap $A(n+1)$ give a strict unweighted surplus at $A^2>nD$, which persists at a sufficiently large finite height. [Exact Johnson boundary](../../../ArkLib/Research/ProximityGap/Frontier/FirstOrderZeroCapJohnson.lean)

For $D<A\le n$ and $A^2\le nD$, any successful shifted slot test, over **all choices** of multiplicity, first-derivative cap, total jet cap, height and challenge weight, forces the optimized exceptional-count charge to be at least $(n-A)(1+\max(2D-3,0))$. Zero multiplicity yields zero columns, zero first-derivative cap is excluded by the exact Johnson boundary, and total degree one with a positive derivative cap would imply $3A\ge 2n+D>3\sqrt{nD}$. At $n=2^{30},\ D=2^{29}-1,\ A=89\cdot2^{23}$ the resulting numerical charge is greater than $2^{58}$. This is a limitation of the certificate cost at the $39/128$ test radius. A matching statement about the actual count of bad challenges is still open. Five kernel-checked declarations use only the standard axioms. [All-parameter lower bound](../../../ArkLib/Research/ProximityGap/Frontier/FirstOrderZeroCapJohnson.lean)

**Cyclic cubic specialization.** For a cubic with generic nonzero square discriminant, the horizontal specialization obstruction also admits a coordinate-degree-independent count. Cardano's Lagrange resolvent is a polynomial of parameter degree at most $3h$. At any good specialization with one polynomial root all three specialized roots lie in the rational-function field, making the resolvent a cube. A squarefree Sylvester minor applied to the union of coordinate factors with exponent one or two modulo three bounds generic exceptions by $25h$. Otherwise the rescaled cubic splits into polynomials in the coordinate after a parameter-only cube-root extension. Dividing by the original leading coefficient gives rational functions, so the conclusion alone does not give original polynomial heads. [Proof and hypotheses](second-prime-quadratic-discriminant.md)

At the last predecessor an irreducible cyclic cubic of the quartic's weighted height and parameter degree at most 34 consequently carries fewer than **3,000,136** selected scalars. Its explicit Kummer parameter gives norm degree at most 513 for the folded agreement at a fixed ordinary site. A million polynomials on one component would force all but 3,650 onto a single polynomial secant, making that secant a generic linear factor of the cubic. The noncyclic cubic case has no such rank-three Kummer parameterization over the original coefficient field. [Argument](second-prime-quadratic-discriminant.md)

### Fixed error regions restrict which four scalar labels can occur

Take four fixed coordinate sets $U_0,U_1,U_2,U_3$ on any field. At every site of $U_i$, all the decoders except possibly $i$ agree with their received words. Fix three distinct labels and vary the fourth, even allowing a different received pair and new polynomials at every fourth label. If $|U_0\cup U_2|,|U_1\cup U_3|\ge k$ and some genuine singleton miss occurs off label 1 in each realization, then **at most $|U_3|$ fourth labels are possible**. Normalize the two parity checks to $P=0$, $Q=0$, $P=Q$, $P=\lambda Q$ on the respective sets. Every linear relation among the vectors $Q|_{U_3}$ persists after multiplication by their respective normalized labels $\lambda$. Interpolation on the two unions proves this relation. Distinct $\lambda$ then give independent vectors in a space of dimension $|U_3|$. [Arbitrary-domain theorem](../../../ArkLib/Research/ProximityGap/Frontier/FourSupportSpectrum.lean)

An exact scalar constraint holds for **four complete fibers of a common monic degree-$h$ polynomial $H$**, each of size $h$, with degree-$<2h$ decoders. Let $\alpha_i$ be the four fiber values and let $\gamma_i$ be the decoder labels. A genuine singleton miss away from label 1 forces $\operatorname{cr}(\gamma)=\operatorname{cr}(\alpha)$, where the normalization sends entries $0,1,2$ to $0,\infty,1$. Indeed $P=(H-\alpha_0)p$ and $Q=(H-\alpha_1)q$ for degree-$<h$ quotients. The $h$ sites of fiber 2 force $p,q$ to be proportional as polynomials. The condition on fiber 3 then determines the ratio. Taking $H=X^h$ gives the four interlaced subgroup cosets in every smooth domain of size $4h$. All five audited declarations depend only on the three standard axioms. [Four decoding polynomials on complete fibers](../../../ArkLib/Research/ProximityGap/Frontier/FourSupportSpectrum.lean)

### A moving cubic improves the rate-sixteenth bound at the second prime

For $n=2^{30}$, $d=2^{26}-1$, the second prime, and any injective domain, every pair of words stays inside the $2n$ bad-scalar budget through **655110340 errors**. Thus the first bad Hamming count is at least **655110341**. At $418631484$ agreements a total-degree-five interpolant and a value-degree-three interpolant both contain every rich witness. A cubic common component of total degree five carrying witnesses with nonzero generic $(d+1)$st coordinate derivative contributes at most $21+32d=2147483637$ scalar labels, eleven below budget. This follows by clearing the implicit derivative denominator and counting the parameter degree of the actual Sylvester resultant. If that derivative vanishes generically, truncated Taylor expansion and a separate $X$-degree bound strictly below the characteristic produce a polynomial section over an algebraic extension of the parameter field. Such a section either is an affine codeword head or carries at most 14 witnesses. The written proof also sums the lower-degree factors and isolated points. The count applies to every prime exceeding $22(d+1)(t+1)$; its translation to a first-bad radius here uses the second prime's budget. [Complete written proof](second-prime-moving-cubic.md) · [Lean interpolation](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeQuarticInterpolation.lean) · [Lean resultant count](../../../ArkLib/Research/ProximityGap/Frontier/WeightedSylvesterDegree.lean)

At the still-open predecessor of the three-core attack, a factor of total degree at most 34 carrying 118 rich scalars must contain the entire received scalar line on at least $d+1$ sites. If the factor has a polynomial section over an algebraic extension of the parameter field, the field norm on those sites and interpolation force an affine head. The site count and norm implication passed the Lean kernel. The moving-cubic theorem above is a written proof with checked ingredients; an end-to-end Lean declaration for its derivative argument is pending. The nearby two-direction consistency-lifting preprint is available locally. [Lean site and norm proof](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeComponentIncidence.lean) · [Harsha et al.](https://arxiv.org/abs/2611.09183)

## Second-prime quadratic bound with local cancellation at every evaluation coordinate

For $n=2^{30}$, $d=2^{26}-1$, and prime characteristic $p>2n$, the quadratic interpolation method gives a safe integer allowance $e=648719018$ at budget $2n$. Thus the second prime has supremum at least $648719019/n$. This advances the earlier quadratic bound by 148 coordinates. The proof below refines the [quadratic discriminant argument](second-prime-quadratic-discriminant.md). It is a written proof with exact numerical comparisons.

Set $t=425022806$ and $h=187904820$. The quadratic dictionary $j\le2,\ i+jd<t,\ j+\ell\le h$ has $3ht-(3h-2)d=n(h+1)+2$ monomials. Write the interpolant as $aY^2+bY+c$. Every selected candidate $P_z$ satisfies the polynomial identity $aP_z^2+bP_z+c=0$ upon specializing $Z=z$.

For $a\ne0$, homogenize in the coordinate variable to degrees $t-1-jd$ for each coefficient of $Y^j$. The binary discriminant $\Delta=b^2-4ac$ has even binary degree $2(t-1-d)$ and parameter degree at most $2h$. Every witness specializes it to a binary square, by homogenizing $P_z$ to degree $d$. If $\Delta\ne0$, remove square factors and vertical factors to write $\Delta=s(Z)V^2H$, with $H$ squarefree and homogeneous in the two coordinate variables, and without any parameter-only factor. Its binary degree $r$ is even. If $r>0$, the two binary first partials have nonzero Sylvester resultant over $\bar F(Z)$, since $p>r$ and $H$ is squarefree there. Except where $s(z)=0$ or $V_z$ vanishes identically, $H_z$ is a binary square. Its linear factors show that its partials have gcd degree at least $r/2$. If $H_z=0$ the entire Sylvester matrix is zero instead. The determinant thus acquires vanishing order at least $r/2$ per such witness; its parameter degree is at most $(2r-2)\deg_Z H$. Counting all three classes gives at most $\deg_Zs+\deg_ZV+(4-4/r)\deg_ZH\le8h=1503238560$ labels.

If $r=0$, use the component equation $2aP_z=\lambda V-b$, with $\lambda^2=s(z)$, as in the earlier proof. This includes $\Delta=0$ by using $V=0$. Discard at most $h$ labels where $a(X,z)\equiv0$. For constant $s$ there are at most two signs, and for nonconstant squarefree $s$ there is one irreducible component. From $2n+1$ putative bad scalars, select a component with exactly $M=979789415$ or $1959578829$ labels respectively. Use $D=h+1$ or $2h+2$ respectively as the root bound for nonidentical relations on that component.

At every fixed domain coordinate $x$ let $j$ be the multiplicity of $X-x$ in $a(X,Z)$ over $\bar F(Z)$. The coefficients of $(X-x)^0,\ldots,(X-x)^{j-1}$ in $\lambda V-b$ vanish identically on the component. Indeed each evaluates to zero at all $M>D$ selected labels, while a nonzero such coefficient has at most $D$ labels, by ordinary root counting or the quadratic norm. Compare coefficients of $(X-x)^j$ in the fiber identity. This gives $2a_x(z)P_z(x)=v_x(z,\lambda)$, where $a_x$ is a **nonzero** polynomial of parameter degree at most $h$, and $v_x$ is the corresponding coefficient in $\lambda V-b$. This comparison remains valid at every selected label, including roots of $a_x$. It recovers the incidence test on all $n$ coordinates. The case $a=0,\ b\ne0$ uses the same argument with $bP_z=-c$, one component and no square root. If $b=0$ also, there are at most $h$ labels.

Let $U$ consist of sites where $2a_x(Z)(u(x)+Zv(x))=v_x(Z,\lambda)$ identically on the component. Outside $U$ at most $D$ labels agree per site; on $U$ at most $h$ selected labels miss each site. Hence $|U|\ge (Mt-Dn)/(M-D)>271089477$. A random pair of distinct selected points shares at least $|U|(1-2h/M)$ agreements on $U$ on average. Choose a pair attaining this bound and let $z$ be its number of shared sites in $U$. These force the joint core of their secant. Every point outside the secant must miss at least $z-d$ of those $z$ sites, and across all labels there are at most $hz$ such misses. Thus $M\le e+1+hz/(z-d)$. For the constant-sign case $z>167109951$ gives $hz/(z-d)<314004237$, whereas $M-e-1=331070396$. For the nonsquare case $z>219099714$ gives $hz/(z-d)<270870860$ and $M-e-1=1310859810$. Both contradict the putative violation. The linear case has at least as many available labels and the smaller nonidentity-site cap.

### Dimension of the common interpolation space improves the moving-cubic floor

At the second production prime and rate $1/16$, the moving-cubic argument and a dimension comparison give the written bound
$$
664797187/1073741824\ \le\ \delta^*\ \le\ 715827882/1073741824.
$$
Set $n=1073741824$, $d=67108863$, $t=408944638$ and $e=n-t$. Suppose $2n+1$ distinct bad scalars have been selected. All polynomials below use coordinate weight one for $X$, weight $d$ for $Y$ and zero for the scalar variable $\Gamma$. Weight below $t$ makes every interpolant vanish identically on each selected polynomial witness when the scalar is specialized.

An interpolant of total $(\Gamma,Y)$-degree at most 9 and $Y$-degree at most 3 exists. Its four rows of coefficients have $10,9,8,7$ choices of scalar exponent, so the dimension surplus is $34t-46d-10n=79691754$. If every positive-$Y$ factor had degree at most two in $Y$, the preceding small-factor bounds would exclude the given witness count: there are at most three affine heads, with $3(e+1)$ labels in total, at most three nonlinear factors with at most 4128 labels each, and at most nine parameter-only labels. These generous bounds sum to less than $2n$. Therefore there is one irreducible cubic-in-$Y$ factor $F$ over $\overline{\mathbb F}_p(X)$, and all other factors of this interpolant are independent of $Y$. At least $2n+1-9$ selected points lie on $F$.

Now take the entire vector space of interpolation polynomials of total $(\Gamma,Y)$-degree at most seven and coordinate weight below $t$. The possible $Y$-degrees are $0,\ldots,6$. There are $35t-77d$ coefficients and at most $8n$ linear conditions, so its dimension is at least **555745287**. Every one of its members vanishes on the same selected points. By plane Bézout over $\overline{\mathbb F}_p(X)$, each nonzero member is divisible by $F$, since at most $7\cdot9$ intersection points would otherwise lie on $F$. Take an integral representative primitive over $\overline{\mathbb F}_p[X]$; Gauss's lemma makes the quotients integral polynomials.

If $F$ had total $(\Gamma,Y)$-degree at least six, every quotient would have total degree at most one in those variables and weight below $t-3d$, since $F$ has weight at least $3d$. The $1,\Gamma,Y$ coefficient slots then give dimension at most **$2(t-3d)+(t-4d)=555745284$**, three below the proved lower bound. Thus $F$ has total degree at most five. The [moving-cubic derivative and inverse-Taylor argument](second-prime-moving-cubic.md) now applies. Its nonzero-derivative cap is at most $21+32d=2147483637$, below the $2147483640$ selected points on $F$. In the identically-zero case either the factor is a single affine head or there are at most $5(n-d)/(t-d)<15$ points there. These contradictions prove goodness at $e=664797186$ errors. Hamming-step constancy gives the lower endpoint above. The decisive dimension comparison is $32t>8n+67d$, whose first integer solution is the stated $t$. This does not require a degree-six cubic derivative bound. The dimension and endpoint comparison here are written mathematics, not a new kernel-verification claim.

At the final predecessor of the second-prime rate-sixteenth bracket, any putative family of $2n+1$ bad scalars must have selected points of affine dimension at least **10,526,872** over the prime field. For a polynomial span of dimension $r$, a Wronskian equation of order $r$ replaces the universal order-$d+1$ derivative in the moving-factor argument. A nonzero differential numerator allows at most $80+136(r-1)$ labels across the quartic/degree-twelve common factors. Identically zero numerators yield polynomial sections over the algebraic parameter field, where the head or small-incidence alternative applies. The previous one-186-point-secant obstruction controls all head contributions. The result is a necessary condition from a written proof. [Wronskian calculation and integer bound](second-prime-quadratic-discriminant.md)

### Sharp incidence bound for four polynomial heads

Let four distinct Reed–Solomon heads be pairs of polynomials of degree at most $d$, and suppose three are noncollinear over the rational function field. Write $C_i$ for sites where the received pair agrees with both coordinates of head $i$. On every injective evaluation domain over any field,
\[
 \sum_i|C_i|+|C_0\cap C_1\cap C_2\cap C_3|\le |C_0\cup C_1\cup C_2\cup C_3|+4d.
\]
One evaluation determinant with columns $1,A,B,Q(A,B)$, for $Q=A^2,AB$ or $B^2$, is nonzero. At a site occupied by two, three or four heads its vanishing order is at least one, two or four, respectively. Its degree is at most $4d$. The earlier four-head bound allowed $9d/2$. The new weighted bound is sharp on every domain: take a degree-$d$ vanisher $P$ on chosen sites and heads $(0,0),(P,0),(0,P),(P,P)$ for the zero received pair.

If a folded polynomial agrees at $t$ sites and $t+\sum_i|C_i|+|\bigcap_i C_i|>n+8d$, it equals one of these four heads at its scalar. An outside polynomial has at most $d$ agreements inside each core, and the determinant controls the complement of their union. This is a uniform geometric constraint on potential MCA violations. Producing sufficiently large heads for an arbitrary bad-scalar family remains necessary to obtain an unconditional threshold this way. The focused canonical build and five axiom audits passed. [Formal determinant, extremizer, and witness cover](../../../ArkLib/Research/ProximityGap/Frontier/FourHeadCoreDeterminant.lean)

### An actual sparse prime field rules out binary-log constant two at mixed order

For $p=\Phi_{36960}(2)$ and $H=\langle2\rangle$ of order $n=36960$, the frequency-one period has real part at least **33750.63425202**, strictly exceeding $2\sqrt{n\log_2(p/n)}$. The 7681-bit prime satisfies $n^2\le p$. An exact rational cosine bound certified the separation, and an independently replayed 304-step primality certificate returned `PRIME`. This constrains the constant for the sparse **all-subgroup-order** statement. The order contains $3,5,7,11$, so it falls outside ABF Definition 2.12, which requires a power of two. A general binary-block inequality shows how sufficiently large prime factors of suitable cyclotomic values would rule out every constant at mixed orders. Their required size remains unproved. [Finite and conditional proofs](sparse-cyclotomic-prime-period.md) · [Exact interval check](../../../scripts/probes/probe_sparse_cyclotomic_period.py)

### Worst-center list security can pass while production-length MCA fails beyond Johnson

At rate one eighth on **every** length-$2^{30}$ domain in the prime field $p=459\cdot2^{150}+1$, the two closed tests give different 128-bit verdicts at **every integer error count from 641,728,513 to 694,116,763**, inclusive. At the last point $t=379625061$ and $t^2<n(k-1)$. The uniform punctured list cap is 1,660,990,722 at every interleaving width. A common locator of degree 32,566,678 and three private blocks of 347,058,382 sites give at least 2,082,350,292 bad line-MCA scalars. The budget is 1,925,185,536. An earlier choice of the three blocks already gives 1,925,185,542 bad scalars at the left endpoint. The kernel checks a Lucas certificate with witness 5, the existence of a smooth dyadic domain in this field, and both probability comparisons. The last-point separation also holds on every domain for every prime with budget from 1,660,990,722 through 2,082,350,291. This rules out inferring same-radius MCA security from worst-center list security even strictly beyond Johnson at production length. The reverse implication supplied by the same-domain list-to-MCA reduction is consistent with these bounds. [Production proof](../../../ArkLib/Research/ProximityGap/Frontier/ProductionBeyondJohnsonListMca.lean) · [List-to-MCA reduction](same-domain-list-to-mca.md)

At length 64, rate one eighth, the exact **first failing error counts are 54 for line MCA and 56 for every positive-width worst-center list**, on every smooth evaluation domain of either originally nominated prime. These two cutoffs hold throughout the integer budget interval $612012989\le\lfloor q/2^{128}\rfloor\le2366768981$. At 55 errors the exact MCA numerator is 27,540,584,512 in both nominated primes, while every interleaved list has at most 491,796,152 words. More generally at $k+1$ agreements, if $q\ge\binom n{k+1}^2$, the worst MCA numerator attains $\binom n{k+1}$ and is at least $(n-k)$ times the packing upper bound $\lfloor\binom nk/(k+1)\rfloor$ for any list. [Exact thresholds and general ratio](../../../ArkLib/Research/ProximityGap/Frontier/BoundaryListMcaSeparation.lean)

## Exact many-head counts without smoothness or a quadratic field-size condition

At agreement $t=n-e$, take $m$ heads and reserve $h=k-2$ common sites. If $2\le k<t\le n$ and $m(t-k+1)\le n-k+2$, there is one received pair with at least $m(e+1)$ distinct bad scalars on every prescribed prime-field domain satisfying
\[
 n(n-1)(4m+1)\le(p-1)(k-2).
\]
For arbitrary finite fields of order $q$, the sufficient condition $n^2(m+1)^4\le(q-1)(k-2)$ gives the same conclusion. At fixed positive rate and fixed head count both field-size requirements grow linearly with $n$. The projective pair-count test had required a field at least as large as $\binom{m(e+1)}2$ to guarantee that every label survives. [Prime-field theorem](../../../ArkLib/Research/ProximityGap/Frontier/PrimeHeadDifferences.lean) · [All-field theorem](../../../ArkLib/Research/ProximityGap/Frontier/ArbitraryDomainHeadMass.lean)

To attain the bound, project label keys to $x_i+tv$ up to sign, where $v$ is the sum of the owner and target coefficients. For two distinct sites and a fixed nonzero difference $s$, only one $t$ can have $x_i-x_j=ts$. Choose a dilation with at most $h$ collision records and include one endpoint of each record among the common roots. Every surviving site then supports all of its labels simultaneously. In a prime field use coefficients $0,\ldots,m$, so every difference lies in the image of $[-2m,2m]$. This choice also works when the evaluation points lack multiplicative structure. [Site-separation lemma](../../../ArkLib/Research/ProximityGap/Frontier/TranslatedSiteSeparation.lean) · [Pencil and actual bad events](../../../ArkLib/Research/ProximityGap/Frontier/ManyHeadLocatorMass.lean)

At production length $n=2^{30}$ and rate $1/16$, combine this lower bound with the cubic upper count. On **every** injective domain over any prime $p\ge223338305842$, at every positive interleaving width, the exact worst-case probability is $3(e+1)/p$ for all $671088641\le e\le715827881$. For every integer $Q>0$ with $671088641\le j=\lfloor\lfloor p/Q\rfloor/3\rfloor\le715827882$, the safe real radii are precisely $\delta<j/n$. The smaller field requirement extends the probability curve and allows smaller security denominators. The previously certified second-prime 128-bit cutoff is the same. [Exact probabilities and cutoffs](../../../ArkLib/Research/ProximityGap/Frontier/LinearFieldProductionThreeHeads.lean)

For the concrete 38-bit prime $p=220\cdot2^{30}+1=236223201281$, a Lucas certificate and an element of order $2^{30}$ exhibit the required smooth subgroup. At tolerance $1/110$ its rate-$1/16$ code has first failure $715827882$ at every positive width. Here $\lfloor p/110\rfloor=2^{31}$. [Prime, subgroup and exact crossing](../../../ArkLib/Research/ProximityGap/Frontier/ThreeHeadPrime38.lean)

On arbitrary finite-field sequences, write $q/n\to\lambda$, $k/n\to\rho>0$ and $a=\lambda/(Qm)>0$. When $\rho+a<1$, $(m+1)^4<\lambda\rho$, $m(1-\rho-a)\le1-\rho$, $\rho\le(1-a)^3$, and $1+\binom{m+1}2\rho\le(m+1)(1-a)$, the operational radius converges to $a$. With strict packing, moment and geometry bounds, the first failing index eventually equals $\lfloor\lfloor q/Q\rfloor/m\rfloor$. For two heads the stronger construction gives limiting radius $\lambda/(2Q)$ across the closed rate-$1/8$ budget interval $7/8\le\lambda/Q\le1$ for $Q\ge2$. Along any supplied smooth-domain sequence with finite limiting slope, the subgroup index stabilizes to an integer $c$ and eventually $q=cn+1$. [All-domain phase](../../../ArkLib/Research/ProximityGap/Frontier/ArbitraryManyLinePhase.lean) · [Two-head endpoints](../../../ArkLib/Research/ProximityGap/Frontier/ClosedTwoLinePhase.lean) · [Smooth endpoints](../../../ArkLib/Research/ProximityGap/Frontier/ClosedManyLinePhase.lean) · [Subgroup index](../../../ArkLib/Research/ProximityGap/Frontier/SmoothLinearFieldEnvelope.lean)

In prime fields the limiting condition $(m+1)^4<\lambda\rho$ can be weakened to $4m+1<\lambda\rho$ in both the strict finite classification and the closed limit theorem. This uses the prime-field difference interval and leaves the three incidence and packing tests as stated above. [Prime-field phase and endpoints](../../../ArkLib/Research/ProximityGap/Frontier/PrimeManyLinePhase.lean)

At 128-bit tolerance, set $n=\lfloor p/2^{129}\rfloor+1$ and $k=\lfloor n/2^{125}\rfloor$. For every sufficiently large prime and every injective domain of that length, the first failing index is $\lfloor\lfloor p/2^{128}\rfloor/3\rfloor$. The normalized field-size slope times the rate is $16$, so the prime-field coefficient $13$ suffices where the general-field coefficient $256$ does not. This is an unbounded example at a rate below the four sponsor rates. [Uniform prime family](../../../ArkLib/Research/ProximityGap/Frontier/PrimeThreeLineFamily.lean)

Two other approaches now have sharper mathematical boundaries.

- At quarter rate and length $n=4sa$, agreement $(2s+1)a$ gives an all-pair bound of $(m+4smn)/q$, where $m=2s(2s+1)$ and the characteristic is at least $s(2s+1)a$. For $0<d\le t$, a triangular multiplicity interpolant has a strict column surplus for some parameters **if and only if** $t^2>nd$. If $ht\le n$ and $t\le hd$, a single received pair on every prescribed domain has trivial actual jet kernel for all multiplicities and cutoffs. Its second word is zero. The result rules out uniform existence of this interpolant below the stated threshold. [Quarter-rate bound](../../../ArkLib/Research/ProximityGap/Frontier/QuarterRateJohnsonSafety.lean) · [Exact dimension criterion](../../../ArkLib/Research/ProximityGap/Frontier/JohnsonJetDimension.lean) · [Actual kernel obstruction](../../../ArkLib/Research/ProximityGap/Frontier/HorizontalJetObstruction.lean)
- A Fejér kernel converts $s$ sites with residues of absolute value at most $p/n^2$ into a nonprincipal real period larger than $s-2$ when $n\ge64$. If a multiplicative subgroup contains $r$ distinct ordinary primes of product $P$ and $P^L n^2\le p$, this yields a period larger than $L^r-2$. The resulting test on common prime divisors of $2^N-1$ and $3^N-1$ leaves open whether any dyadic sequence violates every Paley constant. [Lean Fourier bounds](../../../ArkLib/Research/ProximityGap/Frontier/FejerPeriodAlignment.lean) · [Number-theoretic implications and finite checks](dyadic-prime-norm-periods.md)

## Exact half-budget thresholds on arbitrary prime-field domains

Write $B=\lfloor p/Q\rfloor$ and $j=\lfloor B/2\rfloor$. For every injective length-$n$ Reed–Solomon domain in a prime field, the operational MCA radius is exactly $j/n$ if $n\ge4096$, $k\ge2$, $8k\le n$, $n-k\le2j$, $64j\le31n$ and $Q\ge1$. At $n=2^{30}$ and $k=n/8$, this gives $\lfloor B/2\rfloor/n$ for every budget from $939524096$ through $1040187393$, inclusive. The predecessor is safe for all received pairs, and a two-head construction exceeds the budget at $j$. [Finite and asymptotic theorems](../../../ArkLib/Research/ProximityGap/Frontier/LinearFieldTwoLinePhase.lean)

For sequences with $n\to\infty$, $k/n\to\rho>0$, $p/n\to\lambda$ and fixed $Q\ge2$, put $a=\lambda/(2Q)>0$. The same finite formula holds eventually, and the radius tends to $a$, whenever $\rho+a<1$, $1-\rho<2a$, $\rho<(1-a)^3$ and $1+3\rho<3(1-a)$. At rate $1/8$ this includes $7/8<\lambda/Q<1$. At rate $1/16$ it includes $15/16<\lambda/Q<2(1-2^{-4/3})$. In these ranges the threshold exceeds half the relative minimum distance in the limit. A third-moment count locates a large line inside each sufficiently large family, and bounds on intersections of common agreement sets exclude a third such line. [All-pair bound](../../../ArkLib/Research/ProximityGap/Frontier/GeneralTwoLineSafety.lean) · [Limiting inequalities](../../../ArkLib/Research/ProximityGap/Frontier/GeneralTwoLineArithmetic.lean)

Over **every finite field** of order $q$, whenever $k\ge2$, $n\le k+2e$ and $k+e+1\le n$, a received pair on any prescribed domain has at least $\min(q,2(e+1))$ bad scalars. This removes the field-size condition from the two-head failure test. In particular the worst bad probability equals one when the construction fills the field. [Two-head witness and budget ceiling](../../../ArkLib/Research/ProximityGap/Frontier/UniversalTwoHeadBudget.lean) · [Overlapping private sites](../../../ArkLib/Research/ProximityGap/Frontier/OptimalOverlapPacking.lean)

On smooth prime-field domains the same counting argument gives further exact phases. Fix $r\ge1$, put $a=\lambda/(Qr)$, and let $E=\binom{r+1}{2}$. Under $0<a<1-\rho$, $r(1-\rho-a)<1-\rho$, $\rho<(1-a)^3$, $1+\binom{r+1}{2}\rho<(r+1)(1-a)$ and $r E(E-1)<\lambda$, the first failing index eventually equals $\lfloor B/r\rfloor$. At an error sequence with limit $e/n\to a$ the corresponding exact worst bad probability is eventually $r(e+1)/p$. The upper bound applies on arbitrary domains. The matching construction here uses smoothness. These strict inequalities leave rates and budgets outside this classification. [General family count](../../../ArkLib/Research/ProximityGap/Frontier/GeneralManyLineSafety.lean) · [Exact smooth phases](../../../ArkLib/Research/ProximityGap/Frontier/SmoothManyLinePhase.lean)

At $n=2^{30}$ and integer 128-bit budget $2^{31}$, all dimensions $3\le k\le39768172$ have the same exact cutoff $715827882/n$ on every injective domain over every eligible finite field. The adjacent worst-case bad counts are $2147483646$ and $2147483649$. [Finite three-line classification](../../../ArkLib/Research/ProximityGap/Frontier/LowDimensionThreeLinePhase.lean)

For any injective evaluation map $x:I\hookrightarrow F$ and label set $V\subset F$, some nonzero $t$ makes every sum $x_i+t v$ distinct as a pair $(i,v)$ after discarding $h$ sites, whenever $n(n-1)|V|(|V|-1)\le (|F|-1)h$ and $h\le n$. Each ordered collision forbids a unique dilation, so averaging controls the number of sites needed for a common locator. [Separation lemma](../../../ArkLib/Research/ProximityGap/Frontier/TranslatedSiteSeparation.lean)

Three companion results constrain other approaches to the full problem.

- A dyadic subgroup of order $1024$ in a 237-bit prime field has a nonprincipal additive period larger than $2.05\sqrt{1024\log_2(p/1024)}$. This excludes the stated constant within the sponsor's field-size window. The universal-constant question remains open. A separate norm inequality constrains the use of dyadic cyclotomic norms to construct an unbounded sequence of ratios. [Period certificate](dyadic-prime-norm-periods.md) · [Norm inequality](dyadic-principal-norm-gap.md)
- At the production rate-$1/8$ Johnson step, a list exceeding the two named budgets forces respectively four or six words whose pairwise differences split completely on the domain. Six words with fully split differences can coexist in a single received list on smooth domains of length $16d$. The six-word example concerns full agreement sets. A five-word example retains every pair intersection after cropping all supports to the target agreement size. [Counting bounds, constructions and hypotheses](saturated-list-pencils.md)
- Any list exceeding the first named prime's budget at 694116763 errors (rate $1/8$) or 805306371 errors (rate $1/16$) must vary at every coordinate. Prescribing even one column bounds the list by $2^{30}-1$. Prescribing the $2^{26}-1$ common-root values from the cropped power construction keeps its rate-$1/8$ list at most 1006632961 through 746721448 errors, for every center and width. [General shortened Johnson theorem](../../../ArkLib/Research/ProximityGap/Frontier/SharedSiteListBound.lean) · [Numerical consequences](saturated-list-pencils.md#lists-with-common-evaluation-sites)
- For $n=128s$, $k=32s$, characteristic at least $148s$, and agreement threshold at least $74s$, every received pair has at most $6656s-54$ bad scalars on any injective domain. The proof charges components of a multiplicity interpolant against its total degree in the ordinate. [Uniform probability bound](../../../ArkLib/Research/ProximityGap/Frontier/JetSurfaceSafety.lean) · [Component count](../../../ArkLib/Research/ProximityGap/Frontier/FlatSurfacePopulation.lean)

## Beyond the half-distance plateau in fields of linear size

Let $m$ be the number of active heads, let $e$ be the integer error count, and put $t=n-e$. When $2\le k<t\le n$ and $m(t-k+1)\le n-k+2$, every prescribed domain over a field of order $q$ fails the MCA budget $1/Q$ if $Q>1$ and $(Q-1)m(e+1)\ge q$. This statement places no restriction on $q$ or its characteristic. Counting collisions over all projective directions gives at least $\lceil M(q+1)/(q+M)\rceil$ distinct projected labels from $M=m(e+1)$ keys. The stated integer inequality makes this count strictly larger than $\lfloor q/Q\rfloor$. [Kernel-verified radius bound](../../../ArkLib/Research/ProximityGap/Frontier/LinearFieldProjectionBudget.lean)

On smooth domains the secant construction retains **all** $m(e+1)$ labels when $m(E+E(E-1)n)<q$, with $E=\binom{m+1}{2}$. The additional head coefficient belongs to sites outside all assigned blocks. For prescribed prime-field sequences with $n\to\infty$, $k/n\to\rho>0$ and $p/n\to\lambda$, any fixed fraction $0\le\alpha<1-\rho$ satisfying
$$
m(1-\rho-\alpha)<1-\rho,\qquad m\alpha>\lambda/Q,\qquad \lambda>mE(E-1)
$$
eventually bounds the actual operational radius from above. This covers budgets beyond the proved plateau and supplies only the failure side there. [Exact finite count](../../../ArkLib/Research/ProximityGap/Frontier/SmoothManyHeadMass.lean) · [Limiting ceiling](../../../ArkLib/Research/ProximityGap/Frontier/SmoothLinearFieldEnvelope.lean)

The dense spectral comparison now gives the sharp limsup $(d-1)/d$ in units of $\sqrt p$ for each fixed subgroup index $d>2$, by Mit'kin's theorem. These groups eventually exceed the sparse bound $|H|^2\le p$. [Derivation and paper](dense-prime-power-periods.md#sharp-limsup-at-every-fixed-index)

### Averaged projection and all fresh sites on an arbitrary finite-field domain

For $M>0$ distinct points in $\mathbb F_q^2$, one linear projection has at least
\[
 R(M,q)=\max\!\left(M-\left\lfloor\binom M2/(q+1)\right\rfloor,
                       \left\lceil M(q+1)/(q+M)\right\rceil\right)
\]
distinct image values. Each pair of unequal points collides in a single projective direction. The loss of distinct values is at most the number of colliding unordered pairs. Averaging over the $q+1$ directions gives the first term, and the finite fingerprint second moment gives the second. Taking a projection with the larger image attains both guarantees for one pair of received words. [Projection and literal MCA mass](../../../ArkLib/Research/ProximityGap/Frontier/AveragedPencilProjection.lean)

At agreement $k<t\le n$, for $k\ge2$ and $m\ge1$ satisfying $m(t-k+1)\le n-k+2$, every injective evaluation domain over every finite field has worst-case line-MCA numerator at least $R(m(n-t+1),q)$. Use a common locator $H$ of degree $k-2$ and $t-k+1$ private coordinates per head. At an evaluation point $x$ with owner coefficient $a$, a foreign head with coefficient $b$ has key $(-x,-(a+b))$ from the first-row pencil $Hax,Ha^2$ and second row $Ha$. The key recovers the site, its owner, and the foreign head in every characteristic. Give each unused site a coefficient distinct from all head coefficients, so that site supplies a key for each head. At tolerance $2^{-128}$ and $q\le2^{256}$, the layout certifies failure as soon as $m(n-t+1)>\lfloor q/2^{128}\rfloor$, even if $\binom{m(n-t+1)}2>q$. This gives a domain-uniform failure bound. Exact proximity radii still require agreement-side upper bounds on the bad count. [Finite-field construction and 128-bit failure test](../../../ArkLib/Research/ProximityGap/Frontier/ManyHeadLocatorMass.lean)

### Exceptional-site construction verified over every finite field

For an arbitrary injective domain of size $n$ over $\mathbb F_q$, take $1\le m\le k<t\le n$ and $m(t-k)\le n-k$. At agreement $t$ one received pair has at least $R(m(n-t+1),q)$ bad scalars, with $R$ the projective projection bound above. Each degree-$k-1$ head omits a different site from one block of $k$ coordinates and owns $t-k$ private coordinates. Every other position, including that head’s exceptional site, gives a distinct two-component key. For an ordinary site $x$ with owner coefficient $c$, the key of head $a$ is $(-x,-(a+c)x+ac)$. Choosing a fixed private site as the coefficient for extra positions ensures $x\ne c$ even when the domain fills the entire field. The key thus recovers both site and head. At $q\le2^{256}$ and 128-bit tolerance, the single inequality $m(n-t+1)>\lfloor q/2^{128}\rfloor$ certifies actual MCA failure under the displayed layout conditions. [Arbitrary-field proof](../../../ArkLib/Research/ProximityGap/Frontier/ExceptionalHeadLocatorMass.lean)

At the second designated prime and $n=2^{30}$, the kernel now verifies operational upper bounds of **429496730**, **603979776**, and **704643072** errors at rates $1/2,1/4,1/8$, respectively. Each improves the prior formal ceiling by one Hamming step and matches the existing written attack. The associated denominators are all $2^{30}$. The theorem certifies failure at these steps. Safety of their predecessors remains open. Both canonical focused builds passed; all six public axiom audits use only `propext`, `Classical.choice`, and `Quot.sound`. [Three numerical thresholds](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeExceptionalHeadCeilings.lean)

### Actual dyadic prime-field period excludes the binary-log coefficient 2.1

At $p=4283494302159617$, the power-of-two subgroup generated by $g=3800919073425889$ has order 256. At $b=4275064871947385$ the real part of its nonprincipal period exceeds **223**, hence exceeds $(21/10)\sqrt{256\log_2(p/256)}$. This meets the sponsor's power-of-two domain definition and the sparse workbench condition $256^2\le p$. The kernel verifies primality, the subgroup, the nonzero frequency, the centered-residue sum, the trigonometric bound and the final strict logarithmic inequality. The field is 52 bits, and the result excludes this explicit constant in the general dyadic estimate. It does not settle the existence of a larger constant or the coding-theoretic threshold. [Kernel-checked example and reusable residue inequality](../../../ArkLib/Research/ProximityGap/Frontier/PlasticDyadicPeriod.lean)

### Scalar list size at the known first-prime failures

At the first named prime's production length, the worst-center interleaved list has exactly **two** members at its known first MCA failure of one-half radius, at each of rates one eighth and one sixteenth. On every even-length finite-field domain with positive dimension and width, $3(k-1)<n/2$ suffices for this exact list size. Zero and one fit a ball with their values split evenly. Three words would require $3n/2\le n+3(k-1)$. At the two higher rates, integer coordinate multiplicities bound worst-center lists by **118** and **4**, respectively, at the known first-prime MCA attack counts 313,174,699 and 480,946,859. These last two counts are upper bounds on the first MCA failure. [All four list bounds and low-rate separation](../../../ArkLib/Research/ProximityGap/Frontier/HalfRadiusListMcaSeparation.lean)

## Many-head ceilings for smooth domains in fields of linear size

Write $n$ for block length, $k$ for dimension, $q$ for field size and $m=d+1$ for the number of heads. Choose $h,r$ with $h+mr\le n$ and $h+2\le k\le h+r$. Put $E=\binom m2$. If $d(E+E(E-1)n)<q$, every smooth domain has a received pair with at least $mdr$ distinct bad challenges at agreement $h+r+1$. For fixed $m$, this field-size condition grows linearly with $n$. At a prime $p$ and soundness target $1/Q$, take $r=\lfloor(n-k+2)/m\rfloor$. If $2\le k\le n$, $r\ge2$ and $mdr>\lfloor p/Q\rfloor$, the same field-size condition gives $\delta^*\le(n-k+1-r)/n$. Both bounds count the actual line-MCA bad event. [Mass and radius proofs](../../../ArkLib/Research/ProximityGap/Frontier/SmoothManyHeadMass.lean)

The site ratios of a multiplicative coset take only $n$ values. Choose distinct $b_j$ and set $a_j=t^j$. Each pair of heads has secant slope $(a_i-a_j)/(b_i-b_j)$. Distinct unordered pairs give polynomials in $t$ with distinct two-element supports. Root counting chooses one $t$ for which all edge slopes are nonzero and their multiples by domain points are distinct across all edges and sites. On the $h$ common sites the locator vanishes. On private sites the second received row identifies the owner, and agreement on a foreign head's core plus one such site certifies a distinct bad scalar. The construction provides the failure side. A matching uniform bound on bad scalars remains open beyond the half-distance plateau. [Slope separation](../../../ArkLib/Research/ProximityGap/Frontier/CosetHeadSlopes.lean)

## The half-distance plateau for fields of linear size

For fixed security denominator \(Q\), let \(n\to\infty\), \(p/n\to\lambda\) and \(k/n\to\rho\in(0,1)\). For **every** choice of injective prime-field evaluation domains, including smooth domains whenever supplied, the operational scalar line-MCA radius has the limit
\[
 \min\!\left(\frac{\lambda}{Q},\frac{1-\rho}{2}\right)
 \qquad\text{if}\qquad \frac{\lambda}{Q}\le 1-\rho .
\]
Below half the limiting redundancy, the earlier exact finite formula applies eventually. From half through full redundancy the limit stays at \((1-\rho)/2\), including both endpoints and sequences crossing either endpoint at finite lengths. Beyond that interval this theorem leaves the limiting radius open. [Earlier strict regime](../../../ArkLib/Research/ProximityGap/Frontier/LinearFieldBudgetLimit.lean) and [plateau theorem](../../../ArkLib/Research/ProximityGap/Frontier/LinearFieldHalfDistancePlateau.lean).

The lower bound uses the apolar predecessor at a fixed number of Hamming steps below \(\min(\lfloor p/Q\rfloor,\lfloor(n-k)/2\rfloor)\). For the upper bound, at any integer \(e\) with \(2(e+1)\le n\le k+2e\) and \(k+e+1\le n\), one received pair has at least \(2(e+1)\) distinct bad challenges over any finite field. Choose two disjoint private sets of \(e+1\) sites. The locator \(H\) of their common complement supplies the heads \((0,0)\) and \((XH,H)\). Each private site \(x\) gives the bad challenge \(-x\); the opposite core pins both codewords. Applying this at \(e=\max(\lceil(n-k)/2\rceil,\lfloor\lfloor p/Q\rfloor/2\rfloor)\) yields the upper limit. [Finite lower approximation](../../../ArkLib/Research/ProximityGap/Frontier/CriticalLinearBudget.lean), [two-head witness](../../../ArkLib/Research/ProximityGap/Frontier/TwoHeadLinearBudget.lean) and [earlier two-head construction](three-rates-two-head-window.md).

## Exact line-MCA radius when the field size grows linearly

Let \(n\) be the block length, \(k\ge1\) the dimension, \(Q\ge1\) the security denominator, and \(B=\lfloor q/Q\rfloor\). For every finite field of size \(q\) and every injective evaluation domain, the operational line-MCA radius at error \(1/Q\) is exactly \(B/n\) if
\[
 B\ge1,\qquad k+2B\le n,\qquad n<B(n-k+3-2B).
\]
At the predecessor \(B-1\) the apolar count bounds every received pair by \(B\) bad scalars. At \(B\) errors a spike gives \(B+1\) distinct bad scalars. Thus the code fails at the supremum. These statements apply to each individual finite instance meeting the displayed inequalities. [Finite theorem and mass bounds](../../../ArkLib/Research/ProximityGap/Frontier/LinearFieldBudgetRadius.lean).

In particular, take any prime fields and any prescribed domains along which \(n\to\infty\), \(p/n\to\lambda\), and \(k/n\to\rho\), with positive dimension eventually. For fixed \(Q\), if \(\rho+2\lambda/Q<1\), all sufficiently large members have first bad count exactly \(\lfloor p/Q\rfloor\), and their operational radii tend to \(\lambda/Q\). This includes \(Q=2^{128}\). It complements the earlier superpolynomial-field classification. The hypotheses classify supplied sequences and do not assert the existence of dyadic smooth domains at every prescribed \(\lambda\). [Eventually exact radii and their limit](../../../ArkLib/Research/ProximityGap/Frontier/LinearFieldBudgetLimit.lean).

## Low additive energy can coexist with the four known MCA failures

At \(p=65\cdot2^{239}+1\) and \(n=2^{30}\) there is a single evaluation domain \(G\) with order-four additive energy \(E_4(G)\le24n^4\) on which MCA at the four respective radii \(31/64,95/128,111/128,239/256\) has error above the allowed \(2^{-128}\). Here \(E_r\) counts ordered pairs of length-\(r\) tuples with equal sums, allowing repeated sites. The domain is a reciprocal image of a smooth domain. Scaling both received rows preserves the worst-case MCA error exactly. This exhibits a limitation of using bounded-order additive energy as a sufficient statistic on arbitrary evaluation domains. It leaves open what the multiplicative structure of a smooth domain adds. [Exact transport and simultaneous failure](../../../ArkLib/Research/ProximityGap/Frontier/ReciprocalEnergyFailure.lean).

For any prescribed \(n\)-site domain in a prime field, \(r<p\), a single reciprocal chart removes all non-permutation collisions of length \(r\) whenever \(p>n+2r n^{2r}\). A multiplicity difference appears as a nonzero simple-pole coefficient and its cleared numerator has at most \(2r\) roots. Consequently \(E_r\le r!n^r\) in this chart. At order two it gives the exact minimum \(E_2=2n^2-n\). [Tuples with repetitions](../../../ArkLib/Research/ProximityGap/Frontier/ReciprocalTupleEnergy.lean) and [energy theorems](../../../ArkLib/Research/ProximityGap/Frontier/ReciprocalChartMoments.lean).

Averaging over the \(p-n\) allowed poles also works when \(n<p\) and complete separation is too costly. For each \(r<p\), at least one chart satisfies
\[
 E_r\le r!n^r+\left\lfloor\frac{2r n^{2r}}{p-n}\right\rfloor.
\]
The same chart bounds the \(2r\)-th Fourier moment for every primitive additive character. At length \(2^{30}\), the bounds are \(E_5\le121n^5\) for \(p\ge2^{158}\) and \(E_8\le40321n^8\) for \(p\ge2^{245}\). The chart can depend on \(r\). These aggregate estimates do not supply the required worst-frequency estimate. The reciprocal-interval results of Bourgain and Garaev study a different, fixed-domain setting. [Lean averaging proof and finite bounds](../../../ArkLib/Research/ProximityGap/Frontier/ReciprocalAverageEnergy.lean) and [Bourgain and Garaev](https://arxiv.org/abs/1211.4184).

## Reciprocal coordinates preserve the bad challenges

For every \(n\)-point domain in \(\mathbb F_q\), a single pole \(t\) outside the domain makes the sums of every two distinct \(r\)-element subsets different in the transformed coordinates \(y_i=(t-x_i)^{-1}\), provided \(q>n+2r\binom nr^2\). For distinct supports the difference of their logarithmic derivatives has a genuine simple pole, so its cleared numerator is nonzero and has at most \(2r\) roots. This proves simultaneous separation by counting the excluded poles. At \(n=2^{30}\) the condition holds for pairs when \(q\ge 2^{158}\) and for four-element subsets when \(q\ge2^{245}\). [Separation and field-size calculations](../../../ArkLib/Research/ProximityGap/Frontier/ReciprocalSubsetSeparation.lean).

At every degree cap \(D\) the same chart multiplies the received rows by \(y_i^D\) and preserves the exact MCA event for every challenge and radius. Homogeneous polynomial substitution transports codewords in both directions and preserves agreement on each support. This lets proofs use the separated coordinates on an arbitrary input domain. The separation theorem concerns distinct-site subsets. The transformed domain need not be a multiplicative subgroup, and a bound for all MCA witnesses is still needed. [Event equivalence and joint existence](../../../ArkLib/Research/ProximityGap/Frontier/ReciprocalChartMCA.lean).

## Exact limiting radii and counts for families of decoding witnesses

At fixed 128-bit security and any interior limiting rate \(\rho\), every convergent subsequence of operational MCA radii over superpolynomial-size prime fields has limit in \(\{1-\rho,1\}\). At the critical exponent \(\log(p)/n\to H(\rho)\) both limits occur for any prescribed lengths and dimensions tending to that rate. There is also a single sequence of smooth dyadic domains at a rate \(\rho\in[1/512,1/16)\) on which changing the dimension by two produces both limits. The latter construction selects its limiting rate. [Classification](../../../ArkLib/Research/ProximityGap/Frontier/PrimeFieldLimitSet.lean) and [same-domain construction](../../../ArkLib/Research/ProximityGap/Frontier/SmoothCriticalEntropy.lean).

For a finite set of primitive nonlinear directions with the same affine head, the bound on bad scalars from the preceding theorem uses \(\sum_j(s_j+1)\) in place of \(s+1\). The additive cost \(n-A+1\) occurs only once. At the four designated agreement counts and \(n=2^{30}\), the bound allows 9,493,333, 8,755,370, 4,845,568 and 2,182,656 quadratic directions, respectively, within a budget of \(n\) bad scalars. For a single primitive direction of challenge degree at most one, the proven upper counts are 658,505,729, 1,128,267,777, 1,518,338,047 and 1,971,322,879. Each is below \(2n\). An upper bound on every received pair still requires control of witnesses outside these families. [Finite unions](../../../ArkLib/Research/ProximityGap/Frontier/ProjectiveDirectionUnion.lean) and [affine directions](../../../ArkLib/Research/ProximityGap/Frontier/AffinePrimitiveDirection.lean).

For dyadic subgroup order \(n>1\) and odd \(r\), let \(R_p\) count the \((r-1)\)-tuples of \(n\)-th roots of unity in \(\mathbb F_p\) with sum \(-1\). Every finite set \(P\) of primes splitting those roots satisfies \((\prod_{p\in P}p^{R_p})^2\le r^{n^{r-1}}\). A modular determinant supplies the divisibility and Hadamard's inequality supplies the upper bound. It controls the aggregate over primes. A pointwise estimate at the designated prime still requires additional information. [Kernel proof](../../../ArkLib/Research/ProximityGap/Frontier/OddReturnDeterminant.lean) and [relation to odd moments](dense-prime-power-periods.md).

## Nonlinear projective directions, smooth capacity families and the critical exponent

For any field and injective evaluation domain of \(n\) sites, fix two codewords \(q_0,q_1\) of degree at most \(D\). Let \(U(X,Z)\) have site degree at most \(D\). As polynomials in the challenge \(Z\), its coefficients have gcd \(1\), have degrees at most \(s\), and include a coefficient of degree at least two. For every pair of received words and \(A>D\), the number of distinct nonjoint bad challenges admitting a witness of the form \(q_0+Zq_1+a_ZU(X,Z)\) on at least \(A\) sites is at most
\[
n-A+1+\left\lfloor\frac{n(n-1)(s+1)}{(A-D)^2}\right\rfloor.
\]
Indeed, proportional residuals on more than \(D\) sites force coefficient-wise divisibility by interpolation. Primitivity then forces all the challenge coefficients to be affine, contrary to the degree hypothesis. Double-counting the remaining ordered pairs gives the bound. This applies to every domain and received pair. To bound the whole MCA event by this method one still needs to cover all its witnesses. [Incidence count](../../../ArkLib/Research/ProximityGap/Frontier/ProjectiveDirectionIncidence.lean) and [primitive-direction theorem](../../../ArkLib/Research/ProximityGap/Frontier/ProjectiveDirectionRigidity.lean).

There exists a sequence of smooth dyadic domains of unbounded length in prime fields on which the line-MCA radius tends to \(1-\rho\) simultaneously for the rates \(1/2,1/4,1/8,1/16\) at fixed 128-bit security. The construction uses prime divisors of Fermat numbers and gives the required two-adic divisibility. [Smooth domain construction and four limits](../../../ArkLib/Research/ProximityGap/Frontier/SmoothFermatCapacity.lean).

At the critical exponent \(\log(p)/n\to H(\rho)\), for each interior limiting rate, there are prime sequences with limiting operational radii \(1-\rho\) and \(1\), respectively. This holds for every embedding into the respective fields. The construction chooses Bertrand primes at two constant multiples of the same binomial coefficient. It does not prescribe roots-of-unity domains in those fields. [Finite transition and critical limits](../../../ArkLib/Research/ProximityGap/Frontier/PrimeFieldCriticalEntropy.lean).

Finite signed moment identities express Fermat point-count discrepancies in terms of the actual coset periods. Fixed-index prime examples from a horizontal equidistribution theorem invalidate a version of the hoped-for estimate that omits the sparsity condition. The workbench retains \(n^2\le p\), where these examples leave the question open. The note separates the Lean identities, the external equidistribution theorem, and the sparse average over primes. [Lean identities](../../../ArkLib/Research/ProximityGap/Frontier/FermatPowerMoment.lean) and [derivation and primary sources](dense-prime-power-periods.md).

## Capacity and field growth at fixed 128-bit security

Let the block length tend to infinity, let the prime field orders grow faster than every fixed power of the length, and take arbitrary evaluation domains in those fields. If eventually $p\le 2^{\min(k+1,n-k-1)}$, the difference between $1-k/n$ and the operational line-MCA supremum tends to zero. The result holds when the interleaving width is any positive integer at each length. The stronger finite upper test allows $p\le(2^{128}-1)\binom{n}{k+1}$. [Finite sandwich and limits](../../../ArkLib/Research/ProximityGap/Frontier/PrimeFieldCapacityWindow.lean)

For $k/n\to\rho\in(0,1)$ and $\log(p)/n\to c>0$, write $H(\rho)=-\rho\log\rho-(1-\rho)\log(1-\rho)$. If $c<H(\rho)$, the operational radius tends to $1-\rho$. If $c>H(\rho)$, the operational radius equals one for all sufficiently large lengths. These conclusions concern sequences of actual codes on every prescribed domain. The critical exponent and the exact finite thresholds between the known bounds remain open. [Entropy phase theorem](../../../ArkLib/Research/ProximityGap/Frontier/PrimeFieldEntropyPhase.lean)

A direct count controls labels whose rich polynomial witness satisfies $(X+z)P'=DP$. Over a field of characteristic zero or greater than the degree cap, a nonzero solution is a scalar multiple of $(X+z)^D$. Two agreement coordinates eliminate the multiplier and produce a nonzero scalar polynomial of degree at most $D+1$. This gives conditional thin-field bounds on actual bad challenges belonging to that differential equation. [Polynomial solution and MCA count](../../../ArkLib/Research/ProximityGap/Frontier/ShiftedPowerCurveCount.lean)

For the translated polynomial powers in the companion theorem, the four respective label counts are at most 882,394,513, 956,021,025, 1,033,073,255 and 1,048,369,882 at the four previously certified radii. Each lies below the thinner designated budget of $2^{30}$. The target remains to control witnesses outside these families. [Translated polynomial pencils](../../../ArkLib/Research/ProximityGap/Frontier/PowerPencilCurveCount.lean)

## Prime-field radii, interpolation charges and four simultaneous witnesses

At a positive multiple $n=128b$, every injection into a prime field of order $p\ge 2^{165}n^2$ meets the 128-bit affine-line MCA bound at the radii in the table. Each lies strictly beyond the finite Johnson radius. At the same radii, every prime field that admits the domain has the listed bound on the worst-case list size for every finite interleaving width. Packing the column into a rational function extends the scalar interpolation bound to all widths. [Four-rate bounds](../../../ArkLib/Research/ProximityGap/Frontier/ScaledFirstOrderSecurity.lean) · [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056)

| Rate | Proven good line radius | Interleaved list-size bound | Proven failing line radius at $p=65\cdot 2^{239}+1$, $n=2^{30}$ |
|---|---:|---:|---:|
| $1/2$ | $39/128$ | $173373n$ | $31/64$ |
| $1/4$ | $67/128$ | $113975n$ | $95/128$ |
| $1/8$ | $86/128$ | $58872n$ | $111/128$ |
| $1/16$ | $99/128$ | $52349n$ | $239/256$ |

The line endpoints in each row apply to the same smooth code at the displayed prime and length, for every positive interleaving width. All four failure witnesses arise by pulling received rows back through power maps. The prime admits such a domain. The same tests hold on all smooth domains throughout the field-budget interval in the theorem. The operational supremum lies between the endpoints. The table leaves its value inside that interval open. [Simultaneous bounds](../../../ArkLib/Research/ProximityGap/Frontier/ProductionMcaIntervals.lean) · [Power-map witnesses and domain existence](../../../ArkLib/Research/ProximityGap/Frontier/FourRateSmoothMcaLift.lean)

For every length and nontrivial dimension $1\le k<n$, put $N=\binom n{k+1}$. In *every* finite field and every prescribed domain, if $\lfloor N/(k+1)\rfloor\le\lfloor q/D\rfloor$ and $q\le(D-1)N$, the first failing Hamming count at tolerance $1/D$ is exactly $n-k-1$. The threshold for real radii is $1-(k+1)/n$. The upper bound on bad scalars uses private interpolation circuits. The lower bound uses the second moment of collisions among the $N$ circuits. This field-size interval has no fixed bit cap. [Exact radius predicate and supremum](../../../ArkLib/Research/ProximityGap/Frontier/CircuitBudgetRadius.lean)

The shifted first-order slot test with zero derivative cap passes for some multiplicity, degree and height exactly when $A^2>nD$, where $A$ is the agreement count and $D$ is the maximum message degree. With positive cap and total degree one, the exact line boundary is $3A\ge2n+D$. At the half-rate radius $39/128$, every passing choice of slots at length $2^{30}$ incurs a hybrid exceptional-count charge greater than $2^{58}$. The alternative optimized squarefree bound also exceeds $2n$ at the four displayed radii, even with Taylor exponent zero and the profile hypotheses stated in the theorem. The two designated thin-budget fields allow $n$ and $2n$ bad challenges. These estimates bound the certificate charges. The actual exceptional counts at these radii remain open. [Zero-cap and unrestricted-charge theorems](../../../ArkLib/Research/ProximityGap/Frontier/FirstOrderZeroCapJohnson.lean) · [Degree-one boundary](../../../ArkLib/Research/ProximityGap/Frontier/FirstOrderDegreeOneBoundary.lean) · [Squarefree bound](../../../ArkLib/Research/ProximityGap/Frontier/SquarefreeRetentionFloor.lean) · [Taylor pole example](../../../ArkLib/Research/ProximityGap/Frontier/RegularTaylorPole.lean)

At dimension $2h$, let four disjoint $h$-point blocks be fibers of the same monic degree-$h$ polynomial. Choose a subset $T_i$ of each block on which all four mixed words must agree. With the four fiber values as scalar labels, the prescribed MCA witnesses exist exactly when $\sum_i |T_i|<h$. This covers four interlaced cosets in a cyclic length-$4h$ domain. The general error supports in the prize can have other shapes. [Construction and necessity](../../../ArkLib/Research/ProximityGap/Frontier/FourFiberThreshold.lean) · [Cross-ratio and spectral restrictions](../../../ArkLib/Research/ProximityGap/Frontier/FourSupportSpectrum.lean) · [Polynomial restrictions on consecutive supports](../../../ArkLib/Research/ProximityGap/Frontier/SyndromeMotion.lean)

For a dyadic subgroup $H$ of size $n$, the fourth-energy equality $E_2(H)=3n(n-1)$ implies, in characteristic greater than three, that $H$ contains no zero-sum triple. The deduction from the equality and the resulting cubic Fourier moment are formal. The fourth-energy checks for the two named primes use the separate arithmetic certificates. A related incidence bound controls affine images of $H$ across disjoint shift cosets. On a projection choosing one site in each of the order-16 blocks, the two named fields force at least 3,132,099 disjoint signed relations of weight at most 14. The uniform upper bound on individual nontrivial periods remains open. [Zero triples](../../../ArkLib/Research/ProximityGap/Frontier/DyadicSidonTriple.lean) · [Affine intersections](../../../ArkLib/Research/ProximityGap/Frontier/AffineMultiplierOverlap.lean) · [Projected short relations](../../../ArkLib/Research/ProximityGap/Frontier/ProjectedShortRelations.lean)

The prime-field comparison of lists and proximity uses different finite inequalities from the asymptotic capacity result. Reference copies for this work were downloaded to the shared research cache. [Brakensiek, Chen, Putterman, Zhang and Zheng](https://arxiv.org/abs/2609.08005) · [Montgomery, Vaughan and Wooley on power Gauss sums](https://www.math.purdue.edu/~twooley/publ/1995%20GSUM.pdf) · [Cochrane, Hart, Pinner and Spencer on Waring's number](https://www.math.ksu.edu/~cvs/cochrane_hart_pinner_spencer-waring_subgroup.pdf)

## 2026-11-21 · From the coding prizes to classical Paley discrepancy

Two signed interpolation determinants give the discrepancy at each prescribed pair of sets. If $W_A(b)=\sum_{u\in A}\chi(b+u)$, their orders at $b$ are $\lfloor (W_A(b)+1)^2/4\rfloor$ and $\lfloor (W_A(b)-1)^2/4\rfloor$. Their difference is $W_A(b)$. Summing those differences over $B$ recovers the signed discrepancy without changing coordinates. Lean also proves the equivalence between a power saving on arbitrary rectangles and a uniform bound on the largest parity-corrected root weights of the central determinant. The uniform root-weight estimate remains open. [Signed formula and proof](paley-shift-multiplicities.md#two-determinants-recover-the-sign) · [Lean rectangle identity](../../../ArkLib/Research/ProximityGap/Frontier/PaleySignedFactorization.lean) · [Lean root-weight criterion](../../../ArkLib/Research/ProximityGap/Frontier/PaleyAbsoluteSlice.lean)

For a multiplicative subgroup $H$ and prescribed $A\subseteq\mathbb F_q^\times$ with at most $K$ points in each $H$-coset, Lean proves a power saving below square-root size. If $|A|,|H|\ge q^{1/4+\epsilon}$ and $q^\epsilon\ge4C(q)K$, the relative quadratic discrepancy of $A\times H$ is at most $q^{-\epsilon/4}$. Here $C(q)=11$ for odd $q\ge3251$ and $17$ for the remaining odd field orders. In particular one may prescribe the representative in each occupied coset of a partial transversal. At square-root size a written extension covers each fixed character order $k\ge2$ on arbitrary rectangles, giving $\sqrt{2/3}+o(1)$ at order three. [Subgroup theorem and conditions](paley-subgroup-transversals.md) · [Fixed-order bounds](paley-fixed-order-rectangles.md)


For arbitrary prescribed $A,B\subseteq\mathbb F_p$ with $|A|,|B|=(1+o(1))\sqrt p$, the quadratic discrepancy is at most $(\sqrt3/2+o(1))|A||B|$. The proof counts shifts with a given number of opposite signs using the determinant of normalized derivatives of a Reed–Solomon interpolation polynomial. For $p=65537$ and two 256-element sets, the finite bound is 56,719 out of 65,536, including the number of zero entries on the left. The argument gives a constant saving at this scale. A power saving for every prescribed pair of polynomial-size sets remains open. [Finite inequality and proof](paley-defective-rectangle.md) · [Lean bound for every prescribed rectangle](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPrescribedRectangle.lean)

For a single supplied set $A$, a second interpolation determinant has root multiplicity exactly $\lfloor (\sum_{u\in A}\chi(u+b))^2/4\rfloor$ at every shift $b$. A Vandermonde rank gives the minority-sign count at the same shift. Lean verifies the full factorization and the exact order at each root by using a second moment to account for the whole degree. A direct field calculation checked 1,765 full factorizations and 21,889 ranks. A uniform tail bound on the largest root multiplicities would imply the classical quadratic Paley conjecture. [Proof and equivalent tail estimate](paley-shift-multiplicities.md) · [End-to-end Lean factorization](../../../ArkLib/Research/ProximityGap/Frontier/PaleyShiftFactorization.lean) · [Verifier](../../../scripts/probes/probe_paley_shift_multiplicities.py)

Every monic central Paley determinant, including every puncturing, is recovered from the product of its two-coordinate determinants and an explicit factor depending only on the numbers of nonzero symbols. The two-coordinate factors are divided differences of Euler powers. At a shift the pair product counts all same-sign nonzero pairs. Subtracting the count in a balanced sign string gives $\lfloor W_A^2/4\rfloor$ exactly. On three coordinates the number of distinct common roots takes just two explicit values in each residue class of the prime modulo four. The local and polynomial pair identities passed the pinned Lean kernel. An independent verifier checked 1,724 polynomial identities and 6,640 triple common-root counts. Concentration of same-sign pairs on many prescribed shifts remains open. [Pair reconstruction and common roots](paley-shift-multiplicities.md#reconstruction-from-two-coordinates) · [Lean source](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPairDeterminants.lean)

Lean also proves a reduction to one set of one fixed size. For $2\le m\le p/4$, put $D_m=\max_{|T|=m}|\sum_{x,y\in T}\chi(x+y)|$. The relative discrepancy of any prescribed rectangle with both sizes at least $m$ is at most $6D_m/m^2+8/m$. The converse follows by taking $A=T$ and $B=-T$. [Written derivation](paley-single-size-test.md) · [Lean graph bound and converse](../../../ArkLib/Research/ProximityGap/Frontier/PaleySingleSizeQuadratic.lean)


The prize rank formulas give identical data on each of three indexed order-16 cosets, yet one pair has every classical Paley edge and another has exactly half the edges. Their common coding thresholds are explicit at all four rates. At logarithmic subgroup orders a written application of Weil’s bound realizes every possible signed coset discrepancy. Inversion gives examples preserving support ranks even when both sets are marked inside one domain. In the positive direction, a written second-moment estimate gives the conjectured power saving for almost every simultaneous inverse chart on any two supplied polynomial-size sets, for every nontrivial multiplicative character. Lean also proves the exact translation mean square for every nontrivial character and fixed dilation, in terms of additive energy. The bound at an arbitrary prescribed placement remains open. [Proofs and finite certificates](paley-support-ranks.md) · [Lean translation theorem](../../../ArkLib/Research/ProximityGap/Frontier/PaleyTranslationEnergy.lean)

For every finite field of odd order \(q\ge3251\) and nonempty \(A,B\), Lean bounds the fraction of common inverse charts of relative quadratic discrepancy at least \(\eta>0\) by \(\eta^{-2}(2/(|A||B|)+8/\sqrt q)\), puncturing at the pole. On the full smooth domain at \(p=65537\), an exact \(18\times18\) example has signed discrepancy 324 before inversion and zero afterward. [Kernel proof of the chart bound](../../../ArkLib/Research/ProximityGap/Frontier/PaleyProjectiveMoment.lean) · [Exact rectangle and derivation](paley-support-ranks.md)

The joint coding theorem covers the order-128 subgroup of the prime field of order
$p=65\cdot2^{239}+1$. At rates $1/2,1/4,1/8,1/16$ its first bad list error counts are
$63,97,113,121$. For MCA the half-rate crossing is $62$ errors and the other three rates
stay within budget through radius one. The proof counts agreement subsets, constructs
prescribed-product witnesses, and transfers scalar lists to MCA under explicit field-size
conditions. The length-$2^{30}$ four-rate MCA result has a separate field-budget window.
[Joint theorem](../../../ArkLib/Research/ProximityGap/Frontier/FourRateSmoothMca128.lean) ·
[List proof](../../../ArkLib/Research/ProximityGap/Frontier/FourRateList128.lean) ·
[Production-length window](../../../ArkLib/Research/ProximityGap/Frontier/SharpApolarMCA.lean)

**An exact coding reduction.** For an odd prime, write $S(A,B)=\sum_{b\in B,a\in A}\chi(a+b)$
for the quadratic character. On coordinates $a\in A$, use the affine Reed–Solomon word
$a\mapsto a+b$. For $s=\pm1$ let $h_s(b)$ count coordinates where the symbol has character
$s$. The signed excess is exactly $2h_s(b)-|A|+\mathbf1_{-b\in A}$. If for each sign at
most $L$ shifts have excess greater than a nonnegative integer $t$, then
$|S(A,B)|\le t|B|+L|A|$ for every $B$. Conversely, if $|S(A,B)|\le t|B|$ for every
$|B|\ge m>0$, each exceptional list has size below $m$. This identifies the missing estimate
in coding language. Every coordinate accepts the same half-alphabet of squares, or of
nonsquares. A single-symbol center has just $|A|$ agreements across *all* shifts.
The affine pair $X,1$ has zero MCA-bad scalars in every dimension at least two. Direct
encoding of the Legendre values also meets a degree obstruction. On at most $(p-1)/2$
coordinates their off-domain translates have full affine hull over the prime field.
[Shift-list equivalences and MCA proof](../../../ArkLib/Research/ProximityGap/Frontier/PaleyShiftListRecovery.lean) ·
[Affine-hull theorem](../../../ArkLib/Research/ProximityGap/Frontier/PaleyTranslateInterpolation.lean)

In particular the classical quadratic-character conjecture is equivalent to the
following list bound. For every $0<\epsilon<1$ there is $\gamma>0$ such that,
for all sufficiently large primes and every $|A|>p^\epsilon$, each sign has
at most $p^{\epsilon/2}$ shifts with signed excess greater than
$|A|p^{-\gamma}$. For the forward direction apply the conjecture at exponent
$\epsilon/2$, taking $B$ to be the entire list of shifts of one sign if it
exceeds that size. In the reverse direction, for every $|B|>p^\epsilon$
the relative discrepancy is bounded by $p^{-\gamma}+p^{-\epsilon/2}$.
For sufficiently large $p$ this gives the conjectured power saving with
exponent $\tfrac12\min(\gamma,\epsilon/2)$. Rounding the excess threshold
down to an integer preserves the two lists.

**Why the usual list-decoding interpolant stops at this grid.** Write $m=|A|$,
$d=(p-1)/2$ and $L_A(X)=\prod_{a\in A}(X-a)$. Assume $1\le m\le d$ and
let $Q$ be the nonzero squares. In coordinates $(X,T)=(X,Y-X)$ the allowed
points above $a$ are $(a,t)$ with $t\in Q-a$. If $\deg_T H<d$, grid
vanishing is equivalent to $L_A\mid H$. Indeed, each specialization $H(a,T)$
has $d$ distinct roots, so every coefficient vanishes on $A$. Lean proves
this equivalence for any field and any common list. At any order $s$, Lean
also proves that $(X-a)^s\mid H(X,t)$ at every allowed $(a,t)$ if and only
if $L_A^s\mid H$, under the same parameter-degree condition. This follows by
applying the Vandermonde argument to the first $s$ Hasse derivative evaluations.
[Sheared interpolation theorem](../../../ArkLib/Research/ProximityGap/Frontier/PaleyListInterpolation.lean)

For larger degrees the following written argument treats multiplicity $s\ge1$,
where multiplicity means
membership in the $s$th power of the ideal of the point. For a nonzero
interpolant $H$, extract the largest common power $L_A^e$. If $e<s$, the
quotient has a nonzero slice at some $a\in A$. At each of the $d$ allowed
points of that slice its vanishing order is at least $s-e$, since locally
$L_A$ is $X-a$ times a unit. Thus $\deg_T H\ge(s-e)d$ and $\deg_X H\ge em$.
In the original coordinates the same argument gives total degree at least
$em+(s-e)d\ge sm$. When $e\ge s$, the factor $L_A^s$ already has degree $sm$.
The strict degree test for a word with at most $m$ agreements cannot force
its polynomial identity by this total-degree argument.

Even allowing $\deg_T H=d$ gives $\deg_X H\ge sm-1$ in sheared coordinates.
The only case left to check is $e=s-1$. The quotient on each nonzero row
is then a scalar multiple of $(T+a)^d-1$. If there are $z$ nonzero rows,
factor out the $m-z$ remaining row factors $X-a$. The surviving $z$ row
polynomials are linearly independent. Their coefficients of powers $T^d$
through $T^{d-z+1}$ form a Vandermonde matrix up to nonzero row and column
scalars, since $z\le d<p$. A polynomial of $X$-degree $k$ has row span of
dimension at most $k+1$. Restoring the extracted factors gives
$(s-1)m+(m-z)+(z-1)=sm-1$. Equality is attained by interpolating the
polynomials $(T+a)^d-1$ in $a$ and multiplying by $L_A^{s-1}$.
With that degree the strict root count guarantees an identity at perfect
agreement. Paley discrepancy requires control of agreement just above half.

**Classical Paley results.** At the second designated production prime the order-$2^{30}$
generator $g$ is a nonsquare. Simultaneous scaling by $g$ makes $S(A,B)=0$ for every pair
of unions of its cosets. For two geometric intervals in arbitrary such cosets,
$|S(A,B)|\le |A|+|B|$. Negating $B$ converts the sum convention above to graph differences.
At the first prime, the complete subgroup has quadratic row sum $-30929$ at one, and
all its elements are squares. Thus its ordered difference sum is $-33209760874496$.
The second-prime zero and interval bound are Lean theorems. The first-prime value is
an exact GMP evaluation. The scan pairs $g^i$ with $g^{-i}$, treats the two self-inverse
elements separately, and checks each shard endpoint by modular powering. Direct evaluation
of every ordered pair at the two small controls reproduced every dyadic subtotal.
[Cosets and intervals](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCosetCancellation.lean) ·
[Production character scan](../../../scripts/probes/probe_sponsor_paley_row.cpp)

For arbitrary sets in a finite field of order $q$, put $a=|A|$ and $b=|B|$.
The kernel-checked second moment yields $q|S|^2\le ab(q-a)(q-b)$ for every nontrivial
multiplicative character. For the quadratic character, the repository's unconditional Stepanov
fourth moment gives $r^2|S|^4\le17qa^3b^4$ whenever $1\le r\le b$ and $r^4\le q$.
Averaging over the $r$-subsets of $B$ yields this bound with no upper limit on $b$.
Thus $17q^{1+4\delta}\le ar^2$ suffices for a relative saving $q^{-\delta}$.
For arbitrary balanced sets of size $p^\epsilon$ below the square-root threshold, the
uniform saving remains open. [Lean estimates](../../../ArkLib/Research/ProximityGap/Frontier/PaleyBilinearDiscrepancy.lean) ·
[Kim–Yip–Yoo, Conjecture 2.12](https://arxiv.org/html/2309.09124v3#S2.SS4)

**Every pair of sets under almost every relative affine placement.** Fix arbitrary
$A,B$ in a finite field of size $q$ and a nontrivial multiplicative character
$\chi$. Put $a=|A|$, $b=|B|$, and $S(A,B)=\sum_{x\in A,y\in B}\chi(x+y)$.
There is an exact identity
$$
\sum_{u\ne0,\,v}|S(A,uB+v)|^2=ab(q-a)(q-b).
$$
To see it, $W(y)=\sum_{x\in A}\chi(x+y)$ has mean zero and
$\sum_y|W(y)|^2=a(q-a)$ by character orthogonality. Under a uniformly
random invertible affine map, each point of $B$ has a uniform image and
each pair of distinct points has a uniform ordered pair of distinct images.
Expansion of the square gives the identity, with all $q(q-1)$ maps counted.
For $a,b>q^\epsilon$ and $0<\delta<\epsilon$, the fraction of placements
with $|S(A,uB+v)|\ge q^{-\delta}ab$ is below $q^{-2(\epsilon-\delta)}$.
This includes arbitrary sparse shapes. The prescribed map $u=1,v=0$ can
belong to the exceptional set. Lean checked the identity and the exceptional
count for all nonnegative thresholds. Independent kernel replay with
`con-leche --verified` accepted the exports of both affine theorems (14,466
declarations) and both common-list interpolation theorems (13,638 declarations).
[Affine second moment](../../../ArkLib/Research/ProximityGap/Frontier/PaleyAffineSecondMoment.lean)

**Two graphs on the joint prize instance.** In the classical Paley graph, the subgraph
induced on the 128 code coordinates is 67-regular and its ordered signed sum is 896.
Lean checked Euler's criterion at every power of the domain generator. A separate
integer computation gives clique number 10, independence number 8 and signed matrix
norm below 30 on these coordinates. The signed matrix $K$ is circulant and symmetric.
Nine cyclic convolution squarings give $\operatorname{tr}(K^{512})<30^{512}$.
Every eigenvalue therefore has absolute value below 30. In particular all subsets
$U,V$ of the domain satisfy $|S(U,-V)|\le30\sqrt{|U||V|}$. Clique enumeration fixes
one vertex by transitivity, then recursively intersects ordered candidate sets with the
neighborhood of each chosen vertex. For the generalized graph with connection set
the same subgroup, Lean instead finds a nonprincipal additive period of magnitude
greater than $64$. The base-two logarithmic upper bound with constant one holds here
because $\log_2(p/128)>128$. The uniform prime-field logarithmic estimate remains open.
[Kernel-checked results](../../../ArkLib/Research/ProximityGap/Frontier/PrizeInstancePaleySpectrum.lean) ·
[Exact induced-graph calculation](../../../scripts/probes/probe_paley_joint_prize_domain.py)

**Arbitrary subsets of one production coset.** At either named prime let $H$ have order
$n=2^{30}$. For all $A,B$ in a common affine copy $t+cH$, $c\ne0$, the exact-arithmetic
certificate gives
$$
\left|\sum_{a\in A,b\in B}\chi(a-b)\right|\le K\sqrt{|A||B|},\qquad K_1=449676,\quad K_2=448831.
$$
In particular, for sets of size at least $2^{20}$ the relative discrepancy is below
$0.429$. This covers arbitrary choices of the two subsets *within* the specified copy.

To reproduce the certificate, compile the spectrum probe with C++17 and GMP, then
run it with arguments `first 128 4` and `second 128 4`. For a generator $g$, the signed matrix on $H$
has entries $\chi(g)^i v_{j-i}$ with $v_l=\chi(1-g^l)$. Multiplying the rows by signs
preserves singular values, giving the magnitudes of the discrete Fourier transform of
$v$. Split the exponents into 128 residue classes. At each frequency modulo $2^{23}$
sum the certified magnitudes across the classes before maximizing. The row phases in
the full transform have modulus one. Each radix-two transform uses fixed-point integer
arithmetic, with GMP square-root enclosures for its roots of unity and error below one
per row. The largest upper bounds occur at residues 66,773 and 3,625,762, respectively. The row sums
$-30929$ and $-1441$ at one agree with the independent character scans. Both certified
operator norms are below $14\sqrt n$. Applying the matrix bound to
indicator vectors yields the displayed inequality. Translation cancels in $a-b$,
and scaling contributes the common sign $\chi(c)$. These finite numerical inequalities
were computed outside Lean. [Certified transform](../../../scripts/probes/probe_sponsor_paley_spectrum.cpp)

**Product strata of the subgroup sumset.** For $H=\langle g\rangle$ at each named prime,
let $T_a=\{x+g^a/x:x\in H\}$. The ordinary signed Paley sums on $T_0,T_1$ are
$1,617,901,344$ and $-65,858,000$ at the first prime, and $3,686,242,496$ and
$-1,801,854,912$ at the second. Scaling gives every other product stratum. Each has
at least $2^{29}$ points and absolute discrepancy below seven times its size. Under
the verified fourth-energy floor the strata partition the nonzero subgroup sumset.
On two separately injective exponent intervals in the same stratum, the certified
one-dimensional Paley spectra bound relative discrepancy by $1.19\%$ when each has
length at least $2^{27}$. The trace kernel splits into the two indices $i-j$ and
$i+j-a$. Every complete double Fourier coefficient becomes a sum of at most two
products of known one-dimensional coefficients. Four exact integer class sums
suffice for each complete-stratum value. These are computed in GMP. The field
factorization, trace fiber multiplicity and cyclic sum transport are proved in Lean.
The full fixed mixed rectangles and arbitrary small sets remain open.
[Derivation and reproducibility](paley-product-traces.md) ·
[Lean proofs](../../../ArkLib/Research/ProximityGap/Frontier/PaleyInversionTrace.lean) ·
[Prime verifier](../../../scripts/probes/probe_sponsor_paley_trace.cpp)

**Arbitrary subsets of a single product stratum.** At the first named prime
every product stratum has Paley operator norm at most 115,376,587, and at
the second at most 115,376,586. These bounds also hold on every projective
image. Arbitrary subsets of a common stratum of sizes at least $2^{27}$
therefore have relative discrepancy below $0.86$. In the original chart,
centering the subset indicators and applying the certified full Fourier bound
improves this to $0.646$; at sizes at least $9n/100$ the bound is $0.982$.
A 512-point dyadic block
partition reduces the fourth-moment certificate to one-dimensional four-point
correlations of the packed Legendre rows. Four small fields reproduce the
block moments directly from the original matrices. The finite matrix algebra
is checked in Lean; the two production correlations use exact external
integer calculations. [Proof and reproducibility](paley-product-traces.md#arbitrary-subsets-of-one-product-stratum)

**Cancellation between product strata.** The union $2H\cup(1+g)H$ contains
exactly two antipodal points in every product stratum of $H+H$. These cosets
are disjoint and each has $2^{30}$ points. On arbitrary subsets of the two
different cosets the Paley operator norm is at most 415408 and 409401 at the
respective primes. On arbitrary subsets of the whole $2^{31}$-site union the
bounds are 865084 and 858232. The complete cross sums are −32,869,384,716,288
and zero. Independently, the $16385$ by $32768$ matrix inside the fixed
product pair $T_0,T_1$ has norm at most 1283 at either prime, certified by
integer Gram products. Scaling handles $2^{29}$ fixed product pairs per
prime. At the second prime, taking $k$ and $l$ consecutive dilations of two
arbitrary seed subsets in different product parities gives a relative
rectangular bound $1/k+1/l$. The Sidon property excludes transfer of the
within-subgroup Fourier row on a ratio diagonal $h$ of two distinct products
$s,t$ unless $h^2=t/s$, apart from the elementary zero or undefined shift.
A power saving for the complete individual $T_0,T_1$ pair remains open.
[Derivations and exact certificates](paley-product-traces.md#between-two-different-products) ·
[Lean identities](../../../ArkLib/Research/ProximityGap/Frontier/PaleyMixedProductTraces.lean)

**Independent subsets across mixed product runs at the second prime.**
For two runs of $2^{20}$ consecutive product strata of opposite parity,
arbitrary subsets of relative densities at least $3/4$ have relative
discrepancy below $0.556$. At half density a smaller named control has all
64 entries nonsquare on two length-sixteen runs. A separate power saving allows arbitrary
paired source selections and an independent Rudin–Shapiro mask on every
target seed. If $\bar a$ is the mean number of retained source sites per
seed, the bound is $O(\bar a^{-1/2}+K^{-1})$ across $K$ strata. At
$K=2^{20}$ and half source density it is below $0.0028$. The double
character signs telescope on the constant target and the complementary
convolutions have exact squared energy $2K$ times the input energy.
On full orbits the source may select positions arbitrarily with equal
even and odd counts per coset. At half source density the relative bound
is below $0.000062$. Separately, any source selecting one site in each
antipodal pair has exact cancellation against two prescribed adjacent
product strata of the other parity when both antipodal pairs per target
coset are independently retained or dropped. A residue-count identity
proves the generalization to every even divisor of the orbit length.
The same-stratum fourth moment cannot directly factor into two
one-dimensional terms on a genuinely mixed block: its four shifted
bilinear numerators are distinct absolutely irreducible polynomials.
[Proof, computational scope, and finite controls](paley-independent-stratum-masks.md)

**Sharp classification of cancellation for every mixed lag row.**
On a dyadic orbit, independent nonempty masks cancel every lag function
exactly when both balance parity and at least one balances every pair
of opposite residues at each higher dyadic level. Equivalently the
unsigned difference counts are constant and both parity counts balance.
Their cardinality product must be divisible by twice the orbit length.
At the second prime independently branching masks with 32768 and 65536
ordinary sites in opposite-parity cosets attain equality. Every lag has
exactly one representation of each sign. The Lean classification handles
all dyadic periods. The control exhausts all 65025 nonempty mask pairs
at period eight. [Proof and scope](paley-independent-stratum-masks.md#which-masks-cancel-every-possible-mixed-lag-row)

**Zero discrepancy on full reciprocal product strata at the second prime.**
For $A_s=T(s)\setminus\{0\}$ and any odd power $q$ of the generator, the
rectangle $A_s\times(A_{q^2s}\cup A_{q^{-2}s})$ has discrepancy exactly
zero. Its sides contain $2^{29}$ and $2^{30}$ ordinary points. For odd
product exponents all three strata already omit zero. Swapping the two
summation variables gives opposite signed discrepancies on the two individual
rectangles. The named Lean implication uses the Sidon property verified by
the external production scan. The individual absolute discrepancies remain
open. [Proof and scope](paley-product-traces.md#a-single-stratum-against-two-reciprocal-products)

**Cube-root scale for each individual mixed product pair.** Simultaneous
Stepanov interpolation bounds the total occupancy in any $J\le\sqrt m$
multiplicative cosets of a fractional-linear image of an order-$m$ subgroup
by $O(m^{2/3}J^{2/3})$ when $m+m^{3/2}\le p$. Its squared occupancies sum
to $O(m^{3/2})$. The signed fourth moment then gives relative discrepancy
$O(p^{1/8}n^{-3/8}+n^{-1})$ on every complete pair of distinct product
strata, for $4\mid n$ and $n\ge4p^{1/4}$. This saves a power for
$n\ge p^{1/3+\varepsilon}$. Lean verifies the simultaneous linear kernel
and the integer occupancy bound. The summation and moment deduction are
given in the written proof.
[Derivation](paley-mixed-trace-saving.md#a-power-saving-above-the-cube-root-scale) ·
[Finite theorem](../../../ArkLib/Research/ProximityGap/Frontier/MobiusSubgroupBound.lean)

**Full mixed products below square-root size.** On any prime field, for
a cyclic subgroup of order $n$ divisible by four and $n\ge4p^{1/4}$, the
relative Paley discrepancy on every two distinct prescribed product strata
is $O(p^{1/8}/n^{1/3}+p^{-1/8}+n^{-1})$. This saves a power whenever
$n\ge p^{3/8+\varepsilon}$. At Goldilocks $p=2^{64}-2^{32}+1$ and
$n=2^{30}$, every such full pair has relative discrepancy **strictly below
four fifths**. Its two sides each have about one eighth of square-root size.
In ratio and product coordinates the mixed kernel becomes a signed subgroup
row evaluated at a fractional-linear map. Its coset occupancy is bounded
by the positive-characteristic gcd theorem of Corvaja and Zannier, or by the
repository's integral Stepanov theorem. The signed amplification bound, finite
Stepanov application, Goldilocks primality, and the two complete exceptional-row
estimates passed Lean. The complete theorem on the ordinary Goldilocks sets
now passes Lean as well, including the two-to-one cyclic reindexing and both
branch-fiber corrections. At either named prize prime, even setting the
occupancy and moment constants to one leaves this fourth-moment upper bound
above the rectangle area. [Full set theorem](../../../ArkLib/Research/ProximityGap/Frontier/GoldilocksMixedTrace.lean) [Derivation and constants](paley-mixed-trace-saving.md) ·
[Finite Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/PaleyMixedTraceSaving.lean)

**Fourier energy of a weighted code domain.** Let $D=t+cH$, write
$S_{xy}=\chi(x-y)$ on $D$, and for complex weights $z$ put
$\widehat z(r)=\sum_{x\in D}z_x e^{2\pi irx/p}$. For nonzero squares $R$ and
nonsquares $N$, let $E_U=\sum_{r\in U}|\widehat z(r)|^2$. Parseval gives
$E_R+E_N=p\|z\|_2^2-|\sum z_x|^2$. The quadratic Gauss sum at either prime gives
$E_R-E_N=\sqrt p\,z^*Sz$. Thus the Fourier matrix with rows from $R$ scaled by
$\sqrt{2/p}$ and the zero row scaled by $1/\sqrt p$ has Gram matrix $I+S/\sqrt p$
on $D$. The two certificates give distortion below $2^{-60}$ on every such support.
For $z_x=e^{-2\pi it'x/p}$ on $H$, this bounds the signed quadratic partition of
the energies of *all* translated additive periods. Bounding the largest individual
period remains open. This deduction uses the classical quadratic Gauss sum evaluation
and the computed operator norm. [Paley Fourier matrix](https://arxiv.org/abs/2011.02907)

A fractional linear map sends the signed matrix on its non-poles to the original
matrix up to a common sign and row and column signs. The same two operator bounds
therefore hold on subsets of a common projective image of $H$ in the finite field.
[Character identity](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCosetCancellation.lean)

There is a limit to covering arbitrary sparse pairs by these images. The ordered
cross ratios of four distinct elements of $H$ occupy fewer than $n^3$ values,
since multiplying through by the inverse of the first entry fixes it to one.
Given $t$ selected finite points whose quadruples avoid these values, at most
$t+t(t-1)(t-2)n^3$ next points are forbidden. For each ordered triple and
cross ratio the fourth point is unique on the projective line. The set of
forbidden cross ratios already includes every ordering of an $H$ quadruple.
At either prime this bound is below $p$ for $t<2^{22}$. Consequently there
exists a set of $2^{22}$ points meeting every projective image in at most three.
Split it into two equal parts to obtain a sparse pair on which these local matrix
bounds alone give no cancellation. This counting argument concerns the coverage
of the proof method and makes no claim about the sign of that pair's discrepancy.

## Exact four-rate thresholds at budget two and length sixteen

Let $D$ be any smooth domain of length 16 over a finite field of order $q$
with $\lfloor q/2^{128}\rfloor=2$. The following are the first failing closed-ball
error counts. At every positive interleaving width, the security predicate holds
exactly at real radii strictly below the indicated count divided by 16.

| Rate | First MCA failure | First list failure |
|---|---:|---:|
| $1/2$ | 2 | 5 |
| $1/4$ | 2 | 8 |
| $1/8$ | 2 | 10 |
| $1/16$ | 2 | 11 |

For MCA the same first failure holds for every injective length-$n$ domain
and dimension $k$ with $k+3\le n$ at budget two. For lists, take three distinct words
at agreement $t$. Two words contribute at most $n+k-1$ agreements with the
center in total. Three contribute at most $n+3(k-1)$, since every agreement at
a site after the first uses an agreeing pair. At the first three rates, three
explicit polynomials attain the next grid point. Their pairwise agreements occur
on three fibers of the power map of degree $4,2,1$, respectively, together with
common locator roots. Three constants suffice at the last rate. Lean verifies the
two answer functions against the full operational review contract for every
such input field, ordering of the domain, eligible dimension and positive width.
[Joint theorem](../../../ArkLib/Research/ProximityGap/Frontier/BudgetTwoSixteenReview.lean) ·
[Uniform witnesses](../../../ArkLib/Research/ProximityGap/Frontier/SixteenCosetListLower.lean) ·
[MCA theorem](../../../ArkLib/Research/ProximityGap/Frontier/BudgetTwoMcaBoundary.lean)

On the order-16 subgroup of the prime field
$p=680564733906249808969588989158290882561$, the largest absolute nonprincipal
additive period belongs to exactly one multiplicative coset. Its least positive
frequency is $340274770462278292654815367542743271468$, its sign is negative,
and its magnitude lies in
$[15.999999991006943333,\;15.999999991006943336]$.
The degree is 16. On the same code Lean proves a positive period above $16-10^{-8}$
at a different frequency, together with both coding thresholds.
[Joint formal statement](../../../ArkLib/Research/ProximityGap/Frontier/BudgetTwoSixteenReview.lean)

The global maximum has an exact-arithmetic certificate outside Lean.
With $g$ of order 16, eight antipodal pairs determine each period. Signed
residues for a positive candidate, and the odd residues $2(bg^i\bmod p)-p$
for a negative candidate, belong to an integer lattice of index $p^7$.
Eight signed rotations of a short vector give a basis with determinant
of absolute value $p^7$. The cosine chord bound limits the squared norm
of any lift capable of winning. Exact inverse-basis bounds and parity leave
560 positive and 416 negative candidate frequencies after the norm test.
Rational Taylor bounds separate the two winning cosets from all competitors.
Run the standard-library Python probe with optimization enabled to reproduce
the full enumeration and the interval.
[Extremal-period certificate](../../../scripts/probes/probe_budget_two_sixteen_period.py)

There is also a uniform statement as the prime varies. If a nonempty domain
$D\subseteq\mathbb F_p$ is covered by $d$ signed representatives, Lean produces
a nonzero frequency with $|D|-\operatorname{Re}\eta_b<8\pi^2|D|p^{-2/d}$.
Partition the phases of the representatives into $K$ equal intervals each.
For $K^d<p$, two frequencies have the same interval in every coordinate.
At their difference, $1-\cos\theta\le\theta^2/2$ gives a deficit strictly
below $2\pi^2|D|/K^2$. For a subgroup $H$ of fixed dyadic order $n=2d$,
one representative of each antipodal pair suffices. Together with the
dyadic determinant bound earlier in this ledger, this gives
$$
\frac{8n}{d}(2p)^{-2/d}\ \le\
n-\max_{b\ne0}|\eta_b(H)|\ <\ 8\pi^2 n\,p^{-2/d}.
$$
In particular the deficit has order $p^{-1/4}$ for order 16 as $p$ ranges
over primes congruent to one modulo 16. The proof of the right inequality
is kernel-checked. The left uses the written cyclotomic determinant argument.
The sparse prime-field upper bound with growing subgroup order remains open.
[Signed-cover bounds](../../../ArkLib/Research/ProximityGap/Frontier/PrimeFieldPeriodAlignment.lean) ·
[Dyadic determinant check](../../../scripts/probes/probe_paley_dyadic_period_ceiling.py)

For fixed dyadic $n=2d$, this also bounds the number of candidate vectors in
the exact search independently of $p$. In the phase lattice of the first $d$
powers of a generator, every nonzero vector $v$ and its signed rotations form
a matrix of nonzero determinant divisible by $p^{d-1}$. Nonvanishing follows
from irreducibility of $X^d+1$ over $\mathbb Q$, and divisibility follows
because the columns span at most one dimension modulo $p$. Hadamard's
inequality gives $\|v\|_2\ge p^{1-1/d}$. For a maximizing frequency take
centered lifts with denominator $m=p$ for its positive sign or odd lifts
with $m=2p$ for the negative sign. The chord bound gives
$16\|v\|_2^2/m^2\le n-|\eta_b|$, so $\|v\|_2<2\pi\sqrt d\,p^{1-1/d}$.
Disjoint balls of radius $\tfrac12 p^{1-1/d}$ around these lattice points
fit in a ball with that radius added to the search radius. Their volume ratio
bounds the count by $(1+4\pi\sqrt d)^d$. The order-16 certificate above
computes a much smaller search region from its explicit basis.

## Production list bounds at the Johnson threshold and one step beyond

At the next candidate production list steps, the combination of affine coordinate cuts and shortened pair counts gives lower bounds for the affine dimension of any over-budget list. At half rate and 314,491,700 errors the first and second named budgets require dimensions **58** and **60**. At one-eighth rate the corresponding dimensions are **20** at 694,116,763 errors and **21** at 694,116,764 errors. At one quarter the dimensions are **29** and **30**, and at one sixteenth they are **15** and **16**. These conditions hold for every injective domain and every positive width. Lean verifies the affine-dimension recurrence, its specialization to actual interleaved Reed–Solomon lists and all eight numerical certificates. [Proof and eight numeric certificates](saturated-list-pencils.md#affine-rank-from-shortened-pair-counts)

At the first eighth-rate list frontier Lean now forces **765,474,164** split neighbors. Even after deleting any **82,554,037** neighbors, their differences have only constant common divisors. A separate written covering argument extracts **19 linearly independent differences with gcd one**. The argument bounds the probability that an 18-leaf intersection covers the rest of the star by just two of its sites. [Lean theorem for scalar and interleaved overflow](../../../ArkLib/Research/ProximityGap/Frontier/PrimitiveSaturatedStar.lean) · [Covering proof and numeric certificates](saturated-list-pencils.md#nineteen-primitive-independent-differences-at-the-first-eighth-rate-frontier)

Any violating first-prime eighth-rate list at 694,116,763 errors must also have a head with **765,474,163 fully saturated neighbors whose differences have gcd one**. Between 19 and 21 of these differences can be taken linearly independent with gcd one. A second necessary configuration has 18 affinely independent words in a complete bipartite graph with nine words on each side. Its 81 cross differences are fully split on the domain and have common gcd degree at most 23,475. At half rate the corresponding full rectangles have sides 12 and 15 at the first and second budgets. Counting common neighbors of independent word sets and bounding the variance of site frequencies gives full or near-full rectangles at all eight cells. [Proof and exact certificates](saturated-list-pencils.md#independent-split-rectangles-and-primitive-stars)

For $n=2^{30}$ the following closed balls have list size at most $n$ on
**every** injective evaluation domain, for every finite interleaving width.
At rates $1/2,1/4,1/8,1/16$ the certified error counts are respectively
$314491699,536870913,694116762,805306370$. These are safe at both named
prime fields' 128-bit budgets. Choose exactly $t=n-e$ agreement sites for
each word. Distinct resulting sets meet in at most $k-1$ sites. When
$t^2>n(k-1)$ their centered indicator vectors have strictly negative pairwise
inner products, giving at most $n$ vectors in their $(n-1)$-dimensional
span. [Four-rate Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/InterleavedListJohnsonRank.lean)

At rate $1/8$ the **second** named prime is safe one more step, through
$694116763$ errors. Here $t=379625061$ and $t^2<n(k-1)$, while
$t^2>(n-1)(k-1)$. For each coordinate, the agreement sets omitting it have
at most $n-1$ members by the previous argument on the other coordinates.
Each set is counted $n-t$ times. Thus the list has at most
$\lfloor n(n-1)/(n-t)\rfloor=1660990722$ members, below the exact
budget $2147483648$. This argument bounds every center at every width.
An over-budget center at the subsequent error count is still unknown.
[Puncturing proof](../../../ArkLib/Research/ProximityGap/Frontier/InterleavedListJohnsonPuncture.lean)

An independent quadratic estimate at this same grid point gives $1931589824$.
Write $V=t(n-t)$ and $U=n(k-1)-t^2$. In the centered Gram matrix
$G_{ij}=n|S_i\cap S_j|-t^2$, the diagonal is $V$ and every off-diagonal
entry is in $[-t^2,U]$. Summing $(G_{ij}-U)(G_{ij}+t^2)$ over all entries
and using $\sum G_{ij}\ge0$ and $n\sum G_{ij}^2\ge L^2V^2$ gives
$L(V^2-nUt^2)\le n(V-U)(V+t^2)$ when $U\le t^2$. Lean checks the
inequality over arbitrary finite set families and its specialization to the
canonical list size at the second prime.
[Quadratic inequality](../../../ArkLib/Research/ProximityGap/Frontier/AgreementQuadratic.lean) ·
[Production specialization](../../../ArkLib/Research/ProximityGap/Frontier/InterleavedListJohnsonQuadratic.lean)

## 2026-11-21 · The optimized-power apolar bound and the exact lower-rate error curves

The reciprocal interpolation proof now applies to every positive integral power $m$. If $d=n-k-1$, $2e\le n-k$ and $n<m(d+2-e)+e$, then every genuine Reed–Solomon bad-scalar family on every injective length-$n$ evaluation domain satisfies
$$
M_e\le\max\left(e+1,\ m\left(1+\left\lfloor\frac{e}{d+2-2e}\right\rfloor\right)\right).
$$
The optimized power is $1+\lfloor (n-e)/(d+2-e)\rfloor$. At the unique-decoding endpoint $n=k+2e$, $e>0$, this gives $M_e\le(e+1)\lfloor(n+1)/(e+1)\rfloor$. The proof uses the actual received words. It treats odd and even powers separately in the reciprocal-coordinate interpolation, then descends in the parameter chart. The uniform cubic predecessor result has separately passed independent replay over 39,394 declarations. [Optimized power and endpoint](../../../ArkLib/Research/ProximityGap/Frontier/ApolarPowerBound.lean) · [Arbitrary-power bad-event theorem](../../../ArkLib/Research/ProximityGap/Frontier/SharpApolarMCA.lean) · [Reciprocal-chart argument](../../../ArkLib/Research/ProximityGap/Frontier/ApolarCubicObstruction.lean)

For every prime-field multiplicative subgroup of length $n=k+2a$ with $k\ge2$ and $n\le3a+1$, the scalar MCA numerator equals **$e+1$ at every $0\le e<a$** and **$2a+2$ at $e=a$**. All the upper bounds also hold for arbitrary injective evaluation domains over finite fields. At length $2^{30}$ the exact endpoint numerators are **805306370, 939524098, and 1006632962** at rates $1/4$, $1/8$, and $1/16$, respectively. Thus the full scalar error curves up through $3/8$, $7/16$, and $15/32$ are determined on all three lower-rate production subgroups. The existing rate-sixteenth staircase already established its special case. These statements concern the full numerator and allow comparison with any integer field budget. All six new Lean declarations used only the three standard axioms. [Full curves](../../../ArkLib/Research/ProximityGap/Frontier/ApolarPowerBound.lean)

### Two-sided bounds at the production length

At length `2^30`, every smooth coset over the prime `65·2^239+1` has operational 128-bit line-MCA suprema in the four intervals below, for every positive interleaving width. The lower endpoint passes the exact probability test and the upper endpoint fails it. The subgroup of this length exists in the stated field. The same endpoint tests hold for all primes throughout the field-budget interval of `FourRateSmoothMca128.BudgetWindow`. The upper witnesses come from actual complete power fibers. The lower bounds hold on arbitrary injective evaluation domains. [Kernel-checked simultaneous endpoint tests and suprema](../../../ArkLib/Research/ProximityGap/Frontier/ProductionMcaIntervals.lean)

| Rate | Good radius | Failing radius |
|---|---:|---:|
| 1/2 | 39/128 | 31/64 |
| 1/4 | 67/128 | 95/128 |
| 1/8 | 86/128 | 111/128 |
| 1/16 | 99/128 | 239/256 |

### Short congruences after projection onto order-sixteen blocks

At either production prime, choose one arbitrary element of every multiplicative coset of the order-sixteen subgroup inside the order-$2^{30}$ domain. Every such choice contains at least **3,132,099 pairwise disjoint supports** of balanced signed relations of weight at most fourteen. In each relation the positive and negative coefficients are all units, and no two entries come from the same block. Consequently the relations survive a projection keeping just one coordinate per block. The assertion holds for every choice of those coordinates.

Every set of $23,259,482$ anchors has more seven-subsets than there are elements of the larger field. Take two distinct seven-subsets with equal sum, remove their common points and delete the resulting support of at most fourteen anchors. Starting with $2^{26}$ anchors, the same pigeonhole argument still applies before each of the stated number of deletions. Lean checked this packing for arbitrary finite abelian groups and the literal numerical threshold. Each disjoint relation can independently be used with either sign or omitted. Thus for $0<z\le1$ the sum of $z^{\|v\|_1}$ over signed congruence vectors on these coordinates is at least $(1+2z^{14})^{3132099}$. This rules out exact factorization into the individual blocks. It gives a lower bound on uncentered weighted energy and leaves its difference from the zero-frequency contribution open. [Kernel-checked packing](../../../ArkLib/Research/ProximityGap/Frontier/ProjectedShortRelations.lean)

### The polynomial prime-field range and the Montgomery–Vaughan–Wooley conjecture

For $n\mid p-1$ set $k=(p-1)/n$. The complete $k$th-power sum in Montgomery, Vaughan and Wooley (1995) is exactly $S(p,b)=1+k\eta_b(H)$, since every element of $H$ has $k$ preimages among the units. Their explicit conjecture in the introduction gives $|S|\le (1+o(1))\sqrt{2kp\log(kp)}$ as both $k$ and $p/k$ tend to infinity. Thus it would imply the desired big-O period scale whenever $n\le p^{1-\varepsilon}$ for fixed $\varepsilon>0$, since $p/k=n+1/k$ and $\log(kp)=O_\varepsilon(\log k)$. In the production range it identifies the proposed cancellation bound with a dyadic-image restriction, up to constants and the logarithm base, of a classical power Gauss sum conjecture. The unconditional Theorem 1 of that paper assumes $2k\nmid p-1$, whereas every even-order $H$ here has $2k\mid p-1$.

Cochrane, Hart, Pinner and Spencer's Theorem 2.1 instead bounds the error in additive representation counts using the largest period as an input. Their coverage results concern the existence of representations and do not supply that upper bound. The generalized birthday relations above concern the uncentered local representation counts. [Montgomery–Vaughan–Wooley, pp. 1–2](https://www.math.purdue.edu/~twooley/publ/1995%20GSUM.pdf) · [Cochrane–Hart–Pinner–Spencer, Theorem 2.1](https://www.math.ksu.edu/~cvs/cochrane_hart_pinner_spencer-waring_subgroup.pdf)

### The exact four-fiber pattern threshold, including all four literal MCA events

Let $H$ be any monic degree-$h$ polynomial with four complete $h$-point fibers over distinct $\alpha_0,\alpha_1,\alpha_2,\alpha_3$. In each fiber $i$ prescribe an **arbitrary** set of $r_i$ sites at which all four decoders should agree. Require decoder $i$ to agree everywhere outside fiber $i$ and to miss exactly the other $h-r_i$ sites of its own fiber. At code dimension $2h$, with scalar labels $\alpha_i$, this simultaneous decoding pattern with genuine MCA failure for all four scalars exists **if and only if** $\sum_i r_i<h$. The upper bound applies to every tuple of distinct scalar labels and also forces the cross-ratio equality above. In the balanced case, the smallest simultaneous error count is $h-\lfloor(h-1)/4\rfloor$. Taking $H=X^h$ gives this result for the four interlaced index classes in any smooth coset of size $4h$.

For sufficiency, take $M$ to be the nodal polynomial of the prescribed common sites and put $v=MH^2$, $u=M(H^3-(\sum_i\alpha_i)H^2)$. At scalar $\alpha_i$, subtracting $M\prod_{j\ne i}(H-\alpha_j)$ leaves a decoder of degree less than $2h$ with exactly the specified agreements. Each witness includes at least $3h$ sites. Since $2h\le\deg v<3h$, no codeword agrees with $v$ on that witness, which proves the literal MCA event. Conversely, the two normalized check polynomials factor through proportional degree-$<h$ quotients. A nonzero quotient vanishes at every prescribed common site. If all but one decoding word were globally exact, two entire codewords would already span the received pair and preclude MCA failure. This exact result concerns the four prescribed fiber supports. It gives no bound on arbitrary witness patterns at the general prize threshold. All three endpoint declarations passed Lean with only the standard axioms. [Construction, necessity and threshold](../../../ArkLib/Research/ProximityGap/Frontier/FourFiberThreshold.lean)

### The dyadic fourth-energy floor forces the signed third moment

Let $H=-H$ be a multiplicative subgroup of dyadic order $n$ in characteristic greater than three. Its exact fourth-energy floor $E_2=3n(n-1)$ forces **zero ordered zero-sum triples**. Thus the signed cubic Fourier moment over all nonzero frequencies is exactly $-n^3$ for every primitive additive character. Both designated prime fields satisfy the fourth-energy hypothesis by the independent exhaustive modular computation recorded above.

To see this, put $R=\{x\in H:1-x\in H\}$. The floor gives $|R|\le2$. The map $f(x)=(1-x)^{-1}$ preserves $R$ and has $f^3(x)=x$. A fixed point satisfies $(-x)^3=1$. Since $-x\in H$ and the exponent is coprime to three, this gives $x=-1$, which would force $3=0$. Every nonempty orbit therefore has three elements, so $R$ is empty. The earlier G105 identity gives $Z_3=n|R|=0$, and additive-character orthogonality with the zero frequency removed yields the signed moment. The implication and the Fourier identity both passed the pinned Lean kernel. The calculation supplies the zero-triple premise in the depth-six decomposition; its primitive quadruple strata still require separate bounds. [Kernel proof](../../../ArkLib/Research/ProximityGap/Frontier/DyadicSidonTriple.lean)

### Squarefree retention and a genuine regular Taylor pole

The retained squarefree certificate exceeds both named production budgets at all four beyond-Johnson test radii even if its Taylor exponent is replaced by zero. Writing B for the total jet cap, its ordinary and regular components respectively cost at least B(n−A) and B(n−A)(n−D)/(A−D), independently of both retention thresholds and of the height. Every successful beyond-Johnson shifted profile with positive derivative cap needs B≥2. At the four test radii the resulting total lower bounds are respectively greater than 2.16n, 4.51n, 7.13n, and 10.38n. For the actual four certificates the regular component alone exceeds respectively 46n, 114n, 193n, and 349n. At a generally sufficient Taylor exponent its lower bound includes the factor 3D−2 in place of B. These are lower bounds on the stated numerical controller. [Squarefree profile and exact numerical comparisons](../../../ArkLib/Research/ProximityGap/Frontier/SquarefreeRetentionFloor.lean)

A degree-D polynomial solution can itself require a denominator of unbounded order. Over F(T), take the equation (X+T)P′=DP with solution P=(X+T)^D/T^(D−1). At the coordinate origin the initial value and slope are T and D, and the separant is T. The actual rational Taylor coordinate of degree D admits a numerator in F[T] over the denominator T^τ exactly when τ≥D−1. This holds for every field of characteristic zero or greater than D, including both named primes. The example concerns a fixed-center chart with polynomial parameter coordinates. [Kernel-checked differential equation and Taylor-chart lower bound](../../../ArkLib/Research/ProximityGap/Frontier/RegularTaylorPole.lean)

The rational-fiber construction is now proved in Lean. At $n=k+2e$, use the monic degree-$(e+1)$ pencil $P-cB$, domain vanisher $V$, and $W=(V/B)\bmod P$. The rows $xW/P,-W/P$ have a literal bad event for each label $t$ whose other $e$ fiber roots lie in the domain. The denominator $P$ avoids the domain and is coprime to $B$. Thus three disjoint $(h+1)$-subsets with collinear monic vanishers on a smooth domain would suffice for the sharp endpoint; an arbitrary rational denominator is permitted. The companion no-joint proof uses a linear polynomial modulo $P$ and applies to the same agreement set as the fold. [Proof and subgroup criterion](rate-half-apolar-endpoint.md#rational-functions-give-a-broader-construction) · [Kernel-checked identities and event](../../../ArkLib/Research/ProximityGap/Frontier/RationalFiberEndpoint.lean)

The unique-decoding endpoint upper count is now **proved optimal over arbitrary evaluation domains** whenever $e+1$ does not divide $n+1$, for every $n=k+2e$ with positive $k,e$. On every prime $p>n$ splitting $e+1$, one domain and one received pair attain $(e+1)\lfloor(n+1)/(e+1)\rfloor$. The error probability on that same domain is exactly the count divided by $p$, and these examples exist over arbitrarily large primes. Each of the three claims passed Lean on the standard axioms. [Optimality theorem](../../../ArkLib/Research/ProximityGap/Frontier/ApolarPowerOptimal.lean)

When $e+1$ **does** divide $n+1$, deleting one site of a union of full power fibers produces **$n-e+1$** genuinely bad labels on every such splitting prime. The deleted site supplies an additional scalar because only the other sites of its fiber are required in the domain. The deleted-site theorem and all preceding full-fiber results passed Lean with the standard axioms. The matching upper is now kernel-checked using the complete span of the locator coefficients, weak coordinate-degree interpolation, and cleared parameter descent. [Deleted-site construction](../../../ArkLib/Research/ProximityGap/Frontier/PowerFiberEndpoint.lean) · [Divisible endpoint proof](apolar-divisible-endpoint.md)

An irreducible terminal-height quartic whose generic Galois group preserves a pairing of its four roots carries fewer than **4,000,000+150h** bad parameters ($h\le34$). The block labels give a quadratic resolvent of parameter degree at most $4h$. The square-specialization bound either limits its parameters or splits the blocks over a parameter-only quadratic extension. Applying the same Sylvester argument to the two block discriminants uses coefficient-vector heights on this parameter curve. Each genuinely split block then has coefficient pole degree at most $4h$ after one additional quadratic extension; a million witnesses on a component would force a generic polynomial secant. This leaves the primitive quartic Galois groups $A_4,S_4$ for this argument. [Complete reduction](second-prime-quadratic-discriminant.md)

### Operational line-MCA capacity law for arbitrary prime-field evaluation domains

Fix the actual $2^{-128}$ security test, and let $\delta^*$ be the supremum of its good radii in $[0,1]$. For every prime $p$, $0<k<n$, every embedding of $n$ points in $\mathbb F_p$, and every $g>0$, Lean proves the finite sandwich
$$1-k/n-g\ \le\ \delta^*\ \le\ 1-(k+1)/n$$
whenever $n\ge N_g$, $2^{128}C_g n^{d_g+1}\le p$, and $p\le(2^{128}-1)\binom{n}{k+1}$. Here $N_g,C_g,d_g$ are the repository's uniform capacity-theorem quantities. The upper bound on its own needs only the binomial field-size condition. Its proof combines actual failure at radius 1 with the equality of the MCA error throughout the last $k+1$ agreements. [Finite bounds](../../../ArkLib/Research/ProximityGap/Frontier/PrimeFieldCapacityWindow.lean)

For any sequence of such embeddings with $n\to\infty$, suppose $p\ge n^d$ eventually for each fixed natural $d$ and $p\le 2^{\min(k+1,n-k-1)}$ eventually. Then $(1-k/n)-\delta^*\to0$. The upper field-size assumption can also be replaced by $p\le(2^{128}-1)\binom{n}{k+1}$ eventually. This yields $\delta^*\to1-\rho$ whenever $k/n\to\rho$. The power-of-two bound follows from the central binomial recurrence and symmetry. The same capacity-gap convergence holds with any sequence of positive interleaving widths. These are actual Lean `Tendsto` statements for the operational supremum. All eight endpoint audits use only `propext`, `Classical.choice` and `Quot.sound`. The law does not determine exact finite radii outside the previously resolved cases. [Limit theorems](../../../ArkLib/Research/ProximityGap/Frontier/PrimeFieldCapacityWindow.lean)

## Three degree-$(h+1)$ rational fibers on the smooth domain

Let $H=\mu_{4h}$, $d=h+1$, and $m\mid h$ with $m\ge2$. If two full degree-$d$ fibers each comprise $h/m$ full $\mu_m$ cosets and one extra site, every third fiber has at most $2h/m\le h$ sites. On each remaining coset the ratio of the two vanishers is a nonzero constant times $(X-a)/(X-b)$, where $a,b$ are the two distinct extra sites. That function takes each value at most once per coset. Lean checks the injection, the count of remaining cosets, and the strict comparison with $d$. Conversely, any two disjoint $d$-element subsets $A,B$ are full fibers of $F_A/(F_A+F_B)$ at 0 and 1, where $F_A,F_B$ are their monic vanishers. Three full fibers for an unrestricted rational pencil on the designated smooth subgroup remain open. [Coset obstruction](../../../ArkLib/Research/ProximityGap/Frontier/SmoothRationalFiberObstruction.lean)

### Fixed domain zeros at the first half-rate successor

The five-label whole-stack bound at $e=2^{28}+1$ now extends, by a written shortening proof, to a fixed degree-$h$ locator with fewer than $h$ distinct roots on the evaluation domain, including repeated roots. A nonzero residual after division by the domain-root polynomial forces all $h+1$ errors outside those roots. Shortening restores a pole-free rational presentation and leaves room for the single possible exceptional scalar. The case of $h$ distinct domain roots and the moving-locator cases remain open. [Fixed-domain-root reduction](apolar-successor-domain-roots.md)

The extra span and weak-coordinate steps in the divisible-case upper argument now pass the pinned Lean kernel. For an affine rectangular polynomial matrix, a minimal primitive kernel vector of degree $l$ has coordinate entries spanning all polynomials of degree at most $l$. If a linear relation on its parameter coefficients existed, scalar multiplication by its reversed relation would make the degree-$l$ coefficient vanish. The terms of smaller degree form another kernel vector because the matrix is affine. Minimality forces that vector to vanish, and primitivity at zero then kills the relation. For the actual normalized syndrome, the identity $qW_f=fW_q$ for apolar $q$ together with generic coprimality implies $f\mid q$, giving the necessary minimality. The proof applies to nonreduced locators. These statements and the weak coordinate-degree interpolation passed with only the standard three axioms. [Affine-kernel lemma](../../../ArkLib/Research/ProximityGap/Frontier/ApolarAffineKernelSpan.lean) · [Actual locator span](../../../ArkLib/Research/ProximityGap/Frontier/ApolarCoefficientSpan.lean) · [Coordinate-boundary interpolation](../../../ArkLib/Research/ProximityGap/Frontier/ApolarBorderCoordinates.lean)

## 2026-11-21 · No four rate-half codewords within nine errors on the 32nd roots of unity

**Result (characteristic zero, computer-assisted).** Over any field of characteristic zero, the code $\mathrm{RS}[32,16]$ evaluated on $\mu_{32}$ has at most **three** codewords in every Hamming ball of radius $9=n/4+1$. The octagon $\mathrm{RS}[8,4]$ on $\mu_8$ has four at radius $3=n/4+1$, and the earlier exhaustive check found none at radius 5 on $\mu_{16}$ over the budget-three prime. So the octagon star behind the $7/24$ list and MCA ceilings has no analogue on 16 or 32 fibers. The statement is about characteristic zero. A configuration modulo one large prime that does not lift is not excluded by this proof, and nothing here is a statement at length $2^{30}$.

**Reduction to split pencils.** Let $n=4b$, $k=2b$ and let four codewords have error sets $E_i$ of size at most $b+1$ against one word. Minimum distance $2b+1$ gives $|E_i\cap E_j|\le1$, and a difference $P_i-P_j$ with $|E_i\cup E_j|=2b+1$ is a constant times $K/L_{E_i\cup E_j}$, where $K=X^n-1$ and $L_S$ is the monic vanisher of $S$. Counting sites by their number of erring heads leaves exactly these overlap graphs on the four heads: the star (one head with $b$ errors, the other three pairwise meeting), a graph containing a triangle whose three overlaps are distinct sites, the pattern with one site where three heads err plus two further overlaps, and the 4-cycle. Two sites with three erring heads would give some pair two common errors.

* A triangle $i,j,l$ with three distinct overlap sites gives $c_{ij}L_{Q_l}+c_{jl}L_{Q_i}+c_{li}L_{Q_j}=0$ with all $c\ne0$, where $Q_i$ is $E_i$ without its two overlap sites. These are three monic, pairwise coprime polynomials of degree $b-1$ with all roots in $\mu_n$ and linearly dependent. Call this a **three-split pencil** of degree $b-1$. The star, every pattern with five or six overlaps, the triangle-plus-edge pattern, and the three-error-site patterns all contain such a triangle.
* The 4-cycle $0,1,2,3$ with private sets $Q_i$ ($b-1$ points) and overlaps $s_{01},s_{12},s_{23},s_{30}$ gives, modulo $L_{Q_0}$, that $L_{Q_3\cup s_{23}}/L_{Q_1\cup s_{12}}$ is constant on $Q_0$, and the same at every vertex.

**Finite-field census for the $\mu_{32}$ exclusion.** After normalizing the distinguished support by rotations and reflection and ordering the other two supports, the split-prime verifier finds among the filtered supports (i) no degree-seven three-split pencil candidate, (ii) 23 degree-eight candidates, all with antipodally symmetric outer supports, and (iii) 33 candidates $(Q_0,A,C)$ with a seven-point $Q_0$ and disjoint eight-point sets $A,C$ whose vanisher ratio is constant on $Q_0$. Both $A$ and $C$ are antipodally symmetric in all 33 candidates. A characteristic-zero configuration must survive these tests. The counts 23 and 33 enumerate normalized finite-field survivors. They do not count characteristic-zero lifts or quotient by the stabilizer of the distinguished support. Item (i) removes every pattern containing a triangle. In the 4-cycle, (iii) makes both $Q_1\cup\{s_{12}\}$ and $Q_1\cup\{s_{01}\}$ antipodally symmetric. $Q_1$ has seven points, so both completions must add the unique antipode of its unpaired point, forcing $s_{12}=s_{01}$. This contradiction proves the exclusion.

**How the census is made rigorous.** At a root $\beta$ of $B$ in a pencil $A-\lambda B=(1-\lambda)C$ with complement $D$ of the three root sets, $L_C(\beta)^2(1-\lambda)L_D(\beta)L_B'(\beta)\beta=n$. Hence $L_D(\beta)L_B'(\beta)\beta$ lies in one square class of $\mathbb Q(\zeta_{32})$ for all $\beta\in B$. All factors are units away from 2, so the quadratic characters modulo 16 primes $q\equiv1\pmod{32}$ must agree. This is a necessary condition on the pair $(B,D)$ alone and costs one XOR per subset: $1.2\cdot10^{11}$ pairs at degree 8 leave 3736 candidates, $2.3\cdot10^{11}$ at degree 7 leave 748, and the 4-cycle analogue leaves 4077. Each candidate is then decided exactly modulo the 61-bit split prime 1332653270109928577 by enumerating its half splits. A characteristic-zero configuration survives both steps. For the star alone there is a faster test: the three equal locator ratios multiply to a known product, so that product must be a cube, and cubic characters modulo 14 primes $q\equiv1\pmod{96}$ reject all 165288 classes of $T$ in a quarter of a second. Filter-free brute force at lengths 8 and 16 reproduces the filtered counts 19, 23, 7 and 37.

**What a star would have bought.** In the common-direction MCA construction (heads $(XHf_i(X^s),Hf_i(X^s))$, one label $-x$ per ordinary site, three labels per hole in an overlap fiber), a star on $4b$ fibers with $r\approx s/3$ locator roots and $q\approx s/6$ holes per overlap fiber balances all four heads at $(b+\tfrac12)s$ errors, i.e. first-prime ceiling $\approx(\tfrac14+\tfrac1{8b})n$. At $b=2$ this is the known $5/16$. At $b=8$ it would have been $17/64$, below the current $7/24$. That route is closed for structural (characteristic-zero) base configurations on 16 and 32 fibers. A 32-fiber four-head quotient construction therefore needs a base radius of at least 10 for some head.

**Follow-up.** In characteristic zero, the exclusion of degree-$n/4-1$ pencils for dyadic $n\ge64$ and of the 4-cycle for $n\ge32$ now has a written proof; see the entry "At most three rate-half codewords at radius $n/4+1$ on every dyadic smooth domain in characteristic zero" below. It remains open whether every degree-$n/4$ three-split pencil is an $X^2$-pullback. The finite checks above do not settle the first-prime rate-half MCA threshold or the Paley bound.

Reproduce: [star cube filter](../../../scripts/probes/probe_mu32_star_cube_filter.cpp) · [pencil filter](../../../scripts/probes/probe_mu32_three_split_pencils.cpp) · [4-cycle filter](../../../scripts/probes/probe_mu32_four_cycle_pencils.cpp) · [exact verifier with commands and expected counts](../../../scripts/probes/probe_mu32_split_pencil_verify.py) · [brute-force control](../../../scripts/probes/probe_mu16_split_pencil_bruteforce.py). No Lean formalization yet.

### Exact boundary radius in an unbounded field-size interval

For every evaluation domain in a finite field of size $q$, write $N=\binom n{k+1}$ and suppose $1\le k<n$. If $\lfloor N/(k+1)\rfloor\le\lfloor q/D\rfloor$ and $q\le(D-1)N$, the $1/D$ line-MCA test passes exactly when $(1-\delta)n>k+1$. The first failing Hamming count is $n-k-1$. This follows by combining the detecting-circuit upper bound at $k+2$ agreements with the second-moment lower bound at $k+1$. There is no fixed upper bit-length requirement. Both the real-radius predicate and the exact operational supremum passed Lean on the published source. [Wide field interval](../../../ArkLib/Research/ProximityGap/Frontier/CircuitBudgetRadius.lean)

### The singular Taylor example admits a direct thin-field MCA count

Fix any injective evaluation domain, any received pair, and any degree-at-most-D polynomials q₀,q₁. Count the scalar labels z having an MCA witness on at least A sites whose decoding polynomial P satisfies (X+z)R′=DR for R=P−q₀−zq₁. In characteristic zero or greater than D the count is at most n−A+1+⌊n(n−1)(D+1)/((A−1)(A−2))⌋, for A≥3 and D≥2. Translation by −z reduces the differential equation to the Euler equation, so R is a scalar multiple of (X+z)^D. For a nonzero multiplier, two agreement sites away from −z eliminate that multiplier and constrain z by a nonzero polynomial of degree at most D+1. Their two distinct linear factors are coprime. A zero multiplier costs at most n−A+1 labels because, after fixing one witness, each remaining label needs a unique nonjoint site outside its support.

At n=2³⁰ and the four established radii, the respective caps are 1437633310, 1743989581, 1968032121, and 2137858210, each below the second named prime's budget 2147483648. The bound applies to witnesses on each fixed translated curve for every received pair, including on arbitrary smooth domains. The verified local MCA event bound applies to the full pair when every bad witness satisfies its equation. Proving that arbitrary bad witnesses fall into a controlled collection of curves remains open. [Actual MCA count and two-site incidence proof](../../../ArkLib/Research/ProximityGap/Frontier/ShiftedPowerCurveCount.lean)

### Irreducible quartic eliminated at the last second-prime predecessor

At $n=2^{30}$, $d=2^{26}-1$ and $t=357913943$, a selected family of $2n+1$ rich labels cannot lie on a degree-four-in-$Y$ irreducible factor of the degree-34 interpolant, even after discarding 34 outliers. The entire degree-119 interpolation space bounds its weighted degree by $302954072$. The numerator of the second implicit derivative in the scalar variable bounds the sum of local multiplicities at the received lines by $1412316443$. Its identically-zero case would split the component into four affine lines over algebraic constants, each carrying at most one selected point. On the remaining possibility, intrinsic interpolation with multiplicity 64 has $40640596161682872$ more variables than scalar constraints. The resulting auxiliary of $Y$-degree at most three would furnish at least $2002579700$ roots of a nonzero scalar resultant of degree at most $268435546$. This excludes the primitive $A_4,S_4$ cases along with all other irreducible quartics. Together with the earlier low-degree-factor argument it leaves a cubic-in-$Y$ component as the necessary factor at this predecessor. The argument is written mathematics; the accompanying executable verifies the discrete estimates. [Proof](second-prime-quartic-intrinsic.md) · [Exact arithmetic](../../../scripts/probes/probe_second_prime_intrinsic_quartic.py)

### The binary entropy boundary for exponential-size fields

Suppose $n\to\infty$, $k/n\to\rho\in(0,1)$, and $(\log p)/n\to c>0$, using natural logarithms. Every sequence of arbitrary prime-field evaluation domains obeys these two conclusions for the operational $2^{-128}$ line-MCA test.

* For $c<H(\rho)$ the operational radii converge to $1-\rho$.
* For $c>H(\rho)$ the operational radius is **exactly one eventually**.

Here $H(x)=-x\log x-(1-x)\log(1-x)$. The proof squeezes $n^{-1}\log\binom{n}{k+1}$ between the binary entropy of $(k+1)/n$ and that value minus $n^{-1}\log(n+1)$. On the first side, positive exponential field growth supplies every fixed polynomial field-size lower bound in the capacity theorem, while the binomial supplies the requisite bad shell. On the second side, the detecting-circuit cap already meets the security budget at radius one. The case $c=H(\rho)$ requires finer field-size information and these conclusions leave it open. All five endpoint audits have only the standard axioms. [Entropy bounds and operational phase theorems](../../../ArkLib/Research/ProximityGap/Frontier/PrimeFieldEntropyPhase.lean)

### Exact unrestricted extremum at every unique-decoding endpoint

For all $k,e>0$ and $n=k+2e$, the sharp scalar numerator over arbitrary evaluation domains is now proved in Lean in **both** divisibility cases. It equals $n-e+1$ when $e+1$ divides $n+1$, and $(e+1)\lfloor(n+1)/(e+1)\rfloor$ otherwise. The bound applies to every pair on every finite-field domain. For each prime $p>n$ with $e+1\mid p-1$, one domain and one pair attain the numerator, and the same domain has exact worst-case probability equal to that count divided by $p$. Attaining primes are arbitrarily large. Four unconditional public theorems passed the pinned Lean kernel, the forbidden-token gate and the output gate with only `propext`, `Classical.choice` and `Quot.sound`. The divisible case gains $e$ labels over the previous upper bound. The arbitrary-domain attaining constructions do not establish attainment on a prescribed smooth subgroup. [Complete upper and lower theorem](../../../ArkLib/Research/ProximityGap/Frontier/ApolarEndpointExact.lean) · [Divisible-case proof](apolar-divisible-endpoint.md)

### Intrinsic interpolation excludes the quartic and improves the field-size range

At the second designated prime and rate $1/16$, a written proof gives a first bad count of **at least 677602243**. It counts constraints on the surface containing the witnesses. Local intersection with the reverse second derivative limits the multiplicities of the received lines, and a truncated-jet interpolation on that surface gives the contradiction. The exact safe-count calculation and multiplicity sum passed the pinned Lean kernel. At the final predecessor of the three-core attack, a separate proof excludes **every irreducible factor of value degree four**, including the primitive quartic cases. A noncyclic cubic remains possible. [General finite interpolation and cubic application](second-prime-intrinsic-interpolation.md) · [Quartic exclusion](second-prime-quartic-intrinsic.md) · [Numerical Lean certificate](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeIntrinsicArithmetic.lean)

The same method bounds the numerator by $2N$ at $5N/8$ errors on **every injective domain** over every prime $p>2N$, for all $N\ge2^{30}$ divisible by 16 and dimension $N/16$. Thus a field of size $p\ge2^{129}N$ suffices for 128-bit line MCA security at closed radius $5/8$ for that rate. This is a uniform written theorem. The exact second-prime threshold, the other prize rates, and a matching attack for the general theorem remain separate questions. [Uniform proof](second-prime-intrinsic-interpolation.md)

The polynomial-multiplier version of the jet interpolation bound raises the first-bad lower endpoint to **677728038** by handling every selected scalar directly. The actual derivative-numerator divisibility statement and the earlier degree-seven kernel dimension have now also been kernel-checked. [Polynomial multiplier proof](second-prime-intrinsic-cubic.md) · [Exact arithmetic](../../../scripts/probes/probe_second_prime_intrinsic_cubic.py) · [Implicit derivative divisibility](../../../ArkLib/Research/ProximityGap/Frontier/ImplicitDerivativeBidegree.lean) · [Dimension theorem](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeDegreeSevenDimension.lean)

The projective resultant of the cubic and its reverse second derivative has a universal leading-coefficient factor. Removing its intersection at infinity lowers the degree available for affine singularities. The corresponding integer certificate proves a first-bad lower bound of **678536753**. [Normalized Hessian proof](second-prime-normalized-hessian.md) · [Exact verifier](../../../scripts/probes/probe_second_prime_normalized_hessian.py)

### Three full quintic fibers on a prescribed smooth subgroup

At length 16, a subgroup contains three disjoint fibers of size five of one degree-five rational map exactly in characteristics **3, 17 and 31**. Exhaustive cyclotomic integer arithmetic covers every characteristic through 15,981 Galois orbits. With the omitted site fixed, the three characteristics have respectively two, one and one unordered fiber partitions. Over the prime field of order 17 an explicit received pair has exactly 15 bad scalars at dimension eight and four errors. Direct interpolation on every witness set verified that count, which attains the universal upper bound on this particular smooth subgroup. The calculation classifies the rational construction at length 16. [Proof and exact counts](rate-half-apolar-endpoint.md#three-complete-quintic-fibers-on-the-sixteenth-roots-of-unity) · [Reproducible arithmetic](../../../scripts/probes/probe_mu16_quintic_fibers.py)

### Exact endpoint on every prescribed multiplicative coset when the fiber size divides its length

Let $n=k+2e$ with $k,e>0$ and $e+1$ dividing $n$. For **every** prescribed multiplicative coset $D=b\mu_n$ of size $n$ in a finite field of order $q$, one received pair has bad-scalar set exactly $D$ at $e$ errors. Hence the worst-case probability is $n/q$. Each $(e+1)$-st power fiber through a site stays inside this particular coset. The same quotient pair therefore supplies all $n$ labels, and the unrestricted endpoint theorem caps every pair at $n$. For example, at length $2^{30}$ take $e=2^{28}-1$ and dimension $2^{29}+2$; the result holds on each of the two named subgroups at this dimension. [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/SmoothPowerEndpoint.lean)

## A projective list-to-MCA bound on the same Reed–Solomon code

For every injective domain of size $n$ over $\mathbb F_q$, let $1\le k<t\le n$. A list of $L$ distinct degree-$<k$ polynomials at agreement $t$ gives a single received pair with at least $\lceil L(q+1)/(q+1+(L-1)(k-1))\rceil$ bad folding scalars on the same domain, at the same dimension and Hamming step. A spike realizes evaluation at a site of the domain, the DEEP quotient realizes any external evaluation, and a degree-$k$ monomial realizes evaluation at infinity. A pair of polynomials coincides at most $k-1$ times over these $q+1$ evaluations. Cauchy–Schwarz counts the resulting labels. Gao, Yang, Xu and Kan's Reed–Solomon reduction allows changing a site. [Primary paper, Corollary 2](https://arxiv.org/abs/2607.10572) · [Proof and comparison](same-domain-list-to-mca.md)

With $B=\lfloor q/Q\rfloor$ and $B^2(k-1)<q+1$, MCA error at most $1/Q$ certifies a scalar closed list of at most $B$ at that grid point. At $Q=2^{128}$ this applies for $q\le2^{216}$ and $k\le2^{40}$, including the two originally nominated primes. Earlier off-domain estimates have enough room on those two fields as well. The new theorem also applies to a full-field evaluation domain and supplies a lower count at every list size. The transfer and its budget corollaries passed Lean with only the standard axioms. An independent con-leche replay accepted 26,177 declarations. [Quantitative theorem and tolerance corollaries](../../../ArkLib/Research/ProximityGap/Frontier/SameDomainListMca.lean)

### Generic cubic singularities and parameter descent

At the second designated prime and length $2^{30}$, the rate-sixteenth first bad error count is at least **694616143** by a written proof. Generic first derivatives locate singularities shared by many polynomial sections. Their contributions to the reverse second derivative bound the total multiplicity at the received lines. The integer certificate checks the one-scalar gap in the last resultant comparison. [Proof](second-prime-persistent-singularities.md) · [Exact verifier](../../../scripts/probes/probe_second_prime_persistent_singularities.py)

For every multiple $N$ of 32 with $N\ge2^{30}$ and $p>2N$, the four prize rates have bad-scalar count at most $2N$ at the closed radii $1/4,13/32,17/32,5/8$, respectively. In particular $p\ge2^{129}N$ suffices for 128-bit security. The common quadratic interpolant for the two middle rates passed Lean. The intersection argument for the full table is a written proof. [Four-rate argument](second-prime-intrinsic-interpolation.md) · [Checked interpolation](../../../ArkLib/Research/ProximityGap/Frontier/LinearBudgetQuadraticInterpolation.lean)

Lean checks that a nonzero polynomial relation of coordinate degree below the characteristic forces a differential constant to be algebraic over the coefficient field. The inverse Taylor polynomial has constant coefficients when the next derivative vanishes. A bounded rational expression on an irreducible equation supplies a nonzero resultant annihilator and a height bound. [Height descent](../../../ArkLib/Research/ProximityGap/Frontier/PositiveCharacteristicHeightDescent.lean) · [Inverse Taylor polynomial](../../../ArkLib/Research/ProximityGap/Frontier/InverseTaylorFlat.lean) · [Rational eliminant](../../../ArkLib/Research/ProximityGap/Frontier/BoundedRationalEliminant.lean)

### The second rate-sixteenth threshold and 134217726 field budgets

At the second designated prime, length $2^{30}$ and rate $1/16$, the written proof gives **715827882** as the first bad error count for MCA at $2^{-128}$. The largest good grid count is **715827881**. The good real radii end strictly below $715827882/1073741824$. The same proof works on every injective domain of this length in a prime field with integer budget $2013265923\le B\le2147483648$. The first bad count is $\lfloor B/3\rfloor$ throughout this interval, at every positive interleaving width.

At least $1342177249$ selected points would lie on any cubic factor left by the quartic interpolation. When the two coordinate derivatives have small common intersection length, their degree-40 products impose few enough conditions to construct an auxiliary equation of value degree two. When that length is large, the reverse second derivative bounds the multiplicities at received lines tightly enough for a second construction of such an equation. In both cases the resultant has fewer scalar roots than the construction requires. For lower-degree factors, a noncollinear triple of large affine heads covers all selected points; otherwise their collinearity bounds the number of distinct fresh labels. For the matching attack, three affine heads share a locator on their common core. Their private-site scalars can be separated by choosing one coefficient outside at most $3n^2$ field elements.

Lean verifies the two polar dimension estimates, the budget window arithmetic, the initial degree-four interpolation and the named-prime attack. The strongest **end-to-end Lean bracket** is still $[647627102,715827882]$. The geometric good-side proof and all-domain three-head construction are written mathematics. An executable checker reconstructs the rows and checks the bad-scalar witnesses on four small instances. [Full proof and scope](second-prime-exact-threshold.md) · [Cubic proof](second-prime-terminal-cubic.md) · [Lean arithmetic](../../../ArkLib/Research/ProximityGap/Frontier/TerminalCubicBudget.lean) · [Witness checker](../../../scripts/probes/probe_three_head_budget_window.py)

## Exact MCA probability on the sixteen nonzero residues modulo seventeen

For the rate-half Reed–Solomon code on the prescribed subgroup $\mu_{16}=\mathbb F_{17}^{\times}$ at radius $4/16$, the worst-case MCA probability is exactly $15/17$. The explicit rows $xW(x)/P(x)$ and $-W(x)/P(x)$ have bad scalars $2,\ldots,16$. For $P=X^5+4X^4+14X^3+11X^2+5X+11$, $B=16X^4+2X^3+16X^2+10$, and $W=12X^4+12X^3+3X^2+10X+15$, the fibers $P/B=1,2,3$ on the domain are respectively $\{10,11,12,14,16\}$, $\{3,5,9,13,15\}$ and $\{2,4,6,7,8\}$. The kernel checks the fiber and Bézout identities, the shared row certificate $P\mid WB-(X^{16}-1)$ and the resulting literal bad events. The apolar upper bound gives equality for the worst-case probability. Both public conclusions use only the standard Lean axioms. [Formal proof](../../../ArkLib/Research/ProximityGap/Frontier/SmoothQuinticSeventeen.lean)

### A minimum degree for every component of a full production fiber correspondence

Let $F$ be an odd-degree rational pencil with three full multiplicative-subgroup fibers at $d=2^{28}-1$ or $2^{28}+1$ on either named field. Every irreducible off-diagonal component of $F(x)=F(y)$ must have degree at least **9,085,508 in each coordinate**. Thus every nontrivial right factor has degree at least 9,085,509 and every proper outer factor has degree at most 29. In the four-cycle case $d=2^{28}$, at least two adjacent vertices obey the same nontoric bound, with at most one possible degree-one reflection graph on each. Each degree-$r$ correspondence receives at least $(d+2t)r$ protected pairs from two complete fibers and $t\ge d/2$ protected third-fiber sites. The proof applies Corvaja–Zannier's two-function bound with integer parameters 8 and 2 to the normalized image under $(x,y)\mapsto(x^n,y^n)$. Large indecomposable maps remain possible. [Full proof](production-fiber-correspondence.md) · [Integer certificate](../../../scripts/probes/probe_production_ratio_lifting.py)

These restrictions also exclude solvable geometric monodromy for both odd-degree pencils and for the two nonsymmetric four-cycle vertex maps. A decomposable degree-$2^{28}+1$ pencil must have an inner map of prime degree 15,790,321 with alternating or symmetric geometric monodromy. [Group argument](production-fiber-correspondence.md#solvable-monodromy-is-excluded)

### Simultaneous ratio-lifting counterexamples at the named production primes

At $n=2^{30}$ and $h=n/4$, disjoint supports of exact degree $h-1$ or $h+1$ can have constant vanisher ratio on the entire subgroup $\mu_{262144}$ in either named field while the ratio takes distinct values at the same complex roots. With reduced degree at most $267,185,456$, a collision exists on any five million antipode-closed test sites containing three of each exponent parity. The proof combines projective evaluation counting, a finite-field polynomial estimate for forbidden intersections, and the characteristic-zero parity constraint. A full odd-degree pencil would also require at least $d+2$ translated color mismatches across its three fibers at every nonidentity shift. Explicit trace colorings satisfy all these shift inequalities simultaneously. The existence of a full prescribed $d$-site third fiber remains open. [Proof, including the complex parity argument](production-ratio-lifting.md) · [Integer checks and finite examples](../../../scripts/probes/probe_production_ratio_lifting.py)

## 2026-11-21 · Exact half-rate list threshold at length 32 and budget three

On every order-32 subgroup in characteristic greater than $2^{128}$ the dimension-16 RS code has worst-case closed-ball list size exactly **three at nine errors**, and a ball with four distinct codewords at ten errors. Both hold at every positive interleaving width. Thus at the 130-bit prime $1020847100762898806271677231708359360513$, and throughout the eligible field window with budget three, the last good integer count is **9**, the first bad count **10** and the operational supremum **5/16**. A cyclotomic norm estimate lifts all relevant vanisher-ratio equalities to characteristic zero, where the degree-seven pencil and four-cycle censuses apply. The largest certified base-two exponent for the odd part of the needed norms is $130246/1024<128$. The same method excludes three full nonic rational fibers on the order-32 subgroup at both named primes. The list result is a written proof with exact integer certificates. The order-16 rational construction over the field of order 17 has a separate kernel-checked proof with 37,877 declarations independently replayed. [Length-32 proof](mu32-list-threshold-large-characteristic.md) · [Exact norm certificate](../../../scripts/probes/probe_mu32_ratio_norm.py) · [Length-16 Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/SmoothQuinticSeventeen.lean)

### A uniform sharp three-head interval on arbitrary domains

For every $16\mid n$, $n\ge2^{30}$, field of characteristic $p>3n^2$, arbitrary injective evaluation domain, and $2\le k\le n/16$, put $e_{\min}=\lfloor2(n-k)/3\rfloor+1$ and $e_{\max}=n-\lfloor n/3\rfloor+1$. The written proof gives the **exact** worst-case two-row MCA numerator $3(e+1)$ for every $e_{\min}\le e\le e_{\max}$. The first failing count is $\lfloor B/3\rfloor$ for each integer budget $3e_{\min}\le B\le3(e_{\max}+1)+2$. At rate $1/16$ this covers **$15n/8+3$ through $2n+8+(n\bmod3)$**. The fixed total-degree-34 first interpolant has at least 45 surplus coefficients even at $\lfloor n/3\rfloor-1$ agreements. The quartic and two polar branches of the cubic then admit uniform strict dimension estimates with scalar degree 400 million. A common locator and three affine heads attain the bound on every domain. The exact certificate checks affine inequalities over the whole length range; the geometric proof is written, not an end-to-end Lean theorem. [Uniform theorem and proof](uniform-three-head-threshold.md) · [Exact arithmetic](../../../scripts/probes/probe_uniform_three_head_threshold.py)

### A uniform rate-sixteenth plateau at five eighths

Let $n=16k\ge2^{30}$, take any injective evaluation domain, and suppose the characteristic exceeds $3n^2$. For every integer budget from $20k+1+\lfloor(10k-1)/3\rfloor$ through $30k+2$, the written proof gives first bad count $10k$. At production length this is **1565873494 through 2013265922**, with good real radii precisely below $5/8$. The next budget begins the previously described $\lfloor B/3\rfloor$ interval. At $10k-1$ errors, the determinant of three noncollinear heads forces at least two missing core incidences. This bounds their total occupancy. At $10k$ errors, three quadratic pairs share a locator at $k-3$ sites and agree pairwise at three further sites. Their normalized evaluation functionals lie on three distinct affine lines. Choosing one scalar outside the forbidden pair collisions gives $30k+3$ actual bad scalars. The checker reconstructs the received rows and verifies all 93, 123 and 243 witnesses at lengths 48, 64 and 128. [Plateau proof](rate-sixteenth-three-head-plateau.md) · [Witness and arithmetic checks](../../../scripts/probes/probe_three_head_plateau.py)

Lean now verifies that the nonzero polynomial determinant bounds the excess core incidences over the actual three-core union. The resulting cover theorem takes a family of MCA-bad witnesses, its three determined secants and the explicit size inequality, and covers the whole family by the three lines. Lean also verifies divisibility by the specialized Jacobian power and the injective-column dimension argument for bounded polynomial multipliers. The local branch-valuation bounds and the colength estimate over the finite cubic algebra remain to be fully assembled in Lean. [Three-head geometry](../../../ArkLib/Research/ProximityGap/Frontier/ThreeHeadDeterminantCover.lean) · [Polynomial Jacobian columns](../../../ArkLib/Research/ProximityGap/Frontier/PolynomialSectionJacobian.lean)

### Exact rate-eighth list threshold at length 32 and budget three

Four distinct degree-below-four codewords on $\mu_{32}$ can each agree with one center on 12 sites. Thirteen agreements each are impossible even on an arbitrary 32-site domain, since the six cubic pair differences supply at most 18 extra agreements. The construction verifies sixteen specified pair coincidences in $\mathbb Z[z]/(z^{16}+1)$ and allocates the other sixteen sites to the four words. It applies in every field with an element of order 32 and to every positive interleaving width. At the concrete 130-bit budget-three prime, the first bad counts are now 10 at rate one half, 20 at rate one eighth, and 23 at rate one sixteenth. [Construction and proof](mu32-list-threshold-large-characteristic.md#dimension-four-at-the-same-length) · [Integral arithmetic](../../../scripts/probes/probe_mu32_four_cubics.py)

### Scalar Hessian, finite cubic algebra and Laurent-branch proofs in Lean

For a primitive irreducible scalar-value equation of value degree 2, 3, or 4 and scalar height $m$, divisibility by the actual scalar Hessian gives **at most one distinct scalar** with a value in the fixed coordinate field if the characteristic exceeds $8m+4$ and the value degree. Lean constructs the characteristic-$p$ derivation on the function field, proves every geometric root affine in the scalar, and specializes the same affine function at all rational points. This handles the zero-Hessian alternative in both terminal eliminations. [Reverse Hessian theorem](../../../ArkLib/Research/ProximityGap/Frontier/ReverseHessianAffineSection.lean) · [Site specialization](../../../ArkLib/Research/ProximityGap/Frontier/AlgebraicSectionSpecialization.lean)

For the other cubic case Lean checks the monic binary chart over a finite coordinate quotient, the homogeneous column presentation, and the bound on the dimension of the quotient by products of the two partial derivatives in terms of the local first-polar lengths. Lean identifies the codimension of the bounded polynomial window with the dimension of this actual quotient and gives bounded representatives and homogeneous multipliers. [Polynomial window theorem](../../../ArkLib/Research/ProximityGap/Frontier/RawJacobianWindow.lean)

On a tame Laurent expansion $X=\alpha+t^e$, Lean also proves the coefficient formula and the product rule for differentiation holding $X$ fixed. It verifies the improved order bound for the second derivative at a tangent branch, and proves that at a fixed received line of contact order $s$ the cleared second implicit derivative vanishes to order at least $3j+s$ when the value partial vanishes to order $j$. The comparison between the full curve intersection and the sum of these local quantities is still required for end-to-end verification. [Binary column presentation](../../../ArkLib/Research/ProximityGap/Frontier/MonicRawPolynomialQuotient.lean) · [Finite algebra](../../../ArkLib/Research/ProximityGap/Frontier/JacobianPowerFiniteAlgebra.lean) · [Laurent calculation](../../../ArkLib/Research/ProximityGap/Frontier/TameBranchDerivative.lean)

For the constructive side, distinct normalized two-coordinate evaluation functionals give distinct scalars for a common choice of received rows when their number of unordered pairs is at most the field size. Lean verifies the resulting lower bound for the literal MCA event, including joint nonagreement on each witnessing support. [Witness assembly](../../../ArkLib/Research/ProximityGap/Frontier/LinearPencilFreshLabels.lean)

Lean also identifies the local polar colength with the sum of the branch orders given a finite-defect branch inclusion. For the proper quartic intersection, the padded Sylvester determinant proves the product-of-orders lower bound at each translated site and sums those lower bounds over distinct sites. [Polar colength](../../../ArkLib/Research/ProximityGap/Frontier/FiniteNormalizationColength.lean) · [Local determinant](../../../ArkLib/Research/ProximityGap/Frontier/SylvesterLocalMultiplicity.lean)

### Exact two-head error curves at three sponsor rates

For all $16\mid n$, $n\ge2^{30}$, $n/16\le k\le n/4$, finite fields of characteristic greater than $2n$, and all injective evaluation domains, the exact numerator is $2(e+1)$ from $E=\lceil(n-k)/2\rceil$ through $U=n-\lfloor(n+3(k-1)+4)/3\rfloor-1$. The first failing count is $\lfloor B/2\rfloor$ for every integer budget $2E\le B\le2(U+1)+1$. At production length the upper budget endpoints are **894784855, 1163220311, and 1297438039** for rates $1/4,1/8,1/16$. The proof uses a possibly large scalar-degree, value-quadratic first interpolant and an independent degree-16, value-quartic double interpolant. Noncommon factors are bounded by a nonzero scalar resultant, and the common factors have both value degree at most two and scalar degree at most sixteen. Two large heads must account for every alleged violation, giving cores so large that they cover every witness. This extends the previously reported rate-eighth interval through one half by 44,739,242 errors and the earlier rate-sixteenth upper budget endpoint 1295252617 by 2185422 budgets. The proof is written, with a uniform exact-arithmetic certificate. [Proof](three-rates-two-head-window.md) · [Arithmetic](../../../scripts/probes/probe_three_rates_two_head_window.py)

Lean now proves this threshold for every smooth 32-site evaluation embedding, including arbitrary nonzero coset representatives and coordinate orderings. The cubic scale factors simplify to $s=z+z^3+z^4-z^8-z^9-z^{11}$ and $z^4s$. The integral identities reduce to the single equation $z^{16}=-1$. The real-radius theorem proves that the closed interleaved list has size at most three exactly when $\delta<5/8$. At a 128-bit integer budget of three, the canonical `GrandListResolution` verifies the safe grid index 19 and the first unsafe index 20 for every positive width. Seven exported conclusions passed the independent con-leche checker with 27,841 declarations. [Lean proof and prize resolution](../../../ArkLib/Research/ProximityGap/Frontier/Mu32CubicList.lean)

### Syndrome-flat profiles and the exceptional characteristic of the smooth octagon

For every linear code the dimensions and inclusions of intersections of its parity-check column spans determine the complete distribution of list sizes at each radius and interleaving width. A binomial inversion counts errors and a finite-flat recursion counts centers. For Reed–Solomon codes, Vandermonde locator normals give the required ranks directly from the prescribed domain. This is practical at small redundancy. On cyclic cosets the resulting syndrome construction gives an exact first-failure table for every length at redundancy three. At any even minimum distance $2e$ with $e\mid n$, the largest list at $e$ errors equals $n/e$.

At length eight and rate one half, eight words at three errors would force eight triples on eight sites with one missing partner per site. A functional on binary cubics reduces their labels to common-sum or common-product triples. Counting through each site forces all eight labels into one fiber of tripling. This rules out eight except in characteristic three, where the eight affine lines of $\mathbb F_9$ avoiding zero attain it. The common-product construction attains seven in the other admissible characteristics. On smooth domains the corresponding first bad counts for budgets from zero through $q$ appear in the proof. Lean verifies the abelian-group incidence argument. The rank probe independently checks tiny histograms, the characteristic-three incidence, and the Goldilocks octagon at widths one and two. Above characteristic $400^4$, the three-error spectrum is $\{0,1,2,3,4,5,7\}$, with exactly eight maximizing syndrome lines. [Proof and scope](syndrome-flat-list-profile.md) · [Executable calculation](../../../scripts/probes/probe_syndrome_flat_list.py)

### Exact quarter-rate list cutoff completes the four-rate list table on 32 sites

For every field of characteristic zero or characteristic above $2^{118}$ with a smooth order-32 domain, four distinct degree-below-eight words first fit one closed Hamming ball at **16 errors**. Fifteen errors would force six pair differences to have total root deficit at most two. A census over 454 orbits of five protected sites excludes the degree-five and degree-seven full fibers and forces antipodal root sets in every surviving degree-six case. The last overlap pattern would give two double roots among the six distinct roots of one degree-seven difference. Four explicit degree-seven words at sixteen errors specialize in every field admitting the domain. The result holds at every positive interleaving width. At the prime $(3\cdot2^{48}+69)2^{80}+1$ and budget three, the first failing radii for rates $1/2,1/4,1/8,1/16$ are **10, 16, 20, 23** of 32. The quarter-rate upper bound has a written proof and reproducible exhaustive check. [Proof, four-rate table and verifiers](mu32-quarter-list-threshold.md)

### Second-prime cubic exclusion with two ordinary polars

A second written proof excludes the terminal cubic using two ordinary first polars and the raw Hessian. The key change is to allow the auxiliary polynomial all 171 value slots below the weight limit and subtract the entire space of multiples of the cubic. With $R$ the sum of received multiplicities, the ordinary polar gcd gives $3R\le2n+16W-35d+532$. The jet surplus stays above $7.11\cdot10^{17}$ across the full cubic weight range. The auxiliary's scalar resultant has degree at most 1200005780 against at least 1342177249 selected labels. This argument removes the Jacobian-power interpolation and sharp singular-branch estimate from the written path to the exact second-prime threshold. Lean checks the unrestricted slot inequality, the uniform production dimension surplus, and local finite and reciprocal-chart derivative estimates. The global polar and jet implications from arbitrary received rows remain to be assembled. [Written reduction](second-prime-unrestricted-jets.md) · [Kernel-checked budget](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeUnrestrictedJetBudget.lean) · [Local Laurent calculation](../../../ArkLib/Research/ProximityGap/Frontier/TameBranchPolarOrders.lean) · [Tame conjugate separation](../../../ArkLib/Research/ProximityGap/Frontier/TameConjugateSeparation.lean)

For the proper quartic, Lean bounds the sum of the canonical received-site orders by **1412316443** from the actual field, domain, rows, weight and irreducible equation. It also checks a literal splitting of a monic cubic after a sixth-power substitution over separably closed coefficients in characteristic different from two and three, and the local finite-algebra polar comparison. [Canonical quartic bound](../../../ArkLib/Research/ProximityGap/Frontier/CanonicalQuarticSiteOrder.lean) · [Cubic splitting](../../../ArkLib/Research/ProximityGap/Frontier/TameCubicPowerSeries.lean) · [Local polar comparison](../../../ArkLib/Research/ProximityGap/Frontier/CompletedFirstPolar.lean)

Lean proves that on a branch of a bivariate equation, the actual scalar Hessian lies in the square of the ideal generated by the two coordinate partials. This holds over a differential ring and supplies the finite-ordinate baseline in the ordinary-polar proof. [Branch ideal](../../../ArkLib/Research/ProximityGap/Frontier/BranchHessianIdeal.lean)

### An exact three-head budget interval at the one-eighth sponsor rate

For every $16\mid n$, $n\ge2^{30}$, arbitrary injective evaluation domain and finite field of characteristic $p>3n^2$, put $k=n/8$, $d=k-1$, $E=\lfloor7n/12\rfloor+1$ and $U=n-\lfloor(n+5d+21)/4\rfloor-1$. The exact worst-case numerator is $3(e+1)$ for every $E\le e\le U$. At production length this yields exact first failure $\lfloor B/3\rfloor$ for every budget **1879048194 through 1912602614** and a first-failure lower bound **637534204** for the second named prime. The auxiliary polynomials use every value degree allowed by their weight. Explicitly subtracting all multiples of the factor changes the weight-space gain from $b v$ to at least $(vW-W^2/2)/d$ at weight $v$. This applies both to received-line jets and to powers of the Jacobian ideal. It rules out sufficiently many rich sections on every nonlinear factor of value degree two through six. A degree-74 double interpolant, a degree-27 triple interpolant, and the determinant and union bounds on three through six affine heads then give the count. The proof is written and all stated finite inequalities have an exact certificate. [Proof](rate-eighth-three-head-window.md) · [Uniform arithmetic](../../../scripts/probes/probe_rate_eighth_three_head_window.py)

### The named quarter-rate ceiling is optimal for three polynomial heads on 32 quotient fibers

At the first named prime and $n=2^{30}$, the known **480946859**-error attack is optimal for arbitrary received rows whose bad labels are represented by three heads $(A,B)+(U,V)f_i(X^{n/32})$ of nonconstant projective direction. Multiple fresh matches per label are allowed. A count of fresh incidences and joint cores forces every optimum to have three degree-six pair differences after removing common zeros, each pulled back from the sixteenth roots. The strengthened septic sieve has no candidate on even six protected sites. An integral cubic triple attains the bound with $n+2$ actual bad labels. The general first-prime quarter-rate upper endpoint was already proved in Lean. The earlier summary used the weaker $23/48$ bound. The written two-head argument puts its unrestricted first failing count in **[447392428, 480946859]**. Separately, in characteristic zero on every dyadic domain of order $N\ge16$, the only possible degree of three disjoint full fibers above $3N/16$ is $N/4$, and both degrees occur. [Proof and verifiers](quarter-three-heads-32-fibers.md)

### Degree-dropping power fibers and the 263-label quadratic bound

At rate $1/16$, length $2^{30}$ and the second named prime, every irreducible quadratic divisor of the terminal interpolant carries at most **263** selected bad scalars. This sharpens the checked 330 bound. In a fiber $H_t=W^k$ of generic coordinate degree $r$, the pairs $(Wu,-kW'u)$ lie in the padded Sylvester kernel for all $u$ of degree less than $r-\lfloor r/k\rfloor$. For a constant or zero fiber, use $(u,0)$. Thus the bound includes all fibers whose coordinate degree drops. If $H$ has nonzero derivative resultant and $h$ is its parameter degree, a nonempty set of square fibers has size strictly below $4h$, and a nonempty set of cube fibers has size strictly below $3h$. For the terminal discriminant the parameter degree is at most 66. A scalar where its square factor specializes identically to zero is charged to the degree of that factor. An independent con-leche replay accepted 29,177 declarations for the general bounds, the production cap and the cubic-or-quartic alternative. The remaining alternatives at the named predecessor require 1431655733 cubic or 2147483615 quartic sections. [Power fibers](../../../ArkLib/Research/ProximityGap/Frontier/PaddedPowerSpecialization.lean) · [Production population bound](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeQuadraticFactor.lean)

### Native linear-factor exclusion at the terminal second-prime predecessor

The field-extension routine and the finite secant count now compose on actual MCA witnesses. Any irreducible value-linear divisor carrying 185 selected sections is a single secant determined over the base field. At the second named prime, an over-budget sample of 2147483649 labels would therefore produce an irreducible factor carrying at least 4129 quadratic, 1431655733 cubic, or 2147483615 quartic sections. The formal proof shows that ruling out these three populations implies the operational supremum $715827882/1073741824$. The three nonlinear population bounds still rely on written proofs. The locked build passed, and an independent con-leche replay accepted 30,971 declarations across seven exported results. [Quantified reduction](second-prime-exact-threshold.md#the-three-remaining-nonlinear-population-bounds) · [Lean endpoints](../../../ArkLib/Research/ProximityGap/Frontier/TerminalFactorCoverage.lean)

## 2026-11-21 · At most three rate-half codewords at radius $n/4+1$ on every dyadic smooth domain in characteristic zero

**Theorem (written proof; characteristic zero only).** Let $n=2^k\ge32$ and let $F$ have characteristic zero and contain $\mu_n$. Every Hamming ball of radius $n/4+1$ contains at most **three** codewords of the rate-half Reed–Solomon code on $\mu_n$. Three is attained by the geometric-sum center. The statement includes $n=2^{30}$. For $n\ge64$ the proof uses no computation; $n=32$ uses the census in the entry on the 32nd roots of unity above. [Full proof](dyadic-radius-successor-list-three.md)

**This is not a statement about the prize prime fields.** Characteristic zero enters through the multiplicative independence of the $n/4$ numbers $1-\zeta^r$ ($r$ odd, $r<n/2$). Modulo $p$ their relation lattice has index at most $p-1$, so by Minkowski it has nonzero vectors with entries of size about $p^{4/n}$, which is below 2 at $n=2^{30}$, $p\approx2^{160}$. The argument uses one ratio equality at a time and therefore cannot be reduced modulo a production prime. For fixed $n$ it holds for all primes outside a finite, non-explicit set.

**Method.** A three-split pencil is three monic, pairwise coprime, linearly dependent polynomials of degree $m$ with all roots in $\mu_n$; equivalently a degree-$m$ rational function with three full fibers in $\mu_n$.

1. *Unit lattice.* If $L_\alpha/L_\gamma$ is constant on $\beta\subseteq\mu_n$, write each $x-s$ in the free group on the classes $1-\zeta^{\pm i}$, $i$ odd. Subtracting the coordinates $i$ and $i+n/2$ leaves, for $f^-(y)=(\mathbf1_\alpha-\mathbf1_\gamma)(y)-(\mathbf1_\alpha-\mathbf1_\gamma)(y+n/2)$, the equation $f^-(x+i)+f^-(x-i)=c_i$ for all $x\in\beta$ and odd $i$. On $\mu_{16}$ the full lattice condition has exactly the true pencils as solutions (7 in degree 3, 23 in degree 4, by brute force).
2. *Parity lemma.* If $\beta$ has three points in one parity class, then $f^-$ vanishes on the other class, and $\alpha,\gamma$ are antipodally symmetric there. The Fourier step is kernel-checked: `ProximityGap.DyadicParity.dyadic_eq_zero_of_three_centers` in [DyadicParityLemma.lean](../../../ArkLib/Research/ProximityGap/Frontier/DyadicParityLemma.lean) proves that an antiperiodic function on $\mathbb Z/2^{e+1}$ whose symmetrisations about three distinct centres coincide is zero, with only `propext`, `Classical.choice`, `Quot.sound`. The cosine coefficients $2|\hat F(\xi)|\cos(2\pi\xi x/n+\theta_\xi)$ would have to agree at three distinct arguments for each odd $\xi$. Checked on every verified pencil of degree 3, 4, 6, 8 on $\mu_{32}$ (1756 instances, no failure).
3. *Theorem A.* For odd $m\ge5$ with $3(m-2)>n/2$ there is **no** three-split pencil of degree $m$ on $\mu_n$ in characteristic zero. Odd root sets cannot be symmetric, so each sits in one parity class up to two points; a parity count forces all three into the same class, which is too small.
4. *4-cycle.* The only overlap pattern of four close codewords without a triangle is excluded for $n\ge32$ by the parity lemma and a case analysis on which class holds the four overlap sites.

**Relation to "Three degree-$(h+1)$ rational fibers on the smooth domain" above.** That entry leaves open three full fibers of an unrestricted degree-$(h+1)$ pencil on $\mu_{4h}$. Theorem A with $m=h+1$ (odd, and $3(h-1)>2h$) shows there are none in characteristic zero for every dyadic $h\ge4$. This agrees with the length-16 classification (characteristics 3, 17 and 31 only) and with the census: no degree-5 pencil on $\mu_{16}$, none of degree 5, 7, 9 or 10 on $\mu_{32}$. It says nothing at the named primes.

**Census of three-split pencils on $\mu_{32}$**, verified survivors by degree 2 through 10, with the first root set normalized by rotation and reflection: 2401, 101, 449, 0, 7, 0, 23, 0, 0. Survivors that are not invariant under $x\mapsto-x$ occur only in degrees 2, 3, 4 (2296, 101, 164). The degree-6 and degree-8 lists are exactly the $X\mapsto X^2$ pullbacks of the 7 and 23 on $\mu_{16}$. Degrees 9 and 10 have no candidates even before exact verification.

**What a prime-field version would need.** All $n/4-1$ equalities $L_A(x)/L_C(x)=\text{const}$ must be used jointly, for example through coefficient or power-sum identities with small integer coefficients, to which the existing cyclotomic-norm lifts at $p\ge2^{128}$ apply. The pencil relation is linear in the three coefficient vectors but carries an unknown field scalar $\lambda$; that is the present obstruction to such a lift.

Background on linear relations among roots of unity of prime-power order (all generated by antipodal pairs when the order is a power of two): [Lam and Leung, arXiv:math/9511209](https://arxiv.org/abs/math/9511209), local copy `research/lam-leung-vanishing-sums-9511209.pdf`. The multiplicative independence used here is the separate classical statement in Washington's book.

Reproduce from `scripts/probes`: `python3 -O probe_dyadic_pencil_parity_lemma.py lattice`, `... lemma 32 FILE`, `... regulator`. Census commands are in [the verifier](../../../scripts/probes/probe_mu32_split_pencil_verify.py). Lean covers the parity lemma only; the unit-lattice input, Theorem A and the 4-cycle analysis are written proofs.

## 2026-11-21 · Exact budget-three rate-half list threshold at length 32 over a 130-bit prime field

**Result (prime field, computer-assisted, no Lean).** Let $p=(3\cdot2^{48}+69)2^{80}+1=1020847100762898806271677231708359360513$, whose $2^{-128}$ list budget is $\lfloor p/2^{128}\rfloor=3$. For the rate-half Reed–Solomon code on $\mu_{32}\subset\mathbb F_p$, every Hamming ball of radius **9** contains at most three codewords, and an explicit ball of radius **10** contains four. So the last good error count is 9, the first bad one is 10, and the good real radii are exactly $\delta<10/32$. The scalar-to-interleaved projection for budgets with $\binom{B+1}{2}<q$ (entry "Scalar list budgets and a rate-half exact slice") carries this to every positive interleaving width. This extends the earlier length-16 budget-three threshold at the same prime. It is a fixed-length instance at length 32, not a production-length statement.

**Why the characteristic-zero proof was not enough, and what replaced it.** The dyadic theorem above this entry is about characteristic zero. Its lift to a prime needs that prime to exceed a norm of size about $2^{262}$ already at length 32, and at production length a single-ideal divisibility can never suffice: one would need vanishing at about $n/4$ conjugate roots. So this entry is a direct exhaustive search modulo $p$. The overlap-pattern reduction (triangle gives a degree-7 three-split pencil; 4-cycle gives $L_A/L_C$ constant on a 7-set $Q_0$) is characteristic-free.

**Search.** The 2-Sylow subgroup of $\mathbb F_p^\times$ has order $2^{80}$. Let $\ell(x)\in\mathbb Z/2^{80}$ be the discrete logarithm of $x^{(p-1)/2^{80}}$. It is additive, so $L_A(x)/L_C(x)$ constant on $T$ implies $\sum_{a\in A}d_j(a)=\sum_{c\in C}d_j(c)$ with $d_j(r)=\ell(t_j-r)-\ell(t_0-r)$, for every $t_j\in T$. This turns the search into sorting sums of 80-bit integers. A table self-test confirms additivity and exactness on 200 random products.

* Degree-7 pencils: for all 52819 normalized 7-sets $T$ and all pairs of disjoint 7-subsets of the complement, **no** pair passes. Even the one-role condition has no solution, so there is no three-split pencil of degree 7 on $\mu_{32}$ over $\mathbb F_p$.
* 4-cycle: for all 52819 normalized $Q_0$ and all pairs of disjoint 8-subsets, exactly **33** pairs pass the fingerprints, all 33 hold exactly in $\mathbb F_p$, and in all 33 both sets are invariant under $x\mapsto-x$. They are the same 33 as in the characteristic-zero census. As there, $Q_1\cup\{s_{12}\}$ and $Q_1\cup\{s_{01}\}$ would both be antipodally symmetric with $|Q_1|=7$, forcing $s_{12}=s_{01}$.
* Radius 10: the octagon lift with $s=4$ (heads $V(X)f_i(X^4)$, $V$ vanishing at one point over each of the exponents 2, 3, 5) gives four distinct polynomials of degree at most 15 with error counts $8,10,10,10$ against one word, checked by direct evaluation modulo $p$.

At length 16 the same program returns 7, 23 and 37, the characteristic-zero counts. Normalization uses rotation and inversion, which preserve constancy of a ratio of equal-degree vanishers.

Reproduce (from `scripts/probes`, about 20 minutes on 10 cores):
`python3 probe_mu32_modp_fingerprint_table.py 1020847100762898806271677231708359360513 32 tab.txt`; `c++ -O3 -std=c++17 probe_mu32_modp_ratio_search.cpp -o modp`; `./modp tab.txt 7 7 10` (expect `hits=0`); `./modp tab.txt 7 8 10 > cyc.txt` (expect `hits=33`); `python3 probe_mu32_modp_ratio_verify.py 1020847100762898806271677231708359360513 32 cycle cyc.txt` (33 exact, all symmetric); `python3 probe_mu32_radius_ten_four_list.py 1020847100762898806271677231708359360513` (error counts `[8, 10, 10, 10]`, four distinct codewords).

**Scope.** One prime, length 32, rate one half, list budget three. The method is exhaustive in the length and does not scale to length 64. The production-length list and MCA thresholds at the named primes and the Paley bound remain open.

### First-prime half rate one error beyond the unique-decoding boundary

At length $n=2^{30}$ and rate one half, every injective domain and every positive interleaving width has list size at most four through **286331153 errors**. If four distinct polynomial heads each have at least 787410671 joint agreements, every selected bad-scalar decoder in that range is on one of them. The proof rules out five agreement sets using their integer incidence multiplicities. At 268435457 errors four such determined heads bound the entire bad-scalar count by $n+9$. A pairwise core overlap cap of $k-2$ reduces this to $n+3$. Lean also shows that the current weighted Johnson exception formula exceeds the first-prime budget for every admissible choice of its parameters.

A written refinement shows that an over-budget four-head family here would have primitive direction of degree exactly one, exactly one uncovered position and all four core sizes equal to 805306366. The remaining three multiplicity profiles pass every individual integer overlap bound and force a nonconstant polynomial cross-ratio of degree at most two. Excluding or realizing them on the actual subgroup and bounding families without four moderately rich heads remain open. The certified first-prime half-rate MCA interval stays $[268435457,313174699]$ in first-failure error counts. [Proof and obstruction](first-prime-quarter-successor.md) · [Lean source](../../../ArkLib/Research/ProximityGap/Frontier/FirstPrimeQuarterSuccessor.lean) · [Allocation check](../../../scripts/probes/probe_quarter_successor_four_heads.py)

### The ordinary polar gcd misses at most 201 orders

For the terminal cubic, let $J=W-d$ and let $g$ be the coordinate degree of the actual generic gcd of the two ordinary polar resultants. Lean proves $2J\le g+201$ from the polar degree and height bounds and the section square divisibilities. The proof takes out the primitive integral gcd, bounds the degree of the residual determinant and sums the rank losses at the selected scalar labels. Lean also proves the needed square divisibility for a polynomial section itself. The previous written proof allowed a defect of 266. The global comparison with the Hessian and the assembly of all component estimates still have to be checked end to end. [Residual determinant argument](second-prime-unrestricted-jets.md#a-residual-determinant-for-the-ordinary-polar-bound) · [Native gcd theorem](../../../ArkLib/Research/ProximityGap/Frontier/OrdinaryPolarGcdBudget.lean)

Lean now constructs one nonzero auxiliary of value degree at most three that vanishes on every sufficiently rich section of the proper quartic, using the original domain and received rows. The proof constructs polynomial jet multipliers at all sites, accounts for their kernel, and specializes the resulting polynomial on every selected graph. Separately, a homogeneous Euler identity gives the raw cubic Hessian bound at all projective sheets with an explicit charge of four times the pole order. The actual cubic splits into three projective sheets after the sixth-power substitution over separably closed constants. [Quartic auxiliary](../../../ArkLib/Research/ProximityGap/Frontier/QuarticIntrinsicAuxiliary.lean) · [Projective sheets](../../../ArkLib/Research/ProximityGap/Frontier/ProjectiveCubicLocalOrder.lean) · [Homogeneous proof](second-prime-unrestricted-jets.md#one-homogeneous-hessian-estimate-at-finite-values-and-poles)

At the second prime, explicit polynomial heads now give Lean-checked upper bounds of **429496731, 603979777 and 704643073** errors for the first failing counts at rates one half, one quarter and one eighth. These are bounds on the original mutual correlated agreement statistic. [Construction](many-head-locator-attack.md) · [Named ceilings](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeManyHeadCeilings.lean)

### All-but-one exceptional sites improve three second-prime error ceilings

For $2\le m\le k$, $t=n-e$, $t-1\ge k$, and $m(t-k)\le n-k$, $m$ locator polynomials give $m(e+1)$ distinct literal MCA-bad scalars over every finite field of size $>m^2n^2$. Head $i$ omits just $a_i$ from a common block of $k$ roots. On an ordinary site $x$, owner coefficient $c$ and foreign head $a_i$ give normalized label components $-x$ and $-((a_i+c)x-a_i c)$; these recover both the site and the foreign head. On the second prime the resulting upper error counts are **429496730** at rate $1/2$, **603979776** at $1/4$, and **704643072** at $1/8$, each one earlier than the affine-head bound. Three small-field examples independently verify all bad labels by evaluating folded received words and interpolating the second row. The earlier affine-head bounds at one higher error count are kernel-verified in `ManyHeadLocatorMass.mass` and the three `SecondPrimeManyHeadCeilings` wrappers using only standard axioms. [Seam construction](many-head-seam-attack.md) · [Witness checks](../../../scripts/probes/probe_many_head_seam_attack.py)

### A proper quartic carries at most 268,435,546 rich scalar labels at the final predecessor

Lean proves the full proper-intersection branch at $n=2^{30}$, $d=2^{26}-1$ and $t=357913943$. The input is a trivariate polynomial $F$ of scalar/value total degree at most 34, with value degree four and coordinate/value weight at most 302954072. Over $k(Z)[X]$ its coefficients in the value variable must be primitive. Over $k(Z)(X)$ it must be irreducible and must fail to divide its actual scalar Hessian. On any $n$ distinct coordinates with any two received rows, **at most 268435546 different scalars** can select a degree-at-most-$d$ polynomial lying on $F$ and agreeing with the received combination on at least $t$ sites. This gives a strict contradiction for a quartic carrying the $2n+1-34$ labels forced by a putative all-quartic factorization.

The proof uses the established bound $R=\sum r_x\le1412316443$ for the actual received-site multiplicities. At multiplicity $\mu=64$, the truncated plane jet has $2080$ monomials. Multiplication by $F$ on the monomials of degree below $64-r_x$ has a triangular minor whose determinant is a power of the first nonzero coefficient of $F$ at the site. Give each independent column its own scalar-polynomial multiplier of degree at most $2^{26}-34$. The resulting identities hold at every scalar, including scalars where that minor specializes to zero. The original auxiliary window has **6121893077231948920 coefficients**. Even the coarse upper bound $64R(2^{26}+1-34)+34\cdot2080 n$ for the net number of conditions is only **6065925886497513792**. Thus a nonzero auxiliary of value degree at most three and total scalar/value degree at most $2^{26}$ exists. Substitution along each selected polynomial gives a root of multiplicity at least 64 at every agreement. The coordinate degree is below $64t$, so every such section vanishes on the auxiliary.

The nonzero value resultant can be padded to degrees four and three. After swapping the two coefficient-indeterminates in the polynomial ring, its scalar degree is at most $3\cdot34+4\cdot2^{26}-4\cdot3=268435546$. Every selected scalar kills the whole resultant, including when a specialized degree drops. The kernel checks both the auxiliary construction and the label cap with only the three standard axioms. The theorem treats the proper quartic branch. Applying it to the full MCA bad event also needs the original interpolant's factor hypotheses and the other factor branches. [Actual jet rank](../../../ArkLib/Research/ProximityGap/Frontier/TruncatedJetMultipliers.lean) · [Polynomial multiplier space](../../../ArkLib/Research/ProximityGap/Frontier/PolynomialJetConstraintSpace.lean) · [Graph multiplicity](../../../ArkLib/Research/ProximityGap/Frontier/JetMultiplierGraph.lean) · [Received sections](../../../ArkLib/Research/ProximityGap/Frontier/IntrinsicReceivedSections.lean) · [Quartic auxiliary](../../../ArkLib/Research/ProximityGap/Frontier/QuarticIntrinsicAuxiliary.lean) · [Final label cap](../../../ArkLib/Research/ProximityGap/Frontier/IntrinsicQuarticSectionCap.lean)

**Second-prime cubic, finite-coordinate intersection.** Lean now constructs the local sheets of the original primitive cubic and computes the multiplicity of its actual padded resultant at every finite coordinate. Over a separably closed coefficient field of characteristic other than two or three, Hensel's lemma and Cardano's identity split a monic cubic in the coordinate $X=\alpha+t^6$. A constant reciprocal chart handles every nonzero special fiber. It yields three homogeneous coordinate pairs $[B_i:A_i]$ with relatively prime entries, including sheets over infinity. For every test polynomial $G$ of value degree at most $h$, the sum of the orders of its nominally homogenized values on these sheets equals six times the original resultant order. Taking the constant polynomial one with nominal degree one gives the total pole charge, at most six times the coordinate degree of the leading cubic coefficient. A genuine translated interpolation leader of order $r$ also gives $6r\le\sum_i \min(6,\operatorname{ord}(LA_i-B_i))$ at a received ordinate $L$. These statements are kernel checked with the three standard axioms. The second-prime threshold still needs the differential charges, polar gcd, and interpolation argument connected in one theorem. [Cubic splitting](../../../ArkLib/Research/ProximityGap/Frontier/TameCubicPowerSeries.lean) · [Original polynomial and local resultant](../../../ArkLib/Research/ProximityGap/Frontier/ProjectiveCubicLocalOrder.lean) · [Projective binary values](../../../ArkLib/Research/ProximityGap/Frontier/BinaryBranchResultant.lean) · [Received interpolation leader](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedJetContact.lean)

Lean also proves that the degree-seven homogeneous lift of the raw Hessian, multiplied by the fourth power of the projective denominator, lies in the square of the two-polar ideal on every cubic sheet. The identity holds at a nonunit denominator and requires no choice of reciprocal derivative chart. [Projective Hessian](../../../ArkLib/Research/ProximityGap/Frontier/ProjectiveBranchHessian.lean)

The three improved ceilings from the all-but-one construction now apply in Lean to the original statistic. At the second prime, the first failing count is at most **429496730** at rate one half, **603979776** at one quarter, and **704643072** at one eighth. The proof assigns explicit polynomial rows and counts every bad scalar. [Named thresholds](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeExceptionalCeilings.lean)

For the original cubic over the coordinate polynomial ring, the local tame substitution gives twice the common polar order as a lower bound on the raw Hessian order plus four times the projective pole order. The proof transports the ideal calculation through the same substitution used for the projective resultant. At an actual received interpolation leader, both ordinary polars have order at least $s(r-1)$ for contact order $s$ and site multiplicity $r$. [Actual Hessian pullback](../../../ArkLib/Research/ProximityGap/Frontier/PolynomialProjectiveHessian.lean) · [Received polar orders](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedPolarContacts.lean)

### Exact first five coset moments still allow a near-linear coordinate

At $n=2^{30}$ and every $p=nk+1$ with $k\ge2^{128}$, there is a list of exactly $k$ real numbers of absolute value at most $n$ whose first five power sums are
$-1,\ p-n,\ -n^2,\ 3p(n-1)-n^3,\ -n^4$.
These simultaneously match the actual coset identities when the third and fifth returns vanish and the fourth energy is minimal. The list contains $1/2700-n$. Thus those scalar constraints alone cannot imply the logarithmic period bound in the 159-bit band. The entries in this constructed list are real numbers with unit multiplicity when expanded. The construction does not realize them as conjugates in the cyclotomic period field. The proof specifies 348,480 entries by integer multiplicities, matches the remaining even power sums with two groups of opposite pairs, and pads to the exact index. The pinned Lean kernel checked the entire production-index theorem with only standard axioms. [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/FiveCosetMomentModel.lean) · [Rational checks at either named prime](../../../scripts/probes/probe_five_coset_moments.py)

### Four-valued rational maps at the first-prime quarter successor

Four distinct degree-$d$ polynomial heads on $n>2d$ sites can match the three roles prescribed by a four-valued rational function of height $r$ on at most $r+d$ sites. The function may have unequal fibers and must have no poles on the domain. The proof uses two degree-$r+d$ polynomial identities and the root bound for a head difference. At the first-prime length, a four-head over-budget instance in the three surviving occupancy profiles would have at least $n-8$ triple sites. Every four-valued classifier of height at most $n/4$, including the partition into four subgroup cosets, would get at least **268435450** omitted heads wrong. The general bound is attained at length eight over $\mathbb F_{17}$. The first-prime half-rate MCA first-failure interval remains $[268435457,313174699]$. [Proof and finite example](first-prime-quarter-successor.md#four-valued-rational-maps-and-the-omitted-head) · [Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/FourFiberTripleAlignment.lean)

### The first half-rate successor at the first prime is equivalent to a single punctured four-word list

Using the written four-head extraction, over-budget MCA at $268435457$ errors is equivalent to a four-word scalar list at the same error count on $H\setminus\{1\}$ in dimension $2^{29}-1$. Every such list yields at least $n+2$ actual bad scalars by an explicit two-row construction. Only three error patterns are possible, and each contains a triangle with three distinct overlaps. Dividing the triangle differences by their common vanisher forces **three full fibers of degree $2^{28}-1$**. The four-cycle alternative from the unpunctured list problem is unnecessary here. The named-field existence of this punctured list remains open. [Proof and endpoint hypotheses](first-prime-punctured-four-list.md)

Equivalently, one rational function $A/B$ must meet four affine functions on full fibers of $h+1$ distinct punctured-domain roots each. The locator minor argument proves this criterion in both directions, with $\deg A\le h+1$ and $\deg B\le h$. The explicit $\mathbb F_{17}$ example passes an exact polynomial and agreement check. [Divisibility test](first-prime-punctured-four-list.md#an-equivalent-test-with-four-affine-functions)

### The pencil scalar is cyclotomic: explicit small congruences behind every three-fiber pencil

This corrects one sentence of "At most three rate-half codewords at radius $n/4+1$ ..." above, which named the unknown field scalar as the obstruction to a prime-field lift. The scalar is not unknown. Let $A=uB+vC$ be monic of degree $d$ with root sets $\alpha,\beta,\gamma\subseteq\mu_n$ and put $\varepsilon_S=\prod_{s\in S}s\in\mu_n$. Comparing leading and constant coefficients gives $u+v=1$ and $\varepsilon_\alpha=u\varepsilon_\beta+v\varepsilon_\gamma$, so unless the three products coincide,
$$u=\frac{\varepsilon_\alpha-\varepsilon_\gamma}{\varepsilon_\beta-\varepsilon_\gamma}.$$
Every coefficient identity then becomes a congruence modulo $\mathfrak p$ for an explicit element of $\mathbb Z[\zeta_n]$. The two outermost ones are linear in the indicator vectors, with $p_{\pm1}(S)=\sum_{s\in S}s^{\pm1}$:
$$(\varepsilon_\beta-\varepsilon_\gamma)\big(p_1(\alpha)-p_1(\gamma)\big)=(\varepsilon_\alpha-\varepsilon_\gamma)\big(p_1(\beta)-p_1(\gamma)\big),$$
$$(\varepsilon_\beta-\varepsilon_\gamma)\big(\varepsilon_\alpha p_{-1}(\alpha)-\varepsilon_\gamma p_{-1}(\gamma)\big)=(\varepsilon_\alpha-\varepsilon_\gamma)\big(\varepsilon_\beta p_{-1}(\beta)-\varepsilon_\gamma p_{-1}(\gamma)\big).$$
Each side is a sum of at most $4d$ roots of unity with signs. Both identities were checked numerically on three true pencils on $\mu_{16}$. The same holds at each vertex of a 4-cycle, with $u$ replaced by the ratio of the two constants in (1.1) of the proof note.

**What this does and does not give.** A production pencil over a named prime forces two signed sums of at most $n$ roots of unity in $\mu_n$ to vanish modulo $p$, and $d-3$ further sums of rapidly growing length. The obstruction to lifting is therefore exactly the single-ideal one: each sum lies in one prime ideal above $p$, and its norm is bounded only by about $(4d)^{n/2}$, far above $p$. The cyclotomic-norm lift used elsewhere needs the same integer polynomial to vanish at about $n/4$ powers $g^r$; a pencil at $g$ gives no pencil at $g^r$. A joint argument would have to bound the ideal generated by several of these sums, and no such bound is known here. This is a necessary-condition filter for searches and a precise statement of the remaining gap. It proves nothing at production length.

### Which primes carry three-fiber pencils that do not exist in characteristic zero: complete data at length 16

For every prime $p\equiv1\pmod{16}$ below 30000 (399 primes) the exact number of solutions on $\mu_{16}\subset\mathbb F_p$ was computed for four problems: three-split pencils of degree 3, 4 and 5 (first root set normalized by rotation and reflection), and the 4-cycle vertex condition ($L_A/L_C$ constant on a 3-set, $|A|=|C|=4$). The characteristic-zero counts are 7, 23, 0, 37. The counts differ from these exactly at the 16 primes

17, 97, 113, 193, 241, 257, 337, 353, 401, 449, 577, 673, 769, 977, 1201, 2593,

and at every one of the other 383 primes, including all 372 primes between 2593 and 29921, the counts equal the characteristic-zero ones. Degree-5 pencils occur only at $p=17$, where $\mu_{16}$ is all of $\mathbb F_p^\times$; this matches the classification "characteristics 3, 17 and 31" in the entry on three full quintic fibers (3 and 31 are not $\equiv1\pmod{16}$). The largest surplus above $p=17$ is at 97: counts 18, 27, 0, 154.

Method: for these small primes the full discrete logarithm modulo $p-1$ is an exact additive key, so equality of vanisher ratios is decided by integer sums with no verification step. The program is the search used for the 130-bit prime with the modulus changed.

**Reading.** At length 16 a non-liftable solution needs a prime below about $n^{2.9}$. A count of configurations against $p^{-(d-1)}$ predicts that such primes stay below a bound that does not grow with $n$ once the degree is about $n/4$; a length-32 run for degree 7 is in progress. This is evidence that the production statement (no degree-$(2^{28}\pm1)$ pencil over the named primes) is true. It is not a proof, and no effective bound on the exceptional primes is known beyond the norm bound of size $\exp(O(n\log n))$.

Reproduce: `python3 scripts/probes/probe_small_prime_dlog_table.py P 16 t.txt`, then `probe_small_prime_pencil_census.cpp` compiled with `c++ -O3 -std=c++17` and run as `./a.out t.txt 3 3 2`, `4 4 2`, `5 5 2`, `3 4 2`; the last number printed is the count.

### All seventeen scalars can be MCA-bad at five errors on sixteen roots

On the full order-sixteen subgroup of the field of seventeen elements, the dimension-eight code has exact worst-case MCA probability **1 at five errors**, following its previously checked value **15/17 at four errors**. Four explicit degree-six heads agree with a punctured word on ten of fifteen sites each. The common direction $(1,X-1)$ puts its pole at the unused coordinate. The four new matches there complete all seventeen field labels. Every witness contains ten sites that determine the joint pair uniquely, followed by a fresh scalar match where the pair disagrees. Over any proper extension the same four heads supply eighteen distinct bad labels. The pinned Lean kernel checks the base-field event for every scalar and the exact probability. [Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/SmoothSeventeenFiveErrors.lean) · [Explicit words and extension argument](four-fiber-quadratic-characters.md#the-explicit-sixteen-site-words)

For a complete four-head overlap graph with six distinct double sites, the two adjacent full pencils give two simultaneous affine systems over $\mathbf F_2$, one for each possible twist character. All eight exceptional mask values are prescribed. Every ordinary site participates and each of the four bit pairs must occur equally often. Three exact 2,520-partition checks at length sixteen exhibit rejection, a unique genuine solution, and two false positives, respectively. For both named production primes the underlying cyclic convolution has exact binary rank **1,073,741,818** by eight modular character evaluations. The ranks and balanced solutions of the coupled, marking-dependent systems at production remain open. [Proof and equations](four-fiber-quadratic-characters.md#four-fibers-with-six-distinct-overlaps) · [Reproducible checks](../../../scripts/probes/probe_four_fiber_quadratic_characters.py)

The quartic-character refinement uses the equality $-3=1$ modulo four to remove the unknown ordinary colors from the twist divisor. It rejects both binary false positives in the finite control. The pure quartic convolution has Smith form over $\mathbb Z/4$ with $n-6$ units and six zeros at both named primes, since all binary kernel vectors have 8-periodic quartic lifts after a correction. [Fourth-power test](four-fiber-quadratic-characters.md#the-stronger-fourth-power-test)

Independent `con-leche --verified` replay accepted all 25,516 transitive declarations of the two base-field theorems.

### The actual production obstruction now has only cubic value degree

At the named second prime and 715827881 errors, any over-budget two-row witness family now forces a single **irreducible cubic** on at least **1431655733 distinct selected scalar labels**, with coordinate/value weight at most 290805098. The proof starts with the repository's original bad-scalar witness family, the original trivariate interpolation polynomial and one of its actual irreducible factors. The previously proved quadratic exclusion combines with the new quartic cap. Each quartic divisor carries at most 268435546 witnessed scalars, including both scalar-Hessian branches.

Localizing twice at nonzero polynomials in the innermost variable preserves primality of a positive-value-degree component. Generic divisibility descends to the raw polynomial ring because a cleared denominator has value degree zero. Swapping the two coefficient variables there commutes with scalar differentiation, so the complementary Hessian tests use the same actual component. The flat case has at most one scalar and the proper case uses the auxiliary polynomial. Lean also verifies the exact operational implication: a strict population bound below 1431655733 for the displayed cubic gives second-prime MCA threshold $715827882/1073741824$. The cubic exclusion is the remaining hypothesis in that implication. Both new exported declarations use only the three standard axioms. [Raw localization](../../../ArkLib/Research/ProximityGap/Frontier/TerminalQuarticLocalization.lean) · [Hessian transport](../../../ArkLib/Research/ProximityGap/Frontier/TerminalQuarticHessianTransport.lean) · [Actual quartic cap](../../../ArkLib/Research/ProximityGap/Frontier/ActualTerminalQuartic.lean) · [Only-cubic theorem and exact threshold implication](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeCubicOnly.lean)

The geometric gcd comparison for the cubic now holds for actual polynomials. After fixing any nonzero first resultant of degree below the characteristic, Lean constructs a second polar slope in the prescribed infinite constant field, avoiding any finite excluded set. At every finite root of the first resultant its local order equals the sum of the individual minima of the original first-partial orders, in the common sixth-root parameter. Hence six times the degree of the polynomial gcd is bounded by these minima summed over the first resultant's root set. This bound also holds for any common divisor transported from a smaller coefficient field. The proof uses the same projective coordinate pairs as the Hessian and handles multiple roots. [Constant choice and gcd degree](../../../ArkLib/Research/ProximityGap/Frontier/GenericProjectivePolarGcd.lean)

### A global bound from the original cubic Hessian and two ordinary polars

Over separably closed differential coefficients, take any primitive value cubic with nonzero value-partial and scalar-Hessian resultants. For any first nonzero resultant $A$ of coordinate degree below the characteristic, Lean chooses a second ordinary polar with slope in a prescribed infinite constant subfield. Its resultant $B$ and the actual received-site multiplicities obey
$$
3\sum_{x\in D}r_x+2\deg\gcd(A,B)\le 2|D|+4\deg(\operatorname{lc}_Y F)+\deg\operatorname{Res}_{3,7}(F,H).
$$
The proof uses the same three projective sheets for both polars and the Hessian, including all poles and accidental roots of the first resultant. At a received coordinate, the contact bound contributes at least six times $r_x^2$ after the sixth-power substitution. At other coordinates the polar baseline still holds. For cubic weight $W$ and value weight $d$, the two degree costs sum to at most $20W-39d$. A polar defect of 201 gives $3R+35d\le2n+16W+402$ at the named parameters. It remains to connect the integral polar lower bound and the unrestricted interpolation argument for the same original witness family. [Global theorem](../../../ArkLib/Research/ProximityGap/Frontier/CubicPolarSiteBudget.lean) · [Received excess on a single sheet and at a place](../../../ArkLib/Research/ProximityGap/Frontier/CubicSheetExcess.lean)

### Smaller half-rate list-failure ceilings on both designated production fields

Over the first and second named fields, the first failing half-rate list counts at length $2^{30}$ are at most **500520279** and **502025926** errors. One center on each subgroup has at least **1082787054** and **2183824781** distinct words, respectively, at every positive width. An exact signed dyadic locator count permits simultaneous allocation on two spare fibers. The resulting explicit witnesses gain 699050 and 92183 agreements over the previous ceilings. Lean checks the signed identities and site allocation. The numerical proof uses an exact integer recurrence tested against exhaustive small quotient subsets and full word evaluations. A separate Paley type-II construction shows that the first-prime quarter-rate good floor cannot advance one error using only support sizes and pairwise intersections. [Proof and certificates](signed-two-anchor-lists.md)

### A smooth four-head attack improves the second-prime eighth and quarter ceilings

At the second named prime the first bad count is at most **679477249** at rate $1/8$ and **565631854** at rate $1/4$. A cubic pencil on sixteenth roots supplies three disjoint pair-coincidence blocks of size $3k/4$. After adding common roots, three collinear heads own these blocks and three private sets. A fourth head interpolates $k-2$ specified triple-owned locations, leaving two adjustable first-row coefficients. Cross-label coefficient vectors at distinct sites are proportional to $(1,x)$ and distinct. At unowned sites choose the two received entries to create four fresh labels. For one shared stack the resulting literal MCA-bad counts are **2239758344** and **2147483651** respectively, exceeding the second budget by 92274696 and 3. Three smaller-domain tests over a finite field explicitly checked every selected folded support and ruled out joint fits by interpolation. [Construction](smooth-four-head-attack.md) · [Verification](../../../scripts/probes/probe_smooth_four_head_attack.py)

### Raw ordinary polars in one coordinate chart

An irreducible cubic in the original coordinate, scalar and ordinate variables carrying at least 1,342,177,249 polynomial sections now gives a single integral chart for all but at most 161 labels. Each retained section has ordinate derivative of exact coordinate degree $W-d$, and its agreements with the received rows survive at every domain site. For every pair of nonzero ordinary polar resultants in this chart, their coordinate gcd over the scalar function field has degree at least $2(W-d)-201$. The raw proof derives the actual coordinate bound $6W-9d-3$ and scalar bound 195 and proves divisibility by the square of the section derivative in every selected fiber. A unimodular addition raises a shorter polar to the nominal coordinate degree without affecting the gcd, the scalar height, or any of those specialized divisors. This removes the separate leading-coefficient calculation at coordinate infinity. All three modules passed the pinned kernel with only the standard axioms. [Integral chart and terminal theorem](../../../ArkLib/Research/ProximityGap/Frontier/IntegralSectionChart.lean) · [Raw resultants](../../../ArkLib/Research/ProximityGap/Frontier/IntegralOrdinaryPolars.lean) · [Capped gcd](../../../ArkLib/Research/ProximityGap/Frontier/OrdinaryPolarCappedGcd.lean)

### The original cubic interpolation now needs only its received-order sum

At the last good candidate for the second rate-one-sixteenth field, let $R$ be the sum of the actual canonical multiplicities on the original received rows, $W$ the coordinate/ordinate weight of the original cubic factor, $n=1073741824$, and $d=67108863$. Lean verifies that $3R+35d\le 2n+16W+532$ forces at most **1,200,005,270** rich labels, below the **1,431,655,733** forced by an over-budget family. The proof uses all 171 ordinate/scalar slots of total degree at most 17 and bounds the dimension of the entire space of multiples of the actual cubic. This constructs a second polynomial outside that space whenever the order bound holds. A scalar-flat original cubic separately carries at most one label. Thus the named exact-threshold implication needs this inequality only for a populous proper original cubic. The geometric target with additive constant 402 would suffice. The three new modules passed the pinned Lean kernel with the standard axioms. [Quotient dimension](../../../ArkLib/Research/ProximityGap/Frontier/IntrinsicCubicQuotientWindow.lean) · [Slot count](../../../ArkLib/Research/ProximityGap/Frontier/IntrinsicCubicWindowCount.lean) · [Population bound and conditional named endpoint](../../../ArkLib/Research/ProximityGap/Frontier/IntrinsicCubicPopulation.lean)

### The global cubic bound descends to the scalar function field

The projective-sheet inequality now holds over the scalar field of the original cubic in positive characteristic. The prescribed scalar derivation extends to the separable closure by lifting the identity through the dual numbers. Base change preserves the received-site leaders, both nonzero resultants, and their degrees. Divisibility transports the original polar gcd in the direction the upper bound requires. Lean chooses the second slope back in the prescribed infinite subfield. Both results passed the kernel with the standard axioms. [Separable extension](../../../ArkLib/Research/ProximityGap/Frontier/SeparableScalarDifferential.lean) · [Descent of the site estimate](../../../ArkLib/Research/ProximityGap/Frontier/CubicPolarDescent.lean)

The reciprocal coordinate change also preserves both nonzero resultants on the same cubic. A single constant fiber outside the roots of the two old resultants and the leading coefficient suffices. On that fiber the ordinate and equation undergo invertible scalings, and the scalar Hessian acquires the factor $u^3v^2$. Primitivity at the exceptional new coordinate zero follows from a nonzero slot attaining the original weight. At ordinary received sites the old canonical order is bounded by the new one and the new order has a polynomial leader. Each assertion passed the kernel. [Fiber and Hessian](../../../ArkLib/Research/ProximityGap/Frontier/ChartFiberHessian.lean) · [Primitivity](../../../ArkLib/Research/ProximityGap/Frontier/PrimitiveIntegralSectionChart.lean) · [Received-site transport](../../../ArkLib/Research/ProximityGap/Frontier/ReciprocalChartReceivedOrder.lean)

### The actual production character circulants have binary nullity six and lift through 28 bits

Lean proves rank **1,073,741,818** for the literal character convolution at both named prime fields. The proof reduces its billion coefficients to eight coset products and checks their Euler symbols in the certified fields. For every integral lift of either kernel, all six binary kernel coordinates survive through modulus $2^{28}$, giving exactly $2^{168}$ solutions of the homogeneous convolution at that precision. The written period-doubling proof is optimal for arbitrary order-six binary symbols. Independent modular elimination also checks the sharp example at four smaller lengths. The marking-dependent four-fiber equations and the corresponding half-rate endpoint remain open. [Proof and verification](dyadic-character-smith.md)

### The exact second-prime rate-sixteenth threshold passes the Lean kernel

At $n=2^{30}$, $k=2^{26}$ and tolerance $2^{-128}$, an over-budget received pair at 715827881 errors would yield a proper cubic supporting at least 1431655733 labels. In a single reciprocal chart the ordinary polar gcd has degree at least $2(W-d)-201$. The sheet and Hessian estimate on that chart gives $3R+35d\le2n+16W+402$ for the original received-order sum. Interpolation on the original factor then bounds the number of labels by 1200005270. Together with the explicit failure at 715827882 errors, this proves the exact operational supremum. The complete declaration depends on `propext`, `Classical.choice`, and `Quot.sound`. [Exact Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeCubicExact.lean) · [Selected integral chart](../../../ArkLib/Research/ProximityGap/Frontier/PopulatedCubicChart.lean) · [Polar degree and site bound](../../../ArkLib/Research/ProximityGap/Frontier/IntegralPolarDescent.lean)

### Both raw character matrices are determined at their maximum dyadic precision

The full additive character-log matrix has six nonunit Smith valuations **28, 28, 30, 30, 32, 35** modulo $2^{36}$ at the first named prime, and **29, 29, 30, 30, 30, 30** modulo $2^{30}$ at the second (valuation 30 denotes zero there). Their kernels have sizes $2^{183}$ and $2^{178}$. A degree-six polynomial quotient reduces the computation to 2,048 and 32 subgroup products and one six-dimensional matrix per field. Exact integer minors independently verify the terminal Smith calculation. Dense elimination agrees on 36 smaller examples. For the binary matrix restricted to unmarked output rows, the exact cokernel dimension is $6-\min(E,3)-\min(O,3)$, with $E,O$ the numbers of distinct even and odd exponent classes modulo eight among the omitted rows. The stronger character results are written proofs with executable certificates. Independent replay of the two binary Lean theorems accepted 19,648 declarations. [Proof, table and computation](dyadic-character-smith.md)

### Absolute population cap for a terminal cubic

Every supported irreducible cubic of weight at most 290805098 carries at most **1200005270** rich labels at agreement 357913943 or higher, in characteristic greater than 1744830589 at the production length and dimension. If there were one extra label, at least 1200005110 simple sections would remain after dropping the 161 possible multiple sections. The raw specialization inequality then forces a polar gcd defect at most 225, so the original received-order inequality has additive cost at most 450. The interpolation bound permits cost 532 and gives the claimed cap. Lean verifies the statement for the original family, including the scalar-flat branch, with the standard three axioms. [Absolute label cap](../../../ArkLib/Research/ProximityGap/Frontier/UnconditionalCubicPopulation.lean)

Independent replay of the named second-prime equality from [PR #588](https://github.com/SlopDotCash/proximityprize/pull/588) passed. The checker `con-leche --verified` accepted all 46,146 exported declarations.

The smooth four-head proof now kernel-checks its simultaneous MCA assembly. A free parameter in one locator interpolation makes the fourth second row differ from all old heads off its shared core. Every slope has baseline coefficient $-x$, so one further first-row coefficient separates the required labels at each site, including four labels at each unowned site. The theorem constructs the received stack and proves the original MCA mass from a three-head agreement allocation. Both the interpolation provider and the full count passed standard-axiom audits. The two sharper named smooth radii still require specializing the degree-three fiber and integer allocation in Lean. [Interpolated fourth head](../../../ArkLib/Research/ProximityGap/Frontier/InterpolatedFourthHead.lean) · [Simultaneous MCA assembly](../../../ArkLib/Research/ProximityGap/Frontier/SmoothFourHeadAssembly.lean)

### Exact rate-one-sixteenth MCA crossing on every injective domain in the twice-length budget class

Let $n=2^{30}$ and $k=2^{26}$. At **715827881 errors**, every injective length-$n$ domain in every prime field has line-MCA error at most $2n/p$. Over any finite field of cardinality $q$ and characteristic above **1744830589**, every received pair at this agreement count has at most $2n$ bad labels, giving the probability bound $2n/q$. For smaller prime fields the count follows from the field cardinality itself. The upper bound uses the actual original cubic and its received-site orders. Under the coordinate change $b=(x-a)^{-1}$, the equation at $(b,b^d l)$ has canonical order at least the order at $(x,l)$: every new line pulls back to a polynomial graph of degree at most $d$, vanishing powers survive inversion away from its pole, and generic slopes detect the first nonzero homogeneous Taylor part. The new received values remain affine in the scalar, giving the literal input to the cubic polar estimate. [Canonical order transport](../../../ArkLib/Research/ProximityGap/Frontier/ReciprocalChartReceivedOrder.lean) · [Finite received-site theorem](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedOrderChartFamily.lean) · [Original cubic order estimate](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeCubicExact.lean)

For every prime with $\lfloor p/2^{128}\rfloor=2^{31}$, the exact operational supremum is **$715827882/1073741824$** on every injective evaluation domain. At every positive interleaving width, the good real radii are precisely $0\le\delta<715827882/1073741824$. This covers all primes in $[2^{159},2^{159}+2^{128})$, including the second designated prime. The same conclusion holds for extension fields in the cardinality interval when their characteristic exceeds the preceding cutoff. Write $n=3r+1$ with $r=357913941$. Three disjoint $r$-site cores and the one unassigned site yield $3(n-r)=2n+1$ distinct keys at **715827882 errors**. Projective averaging supplies a single received pair exceeding the budget. This construction and the upper bound apply to arbitrary domains without a smoothness assumption. Both the scalar and the interleaved declarations passed the pinned Lean kernel with the three standard axioms. [Domain-uniform successor attack](../../../ArkLib/Research/ProximityGap/Frontier/TerminalDomainSecurity.lean) · [Unconditional probability, supremum and all-radius classification](../../../ArkLib/Research/ProximityGap/Frontier/UniversalCubicThreshold.lean)

### Kernel-checked over-budget lists at all four rates on both named production domains

The designated length-$2^{30}$ subgroups each have an over-budget half-, quarter-, eighth- and sixteenth-rate closed ball by **503316481, 771751937, 922746881 and 989855745** errors, respectively, at every positive interleaving width. A single formal result covers every finite field with that subgroup and every budget through **128644068888**. The proof constructs distinct words around one center from quotient root sets of common product. The two-anchor theorem also carries an arbitrary counted quotient family and its two permitted sets of locator values to the canonical production list size. The signed half-rate construction now gives formal ceilings of **500520279** and **502025926** on the two designated primes. [Signed half-rate proof](../../../ArkLib/Research/ProximityGap/Frontier/SignedNamedLists.lean) [Named results](../../../ArkLib/Research/ProximityGap/Frontier/NamedProductionLists.lean) · [Two-anchor proof](../../../ArkLib/Research/ProximityGap/Frontier/TwoAnchorListWitness.lean)

The four-head construction now admits a direct bound in terms of the three pairwise coincidence sets on the domain. Lean builds the common locator and the fourth interpolant from those sets and counts the bad parameters for a single pair of received rows. [Construction from the three coincidence sets](../../../ArkLib/Research/ProximityGap/Frontier/SmoothFourHeadColored.lean)

### Exact three-head interval over every eligible prime-field domain

At length $2^{30}$ and dimension $2^{26}$, Lean proves that every prime field with $2013265923\le\lfloor p/2^{128}\rfloor\le2147483648$ has first failing count $\lfloor B/3\rfloor$. All positive interleaving widths have safe real radii precisely $0\le\delta<\lfloor B/3\rfloor/2^{30}$. This covers 134,217,726 integer budgets. On each of 44,739,241 consecutive Hamming steps from 671088641 through 715827881, the same argument gives the exact worst-pair probability $3(e+1)/p$ in all prime fields above the lower budget cutoff. An irreducible terminal cubic carries at most 1,200,005,270 labels. One extra label forces the ordinary polar defect down to 225, which contradicts the intrinsic cubic bound. A three-head received pair attains the uniform upper bound on each step. [All-domain budget and probability theorem](../../../ArkLib/Research/ProximityGap/Frontier/UniversalCubicBudgetWindow.lean) · [Absolute cubic population cap](../../../ArkLib/Research/ProximityGap/Frontier/UnconditionalCubicPopulation.lean)

### Rate-eighth safety at 656,056,254 errors

For every injective domain of length $2^{30}$ in characteristic above $3n^2$, the written argument bounds the rate-eighth MCA numerator by **2,058,198,009** at **656,056,254 errors**. This raises the second-prime first-failure lower bound from 637,534,204 to **656,056,255**. A multiplicity-three interpolant limits the total ordinate degree to eight. Component-specific Jacobian and jet bounds and the four-head incidence inequality leave three large heads as the largest case. Exact rational arithmetic checks all eight degree partitions and both matrix-surplus inequalities. The general normalized-Hessian and Jacobian-power geometry is used at the written-proof level. [Derivation](rate-eighth-eight-degree-safety.md) · [Checker](../../../scripts/probes/probe_rate_eighth_terminal_new_floor.py)

### Removing the value content preserves every rich section

For any field, any injective evaluation domain and any nonzero first-order interpolant of weight strictly below the number $t$ of agreements, every original rich section lies on its value-primitive part. Writing the interpolant as $Q=VP$, with content $V(X,Z)$, choose a nonzero coefficient $g(X)$ of $V$. At each agreeing site either $g$ vanishes or $P$ vanishes on the received line. The specialization $g(X)P(X,z,q_z(X))$ has at least $t$ roots and degree below $t$, since removing $V$ saves at least $\deg g$ in weight. This eliminates the parameter exceptions for the original second-prime quartic and the degree-ten interpolant. At rate $1/16$ all 112,920,886 budgets **1220000050** through **1332920935** have their first failure between $\lfloor B/2\rfloor-24$ and $\lfloor B/2\rfloor$, on every injective length-$2^{30}$ prime-field domain at every positive width. [Primitive interpolation](../../../ArkLib/Research/ProximityGap/Frontier/PrimitiveReceivedInterpolation.lean) · [24-step bracket](../../../ArkLib/Research/ProximityGap/Frontier/DegreeTenDeficitWindow.lean)

### A 29-step bracket from a degree-ten interpolant

For every budget from **1220000060** through **1334507755**, the first failing count at rate $1/16$ on every injective length-$2^{30}$ prime-field domain and at every positive interleaving width lies between $\lfloor B/2\rfloor-29$ and $\lfloor B/2\rfloor$. At $6k+1$ agreements the cubic-ordinate interpolant of scalar/ordinate degree ten has a positive surplus of exactly 90 coefficients. An irreducible value-linear factor carrying 49 labels already gives a genuine head. Eleven sections have more than $k-1$ sites in every triple intersection and force the degree-ten restriction to vanish. With ten parameter exceptions, a factor family exceeding $2(e+1)+58$ requires three genuine heads. The resulting uniform error-count cap is $2(e+1)+\max(58,1+\lfloor e/(3x)\rfloor)$ for $x=671088640-e>0$ and $e\ge610000000$. [Proof and bounds](rate-sixteenth-three-head-plateau.md#below-the-plateau) · [Lean supremum bracket](../../../ArkLib/Research/ProximityGap/Frontier/DegreeTenDeficitWindow.lean)

### Uniform bounds immediately below the five-eighths plateau

At length $2^{30}$ and dimension $2^{26}$, write $x=671088640-e$ for a positive deficit in Hamming steps. Every received pair at $e\ge610000000$ errors has at most $2(e+1)+\max(197,1+\lfloor e/(3x)\rfloor)$ bad scalars when the characteristic exceeds 1744830589. In particular the first failure at every positive width and every budget from **1454025385** through **1565873493** on every injective prime-field domain is either **671088639** or **671088640**. For budgets from **1220000199** through **1339910288** the two endpoints differ by at most 99 Hamming steps. At budget 1,330,000,000 the interval has endpoints 664,999,901 and 665,000,000. At budget 1,400,000,000 the interval has endpoints 671,088,637 and 671,088,640. The lower bound counts disjoint fresh sites on three secants. The determinant bound on the sum of the joint-core sizes forces one head to spend at least $3x$ fresh sites per additional label or two heads to spend at least two each. The constants allow 184 labels on a small factor and thirteen parameter exceptions. [Proof and numerical table](rate-sixteenth-three-head-plateau.md#below-the-plateau) · [Lean bounds](../../../ArkLib/Research/ProximityGap/Frontier/ThreeHeadDeficitWindow.lean)

### A determinant-saturated rate-eighth threshold on the smooth subgroup

For $n=2^{30}$ and rate $1/8$, the first failing count is **626349397** on the smooth subgroup for every characteristic above $3n^2$ and every integer field budget from **1409286144 through 1879048193**. At that step six marked sites and three explicit pairs of polynomials attain the existing upper count of **1879048194** bad scalars. On the preceding Hamming step every pair on any injective domain has at most **1409286144** bad labels. The improvement uses the three units of missing joint-core membership on a noncollinear triple. The written construction includes an elementary bound for subgroup intersections with a Möbius graph. Five smaller folded-word reconstructions, the exact degree budgets and five production-size prime certificates pass the arithmetic checker. [Proof](saturated-three-head-threshold.md) · [Reproduction](../../../scripts/probes/probe_saturated_three_heads.py)

### The strict dimension bound is necessary at one erasure

On every injective domain of size $n\ge3$ in a field of size $q$, allowing one erasure gives worst-case line-MCA probability exactly $n/q$ at dimension $n-2$ and exactly $1/q$ at dimension $n-1$. Both values persist at every larger radius, and the codimension-one value also holds at radius zero. For the lower dimension the two received monomials of degrees $n-1$ and $n-2$ realize a different bad scalar on every one-site omission. Circuit counting proves optimality in both dimensions. Thus the strict agreement-size condition in the dimension-monotonicity theorem is sharp, even for prime fields and a single Hamming step. [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/OneErasureDimensionDrop.lean)

### Fractional linear intersections on the production subgroup

When $p>2^{40}$, every invertible fractional linear map other than a scaling or scaled inversion sends at most **3960117** of the $2^{30}$-th roots of unity back to the subgroup. This applies even if one matrix coefficient vanishes. The general bound uses different orders for the source and target subgroups. For equal orders $N$ it gives the explicit two-thirds power bound with leading coefficient $3\sqrt[3]{2}$ when the characteristic exceeds the stated exponent cutoff. At the production length the stronger count leaves at least **1049981095** sites with mutually distinct directions across three maps after six exceptional sites and values are reserved. The general count, its projective form and its site-supply consequence passed Lean with the standard axioms. [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/MobiusSubgroupBound.lean) · [Parameters and application](saturated-three-head-threshold.md#an-elementary-intersection-bound-for-a-möbius-graph)

### Opposite-edge character constraints for a saturated quarter-rate quartet

The four signed face determinants of a saturated quartet give three rational functions with product one after at most a quadratic extension. Quadratic characters of the coarse opposite-pair locators determine all three orientations up to four possibilities in the nonsplit case. In the split case, quartic characters give affine binary constraints on those orientations. At length 16, exact enumeration at both named primes leaves **1,344** oriented layouts satisfying the signed face identity, out of 10,510,500 coarse partitions before orientation. A cyclotomic norm bound transfers these face ranks and the associated fresh-direction rank tests to characteristic zero and every prime splitting the sixteenth roots with $p>432000^8$. The production-length existence question remains open. [Proof and bounds](quarter-opposite-edge-characters.md) · [Lean identities](../../../ArkLib/Research/ProximityGap/Frontier/QuarterOppositeEdgeCharacters.lean) · [Enumeration](../../../scripts/probes/probe_quarter_opposite_pairs.py)

### The first dyadic failure of joint locator transfer is at 512 roots

At order 512 there are common disjoint equal-degree locators at the two named primes whose ratios agree at two sites in both fields and have different complex magnitudes. For a displacement of order four their degrees are at most **121**. For order eight they are at most **116**. This holds for arbitrary choices of the two primitive finite-field roots. An exact count of distinct complex signatures and two binary-code distance bounds prove existence. Pullback gives a common finite value on **4,194,304** production sites in each field, with degrees at most **253,755,392** and **243,269,632** in the two cases. Joint comparison transfers at every smaller dyadic order for the designated embeddings. The production three-split-pencil question remains open. [Proof and counts](mu512-joint-failure.md) · [Verifier](../../../scripts/probes/probe_mu512_joint_failure.py) · [Lean binary-code bound](../../../ArkLib/Research/ProximityGap/Frontier/LocatorBinaryCubic.lean)

### A common 256-site locator comparison at both named primes transfers exactly

On the canonical 256th roots in the two designated fields, a comparison for the same pair of labelled locators agrees at both primes exactly when it agrees in characteristic zero. This rules out a shared saturated quarter-rate quartet layout, even though each prime individually admits nonlifting four-centre ratios. Exact congruence and ellipsoid checks covered all 128 displacements, visiting 4,227,091,567 search nodes. [Theorem, verification and scope](mu256-joint-transfer.md)

### Five consecutive evaluations distinguish every dyadic locator in characteristic zero

Five consecutive exponent sites determine any monic locator on complex dyadic roots from its evaluation magnitudes up to common scale, when the sites avoid its roots. Four sites fail at every dyadic length at least 32, by an explicit pair of degree-eight locators on the 32nd roots and its pullbacks. At production length the two named fields simultaneously admit nonlifting ratios on **2,735,180 prescribed mixed-parity sites** satisfying the residue criterion. On **1,342,146 arbitrary sites of one parity**, a single signed ratio can send at least **671,073 distinct complex values** to one value in each field. The one-field counts are larger. These counterexamples have degree below $2^{28}$ and leave the complete-fiber pencil criterion open. [Sharp theorem and finite-field counts](five-dyadic-centres.md) · [General Lean collision](../../../ArkLib/Research/ProximityGap/Frontier/TernaryLocatorCollision.lean) · [Integer verifier](../../../scripts/probes/probe_five_dyadic_centres.py)

### Primitive dyadic chord independence for any complex root is formalized

Lean proves that an integer product of the primitive factors $1-z^{5^j}$ can have unit absolute value only when every exponent vanishes, at every dyadic order $2^{k+2}$ and for every primitive complex root $z$. On including both signs of the primitive exponents, the kernel of the squared-chord product consists exactly of opposite coefficients at each inverse pair. The proof covers the primitive-root orbit, its product, the normal-field automorphisms, and their restriction to the real subfield. This establishes the independence input used in the complex locator parity argument. [Lean endpoints](../../../ArkLib/Research/ProximityGap/Frontier/DyadicPrimitiveChords.lean) · [Specialization proof](quarter-dyadic-parity.md)

### Signed cyclotomic chord independence in a real abelian field

Lean proves that a dyadic orbit of nonzero elements in an ordered abelian Galois extension of the rationals has no signed integer product relation if its squared total product is two and translations permute the elements up to sign. Applied to real representatives of the primitive dyadic chords, this gives independence of their lengths. The cyclotomic specialization is written; the binary relation, fourth-power quotient and integer descent are kernel-checked. [Proof and hypotheses](quarter-dyadic-parity.md#independence-within-a-real-abelian-field) · [Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/DyadicSquareOrbit.lean)

### Binary independence and two-centre reflection on dyadic cycles

A linear map out of the binary vectors indexed by a dyadic cycle with translation-stable kernel is injective exactly when it sends the all-ones vector to a nonzero value. For integer-valued antipodal differences, equality of symmetric sums at two distinct centres forces reflection symmetry about their midpoint, and a third centre forces vanishing. Lean also excludes the real fourth root of two from every abelian subfield of the complex numbers. The binary relation test, the nonsquare obstruction and integer reflection are now kernel-checked steps of the characteristic-zero locator proof. Applying that argument directly in the named production fields still requires a finite-field transfer. [Dyadic quartet proof](quarter-dyadic-parity.md) · [Binary kernel criterion](../../../ArkLib/Research/ProximityGap/Frontier/DyadicOrbitIndependence.lean) · [Fourth-root theorem](../../../ArkLib/Research/ProximityGap/Frontier/AbelianDyadicRadical.lean) · [Two and three centres](../../../ArkLib/Research/ProximityGap/Frontier/DyadicAntiperiodicReflection.lean)

### Quantitative separation from lifted four-head templates

At $n=2^{30}$, rate one quarter and $n/2$ errors, any saturated quartet that overruns the $2n$ label budget must change at least **134,217,729 of 805,306,368** original two-head equalities in every lifted degree-six sixteen-site face template. This includes both the 1,344 balanced determinant layouts and the asymmetric cubic template. For a base head degree $d$ and lift of order $r$, the general lower bound is $r(d-1)+1$. At equality all broken old pairs have one fixed projective direction. Lean proves the agreement, quotient-degree and distance bounds over arbitrary fields. [Proof and scope](quarter-saturated-label-distance.md) · [Lean](../../../ArkLib/Research/ProximityGap/Frontier/SaturatedFaceLabelDistance.lean)

### No scalar projection from a saturated septic onto the cubic templates

On the 32nd roots at both named fields, and also in characteristic zero, no nonzero scalar projection of a saturated degree-seven quartet can keep all the lifted pairs of any balanced sixteen-site cubic template or of the asymmetric cubic construction. Hence at least **six of the 24** planar pair labels must change. Across the 29 representatives only 72 Möbius maps hit at least four old hole sites, and every one hits exactly four sites with an alternate slope. A separate three-point enumeration excludes all three-slope models consisting of independent Möbius transforms of powers. The arbitrary septic case is open. [Proof and good-reduction bound](quarter-septic-scalar-projection.md) · [Exact four-field enumeration](../../../scripts/probes/probe_septic_scalar_projection.py)

### Every equal-degree locator-ratio comparison on the 32nd roots lifts at both named primes

For arbitrary disjoint equal-size root sets on the 32nd roots, a monic locator ratio takes the same value at two test points over either named field exactly when it does on their complex lifts. This holds for every splitting prime above $2^{150}$. The proof removes the sole dyadic valuation from the comparison norm and bounds its remaining factor by expanding eight squared binomials of chord ratios. An integer-interval verifier covers every subset size and all test-point differences. Thus the complex constancy tests on all six edge strata apply directly at the two designated primes at length 32. [Proof](mu32-odd-ratio-norm.md) · [Integer verifier](../../../scripts/probes/probe_mu32_odd_ratio_norm.py)

### No saturated four-head quartet on complex dyadic roots of length at least 64

For every dyadic $n\ge64$ in characteristic zero, no degree-$n/4-1$ planar quartet realizes the four singleton and $n-4$ double strata forced by a four-head overrun at $n/2$ errors. The six opposite-edge ratios allow **at most ten** old pair labels to change under negation, whereas the polynomial row and rotation theorems force at least $n/4-1$. This rules out all placements, including those with no prior symmetry. A short algebraic proof of dyadic cyclotomic-unit independence modulo roots of unity uses the action of 5 on square classes and the nonnormality of the real fourth-root extension of 2. The characteristic-zero proof is written; its finite signature census, mass bound and polynomial implications are kernel-checked. Transfer to the production-length named fields remains open. [Proof and formal coverage](quarter-dyadic-parity.md)

### The five-eighths plateau and the next Hamming step

Every length-$2^{30}$ injective prime-field domain at rate $1/16$ has first failing count **671088640** on the 447,392,429 consecutive budgets from **1565873494** through **2013265922**. At 671088639 errors, an over-budget family would force three distinct secants, each carrying more than 512 labels, with at most thirteen labels left over. For a noncollinear triple the determinant forces a deficit of at least two fresh sites across the three joint cores. For a collinear triple, counting the fresh scalars on and off their union gives a smaller bound. At 671088640 errors three exceptional heads realize the attack. This joins the verified three-head interval into the formula $\max(671088640,\lfloor B/3\rfloor)$ over 581,610,155 consecutive budgets. The exact worst-pair probability on 44,739,242 Hamming steps, starting at the plateau endpoint, requires only $p\ge2305843008139952128$. [Proof of the plateau](rate-sixteenth-three-head-plateau.md) · [Complete threshold curve](../../../ArkLib/Research/ProximityGap/Frontier/ThreeHeadThresholdCurve.lean)

### A linear factor at half rate carries at most 282,513,457 bad scalars

On any injective domain of length $2^{30}$, consider actual half-rate folded witnesses with at least 791,228,368 agreements. If their sections lie on an irreducible factor of value degree one and total scalar/value degree at most 58, then **636** sections suffice to force the entire selected family onto one affine secant over the original field. That secant carries at most **282,513,457** bad scalars. The count uses the identity sites of the received line. Off that set at most 58 chosen sections agree at any site. On it at most 57 miss. Double counting yields 59 sections whose triple agreements all exceed the message degree 536,870,911. The proof applies in every field characteristic. [Actual population and secant](../../../ArkLib/Research/ProximityGap/Frontier/HalfRateLinearPopulation.lean) · [General incidence argument](../../../ArkLib/Research/ProximityGap/Frontier/TerminalLinearComponent.lean)

### Quarter- and eighth-rate shared-component bounds

At the second designated prime, the written first-failure lower bounds are now **498,522,979** at rate one quarter and **656,175,519** at rate one eighth. On any injective length-$2^{30}$ domain in characteristic above $3n^2$, the maximum bad counts at the preceding error steps are bounded by 2,139,423,135 and 2,144,204,508 respectively. Taking the full common factor of multiplicity-three and multiplicity-six interpolants bounds every residual intersection in one scalar resultant; its degree falls with the common ordinate degree. The component-specific normalized-Hessian and Jacobian-power inequalities, and every head allocation, pass an exact-arithmetic check. These are written geometric bounds. [Proof](quarter-eighth-shared-component-safety.md) · [Checker](../../../scripts/probes/probe_quarter_eighth_shared_component_safety.py)

### Kernel-checked second-prime four-head ceilings at rates one eighth and one quarter

On the designated smooth domain of length $2^{30}$, the cubic pencil on sixteenth roots gives three disjoint pair-agreement fibers. The eighth-rate construction supplies **2,239,758,344** actual bad labels on one received stack at **679,477,249 errors**. The quarter-rate construction supplies **2,147,483,651** at **565,631,854 errors**, exceeding the field budget by three. The first mass lower bound holds throughout dimensions **134,217,728–394,264,574**, and the second throughout **268,435,456–508,109,969**. Lean verifies both ceilings at every positive interleaving width with the three standard axioms. The exact first failing counts at these two rates remain open. [Power-domain fiber counts](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeSmoothSeed.lean) · [Formal four-head attack](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimeFourHeadEndpoints.lean)

### A four-head failure at the second-prime quarter-rate successor must break every dyadic symmetry

At exactly 536,870,912 errors, four polynomial heads exceeding the second prime's budget would have one singly covered site per head. Every remaining site belongs to a labelled pair of heads, and every triple determinant has exactly 536,870,910 simple roots. A Lean theorem shows that a rotation preserving the three labelled pair strata of a single triple must have order dividing the odd head degree 268,435,455. The written proof also excludes reflections preserving the six pair labels and every common rational affine change of a proper dyadic pullback. For a fixed prospective allocation, a scalar linear system of dimension two recovers the four heads up to translation and a constant change of rows. An overrun exists for that allocation precisely when its 2,147,483,652 fresh opportunities include more than 2,147,483,648 projective directions and the full core sets match. The unrestricted four-head question remains open. [Saturation, proof and allocation criterion](quarter-saturated-symmetry.md) · [Lean rotation theorem](../../../ArkLib/Research/ProximityGap/Frontier/SaturatedTripleRotation.lean)

### Every saturated four-head minor map is birational

At the second-prime quarter-rate successor, a four-head overrun forces its signed-minor map to be birational onto a plane curve of degree **536,870,910**. If the map factored through a rational cover of degree $q\ge2$, a dimension count for the descendant's polynomial relations would make the two original scalar rows descend together. All $q$ sites in a double fiber would then share its two fresh directions. The four heads could supply at most $2(n-4)/q+12\le n+8$ distinct directions, below the $2n$ budget. Lean checks the scalar row rigidity and the count. Clearing the common denominator of the four rotated minors gives a stronger obstruction: every nonidentity subgroup rotation must change the head-pair label on at least **268,435,457** original double sites. This excludes arbitrary allocations with fewer than that many double runs in any generator order. An exact eight-coefficient rank test also excludes every balanced allocation consisting of six consecutive equal blocks and four singleton holes in their gaps, including allocations with no labelled symmetry. The **90,720** gap patterns and labelled edge orders reduce to **3,780** rank tests up to head renaming. The arbitrary birational allocation case remains open. [Birationality proof and partition certificate](quarter-saturated-birational.md) · [Exact finite checker](../../../scripts/probes/probe_quarter_saturated_block_partitions.py)

### One field-rational involution pairs the fresh directions on every double site

For a saturated four-head overrun at the second-prime quarter-rate successor, the three quadratic evaluation determinants are constant multiples of the same degree-$4d$ double-site locator. Their discriminant equals the product of the four triangle determinants. Thus a single nonsingular symmetric form over the original field pairs the directions of opposite sides at every coordinate. Its projective involution interchanges the two distinct fresh directions at each double site. At least **1,073,741,819 different orbits** must occur on the **1,073,741,820 double sites**, so at most one site can repeat an earlier orbit. The three rational direction maps have positive degrees summing to $d$ and their complete pairwise coincidence divisors recover the six labelled strata. The constant-form theorem and linear involution identities pass Lean and independent replay of 11,523 declarations. [Proof and slope criterion](quarter-saturated-opposite-directions.md) · [Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/FourHeadCoreDeterminant.lean)

### Three rational maps reconstruct the four heads, with an exact singleton test

For the second-prime quarter-rate seam, a three-map solution with simple disjoint signed coincidences gives explicit polynomial rows of degree at most $d$. Both rational split directions and conjugate nonsplit directions descend to the actual prime field. A four-head overrun occurs for that data exactly when the double sites give all $4d$ possible direction orbits and the holes add at least nine new directions, or when the double sites give $4d-1$ orbits and the holes add at least eleven. Three concrete fractional linear maps give **36** distinct literal bad scalars at $n=16$, $k=4$, $e=8$ on a selected injective domain in the second prime field. This exceeds twice the test length; the smooth production-domain case remains open. [Converse and witness](quarter-three-slope-reconstruction.md) · [Lean reconstruction](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSlopeReconstruction.lean) · [Exact interpolation check](../../../scripts/probes/probe_quarter_slope_reconstruction.py)

For any four-head overrun, the individual $J$-orbit image of each degree-$m$ direction map on $H$ has at least $n/2+2m-3$ values. This rules out even one map factoring through $X^2$. Two maps of the form $M_i(X^a),M_j(X^b)$ for independent Möbius transformations must have $a+b\le4993531$, excluding a triple of such maps. If the largest map has this form, both companions have degree at least 76. The graph estimates use Corvaja–Zannier. The finite-set restriction and the exact numerical comparisons are kernel-checked. [Proof and scope](quarter-slope-power-barrier.md) · [Lean bounds](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSlopePowerBarrier.lean)

For every choice of three independent projective copies of the order-$2^{30}$ subgroup, the arbitrary three direction maps of an overrun must miss their designated copies at least **534,374,144** times in total. Some single map misses even its best copy on at least **178,124,715** sites. For a largest-degree map of the form $M(N(X)^a)$, both companions must have degree at least **69,148**. With $N=X$, the elementary exponent tests improve this to **4,436,951** and bound $a$ by **201,326,591**. [Proof of the distance and degree bounds](quarter-projective-subgroup-distance.md) · [Checked arithmetic](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSlopePowerBarrier.lean)

The four signed minors also map the genus-$2d-1$ four-hole hyperelliptic curve birationally onto a curve on Vinberg's quartic. Pulling back the elliptic-product cover gives a connected degree-four cyclic cover of genus $10d+2m+2r-7$, with both degree-$2(d+m)$ elliptic maps and $0\le r\le2m$. It necessarily ramifies at every one of the $2(d+m)$ cross sites. The elliptic factors obtained this way lie in the ramified cover's Prym. [Proof and exact ramification](quarter-vinberg-cover.md) · [Kernel-checked coordinate identities](../../../ArkLib/Research/ProximityGap/Frontier/QuarterQuarticPrym.lean)

### Nineteen bad extension-field labels and a shortest elliptic section

All three punctured four-head overlap patterns occur on the sixteen nonzero elements of the field of seventeen elements. The five-double and one-triple patterns each have fifteen ordinary fresh labels and four distinct hole values. Over **every proper extension**, a pair of words on the same prescribed subgroup has **nineteen distinct MCA-bad labels at five errors**. Lean verifies the arbitrary-extension theorem with the three standard axioms, and independent `con-leche --verified` accepted all 22,979 transitive declarations. Two further complete censuses of 25,200 and 92,400 balanced partitions check the binary and quartic symbol systems and the original pencil equations for the remaining patterns. [Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/SmoothSeventeenExtension.lean) · [Explicit centers and finite counts](four-fiber-quadratic-characters.md#the-other-two-overlap-patterns)

On the first named field a failure at the half-rate successor now also requires a **primitive rational section of a marked elliptic surface**. Its Shioda height is $h-3/2$ for six distinct double overlaps and $h-1$ otherwise. The doubled section is integral even at infinity and meets the identity component at every singular fiber. Away from a specified possible $I_4$ degeneration this attains the universal lower height bound on non-torsion sections of the same surface. A marking involution exchanging the three exceptional pairs and the two distinguished sites forces two independent shortest sections; for reciprocal pairings with both fixed points in the subgroup they are orthogonal. The arithmetic ranks of these production surfaces remain open. The geometric argument is written, with exact polynomial-square checks on all three finite controls. [Height proof](four-fiber-elliptic-height.md)

For each marking the height test is an equivalence over the base prime field once the local components at the finite exceptional places are prescribed. Height $m/2$ makes the double narrow and disjoint from the zero section. Its four 2-torsion translates determine the four possible simple ordinary fibers. Their degrees force the required private sizes, and the normalized pencils explicitly reconstruct the punctured polynomials. [Converse and component table](four-fiber-elliptic-height.md#a-converse-with-finitely-many-local-component-requirements)

### One coordinate multiplier preserves every bad scalar as dimension rises

Let the two dimensions satisfy $1\le k\le K$, and let the minimum support size be $t>K$. On the same injective evaluation domain over any finite field, the worst line-MCA probability in dimension $k$ is at most the one in dimension $K$. For a single dimension step use the $q+1$ multipliers $1$ and $X+c$. On each bad witness choose a row that does not fit in dimension $k$. If two multipliers carried that row into dimension $k+1$ on the witness, both $v$ and $Xv$ would fit. Their interpolants $P,Q$ satisfy $XP=Q$ on at least $k+2$ sites, hence identically, forcing $v$ into dimension $k$. There is at most one forbidden multiplier per bad scalar and at most $q$ scalars, so a single multiplier works for the whole received pair. Iteration gives the dimension comparison. [Lean transport proof](../../../ArkLib/Research/ProximityGap/Frontier/DimensionRaiseMCA.lean) · [Background on componentwise products](https://arxiv.org/abs/1312.0022)

For $n=2^{30}$, $1565873494\le B=\lfloor p/2^{128}\rfloor\le2147483648$, let $e=\max(671088640,\lfloor B/3\rfloor)$. At every dimension $2\le K\le2^{26}$ satisfying $3e+2K\ge2n$, the first bad count is $e$ on every injective domain. Every positive interleaving width has precisely the safe real radii $0\le\delta<e/n$. Three exceptional heads give the endpoint attack in dimensions at least three. The degree-one construction handles dimension two. At the second named prime this covers all **67,108,863** dimensions from 2 through 67,108,864, including the gap above the separate low-dimension three-line theorem. The general classification and the literal named theorem passed the Lean kernel with its three standard axioms. [Threshold theorem](../../../ArkLib/Research/ProximityGap/Frontier/TerminalDimensionThreshold.lean)

### Smooth four-head ceilings in every eligible characteristic and at varying lengths

Let $n=16s$ at quarter rate or $n=32s$ at eighth rate. Assuming $s\ge2$, $n\le2^{62}$ and a positive field budget $B\le4n-28s+7$, the finite-field MCA test fails by $n-C-1$ errors at every positive width, where $C=\min(\lfloor(n+15s-6)/4\rfloor,\lfloor(4n+21s-7-B)/7\rfloor)$. The proof applies to every multiplicative coset of that length and constructs a single pair with at least $4n+21s-7C-6$ bad labels. The cubic identity follows by factoring the difference of the monic locators modulo $w^8+1$. Lean checks the root pattern, the exact residue counts and the allocation. At length $2^{30}$ the concrete eighth-rate attack applies to every positive budget below 2239758344, and the quarter-rate attack to every positive budget below 2147483651. [General proof](../../../ArkLib/Research/ProximityGap/Frontier/SmoothCosetFourHeadMass.lean) · [Integral cubic identity](../../../ArkLib/Research/ProximityGap/Frontier/SmoothCosetCubicSeed.lean)

At the first half-rate successor, **268435457 errors**, Lean bounds the actual selected scalar populations on any irreducible component of value degree two, three or four by **3940, 5756 and 7572**, respectively. The bound holds on every injective domain of size 1073741824 in characteristic greater than 116 for any such component of total scalar/value degree at most 14 and coordinate/value weight at most 2415919100. The auxiliary uses order 15, total degree 1838 and value degree 22. An exact dimension surplus at both endpoints of the component's possible weight gives an auxiliary outside its multiples. The scalar resultant contributes at most $1838b+22(14-b)$ labels in value degree $b$. The actual family theorem and the general interpolation and Hessian lemmas passed Lean with the three standard axioms. [Actual nonlinear populations](../../../ArkLib/Research/ProximityGap/Frontier/HalfSuccessorNonlinearPopulation.lean) · [Exact dimension surplus](../../../ArkLib/Research/ProximityGap/Frontier/HalfSuccessorSectionBudget.lean)

The first half-rate successor now has a kernel-checked extraction from the full bad-scalar family. On every injective domain of size $2^{30}$ in characteristic above 116, more than $2^{30}$ bad scalars at 268435457 errors force a puncture and four distinct degree-at-most-536870910 polynomials with at least 805306366 agreements each against one punctured received word. Scalar factors can be removed from the quartic because they multiply every mixed jet by the same scalar polynomial. Four large affine secants consequently cover every bad scalar. Each has at least 268435451 witnesses and 805306366 joint core sites. Their primitive collinear direction is nonconstant, so its polynomial multipliers have degree at most 536870910. The actual existence of such a list over the first named prime remains open. [Scalar-regular jet interpolation](../../../ArkLib/Research/ProximityGap/Frontier/ScalarRegularJetSurface.lean) · [Punctured list extraction](../../../ArkLib/Research/ProximityGap/Frontier/HalfSuccessorPuncturedList.lean)

The named probability implication and the domain-uniform extraction were also checked by independent export. `con-leche --verified` accepted all 34,204 transitive declarations. [Verified first-successor extraction](https://github.com/SlopDotCash/proximityprize/pull/620)

At the first half-rate successor, **1073741827** is now a kernel-checked upper bound for the full bad-scalar count. For every injective domain of length $n=2^{30}$ over a finite field of characteristic above 116, the actual MCA probability at 268435457 errors is at most $(n+3)/|F|$ at every positive interleaving width. If an over-budget family had two uncovered sites, the four large joint cores would lie in at most $n-2$ sites. Their pairwise overlaps have size at most 536870910 by polynomial separation. Equality in every two-core union bound would make their four complements inside the union disjoint, with total size greater than the union. Hence exactly one site is uncovered and it supplies at most four labels. [Finite union inequality, scalar count and interleaved probability](../../../ArkLib/Research/ProximityGap/Frontier/HalfSuccessorPuncturedList.lean)

Independent replay of the scalar-count and all-width probability bounds accepted all 33,237 transitive declarations in verified mode.

### A resultant bound for all tangent denominators

Two derivations preserving the reduced branch divisor give a written algebraic bound on the sum of the denominator degrees of the selected section tangents. One resultant charges collisions of the reduced discriminant and its coordinate derivative, and a second charges the base points of the ordinate. At the new three-head window the largest resulting nonlinear population cap is **98,657** on a sextic. This gives an independent route to the cutoff through dimension 71,582,789 using tame lifting of derivations in place of surface intersection theory. Independent kernel checks accepted 19,217 declarations for the two-resultant and residue calculations and 16,367 for the counting inequality. [Full proof and numerical bounds](logarithmic-section-heights.md)

**Tame DVR lifting inside the logarithmic section-height proof.**
Lean proves that a fraction-field derivation regular on the base with
$D\pi\in\pi R$ preserves the normalized DVR $B$ and sends its uniformizer
$u$ into $uB$. A single denominator is derived for a localization of a
finite base algebra. Lifting separable residue minimal polynomials and
differentiating $\pi=u^e v$ with $e$ invertible reduces its exponent
one step at a time. Independent verified kernel replay accepted all 10,568
declarations needed by the full local theorem. The next two theorems formalize specialization and identify the height-one local rings.
[Local Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/TameLogarithmicDVR.lean) ·
[Use in the height argument](logarithmic-section-heights.md)

**Simple-section specialization and its denominator over the original base.**
At a retained scalar $z$ the generic root algebra maps into fractions of
$k(X)[[T]]$ by the actual Hensel root on the branch $Z=z+T$. Lean constructs
a single $k[X]$-valued evaluation on a ring containing every integral
element and the generic ordinate. The scaled reciprocal $F(a)/(Y-a)$ is
integral for an arbitrary coefficient polynomial. For a base derivation
$\delta$ whose field extension preserves the integral closure the formal
conclusion is $F_Y(z,q_z)\mid F(z,a) F^\delta(z,q_z)$ in $k[X]$.
Independent kernel replay accepted 21,521 transitive declarations.
The next result reduces that preservation to the concrete local DVRs; the repeated-root site argument is formalized below. [Formal denominator theorem](../../../ArkLib/Research/ProximityGap/Frontier/NormalizedSectionSpecialization.lean) ·
[Application to tangent heights](logarithmic-section-heights.md)

**Height-one assembly on the normalized plane curve.**
For a finite separable extension of the fraction field of any Noetherian UFD,
Lean tests integrality in the actual DVRs above its prime divisors. Above
each base DVR its finite normalization is Dedekind. Intersecting its branches
and then clearing the reduced denominators of the minimal-polynomial
coefficients descends to the original base. The plane theorem derives generic
separability from the simple section and proves tangent denominator divisibility
for any compatible field derivation regular on every branch. Identifying the
ramified divisors for the two specific derivations and establishing their
branchwise regularity are the remaining local inputs. Lean also proves the
local lifting criterion for a base derivation transverse to an unramified
divisor by applying logarithmic lifting to its uniformizer multiple. Independent
kernel replay accepted 33,313 declarations for the combined plane theorem and
10,602 for unramified lifting.
[Unramified lifting](../../../ArkLib/Research/ProximityGap/Frontier/UnramifiedDerivationDVR.lean) ·
[Intersection and denominator theorem](../../../ArkLib/Research/ProximityGap/Frontier/HeightOneNormalization.lean) ·
[Height proof](logarithmic-section-heights.md)

**Both tangent coordinates at a repeated received root.**
Lean proves that the actual reduced tangent denominator is nonzero and both
tangent coordinates equal the received rows at every good agreement site,
for any multiplicity whose factorial survives in the field. The finite or
infinite field needs more elements than the value degree. The proof constructs
a good constant anchor. Clearing by the integral reciprocal gives
$h^jt=(X-x)Q$ inside the full integral closure, with $h=S(Y-L)$ and $t$ nonzero
at the site. Applying the checked repeated-derivative identity to $ht$ avoids
any local regularity requirement beyond the previously identified branch DVRs.
Independent verified kernel replay accepted all 33,355 transitive declarations.
[Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/RepeatedSectionSpecialization.lean) ·
[Argument](logarithmic-section-heights.md#ordinary-differentiation-at-a-repeated-received-root)

### Exact three-head window above rate one sixteenth

At the second prime and length $2^{30}$, a written proof extends the exact first failure **715,827,882** to every $2\le K\le71,582,789=\lceil2^{30}/15\rceil$, on every injective evaluation domain and at every positive width. It adds 4,473,925 dimensions to the independently kernel-checked range. The multiplicity-two sextic has 658 surplus coefficients. The written surface bound caps each nonlinear factor below five million labels, and any over-budget family with exactly three noncollinear large heads forces their cores to have at least $t-1$ sites. The three-head cover then leaves every outside label five agreements short. At the next dimension the strict inequality becomes equality. [Proof and verification status](three-heads-above-one-sixteenth.md)

### Predecessor at dimension one

At length $2^{30}$ and dimension one, the weighted packing theorem bounds the number of bad scalars by **2,147,483,648** at **939,524,094 errors** for every received pair over every finite field. Combined with the Lean-verified four-centre construction at the second prime, this gives a first failure of **939,524,095** there. The predecessor argument groups identical received rows into weighted points, counts pairs on lines away from heavy points, and bounds the remaining lines by disjoint light supports at each heavy point. Lean proves the packing bound and the reduction from the canonical MCA event. Independent kernel replay accepted all 46,835 transitive declarations of the production classification. The resulting theorem classifies all positive dimensions $K\le2^{26}$ at the second prime, for every injective domain and every positive width. The first failing count is 939,524,095 for $K=1$ and 715,827,882 for $2\le K\le 2^{26}$. [Complete classification](../../../ArkLib/Research/ProximityGap/Frontier/RepetitionSecondPrimeThreshold.lean) [Packing theorem](../../../ArkLib/Research/ProximityGap/Frontier/WeightedRichLinePacking.lean) [Full argument](repetition-four-center-threshold.md)

### Exact two-head probabilities across 89 million additional block lengths

At fixed dimension $k=2^{28}$ in characteristic greater than $1,968,526,676$, the exact worst-pair line-MCA probability is $2(e+1)/|F|$ on every injective domain and at every positive interleaving width whenever $402653184\le e\le447392427$ and $2^{30}\le N\le k+2e$. This gives **2,001,599,953,691,536 integer length/error pairs**, with the longest domain having $2^{30}+89,478,486$ coordinates. For $B=\lfloor |F|/2^{128}\rfloor$ in $[805306370,894784857]$, the first failing error count is $\lfloor B/2\rfloor$ whenever $2^{30}\le N\le k+2\lfloor B/2\rfloor$. Across all eligible fields this covers **4,003,200,086,340,048 integer length/budget pairs**. The safe interval consists of precisely the real radii below $\lfloor B/2\rfloor/N$. [Exact masses and first failing radii](../../../ArkLib/Research/ProximityGap/Frontier/PunctureTwoHeadWindow.lean)

The same two-head laws hold for **every dimension $2\le K\le2^{28}$**. For the probability formula, replace the length conditions by $\max(2(e+1),805306368+K)\le N\le K+2e$. For the threshold formula, apply this length condition at $e=\lfloor B/2\rfloor$. At the production length $2^{30}$ and $e=447392427$, for example, the exact numerator **894,784,856** holds for every $178956970\le K\le268435456$. This dimension extension pads the domain by $2^{28}-K$ sites before applying the uniform longer-length cap. The characteristic bound ensures enough field elements for padding. [Shortening transfer](../../../ArkLib/Research/ProximityGap/Frontier/LocatorShortening.lean)

A uniform cap $C<m$ on all bad-scalar counts at length $m$ propagates without increase to every longer length at fixed dimension $k$ and error count $e$, provided $m-e\ge k+1$. Indeed, $(m+1)C/m<C+1$, and the next count is an integer. At the original length $2^{30}$, the two-head cap $2(e+1)$ meets this strict inequality throughout the stated window. Two heads still realize the same numerator while $N\le k+2e$. The upper bound itself holds at every $N\ge2^{30}$. [Original exact curve](../../../ArkLib/Research/ProximityGap/Frontier/QuarterRateTwoRichFloor.lean) · [Two-head construction](../../../ArkLib/Research/ProximityGap/Frontier/TwoHeadLinearBudget.lean)

### Two longer domains have the same first failing error count at the second prime

At dimension $2^{26}$ over the named second prime, every injective domain of length $N=2^{30}+1$ or $N=2^{30}+2$ first fails the 128-bit line-MCA budget at **715,827,882 errors**. At every positive interleaving width the operational supremum is $715827882/N$, and a real radius is safe exactly when it is strictly smaller. More generally, write $B=\lfloor |F|/2^{128}\rfloor$. In characteristic greater than $1,744,830,589$, the first failure is $\lfloor B/3\rfloor$ at $N=2^{30}+1$ for all **89,478,484** budgets in $[2013265923,2147483648]$ with $B\bmod3\ge1$. At $N=2^{30}+2$ this holds for all **44,739,241** budgets in $[2013265926,2147483648]$ with $B\bmod3=2$. [Classification and named thresholds](../../../ArkLib/Research/ProximityGap/Frontier/OnePunctureCubicThreshold.lean)

The counting argument keeps both dimension and error count fixed. If deleting each of two distinct sites restored a joint explanation on a bad witness of size at least $k+2$, then the two polynomial pairs would agree on at least $k$ common sites and explain the entire witness. Thus a bad scalar survives at least $N-1$ of the $N$ ordinary coordinate deletions. Double counting gives $(N-1)M_N\le N M_{N-1}$ for the worst bad-scalar counts on all injective domains. Since the cubic cap at $n=2^{30}$ is strictly below $2n$, adding $r$ sites increases the cap by at most $r$ throughout $671088640\le e\le715827881$. The field-budget remainder covers this increase at the predecessor. Three locator heads give strict failure at the next error count when $2(N-k)\le3\lfloor B/3\rfloor$. [Retention theorem](../../../ArkLib/Research/ProximityGap/Frontier/OnePunctureRetention.lean) · [Three-head construction](../../../ArkLib/Research/ProximityGap/Frontier/ExceptionalHeadLocatorMass.lean)

### Four repeated parabola points at dimension one

At the second prime and length $2^{30}$, every injective evaluation domain at dimension one has at least **2,147,483,654** simultaneous bad labels at **939,524,095 errors**. This exceeds the sponsor budget by six at every positive interleaving width. For $n=8u$, place $u$ copies of each of the points $(a^2,a)$ at $a=1,2,4,8$. Use the remaining $4u$ positions for singletons at $a=16,32,\ldots,64u$. Every center–singleton join and each of the six center–center joins supplies a different label $-(a+b)$ with at least $u+1$ agreements. Their second coordinates differ, so a constant word cannot explain both rows on that support. The general prime-field bound is $(16u+6)/p$ at $7u-1$ errors for every $p>64u+8$. [Dimension-one attack](../../../ArkLib/Research/ProximityGap/Frontier/RepetitionFourCenterAttack.lean)

### Four-head sharpness over finite extensions and freely chosen domains

At length $2^{30}$ and rate $1/8$, **671,088,640 errors** is the exact first count at which four heads on some injective domain over a finite extension can exceed the integer budget $2n$. Over a finite extension of any prescribed prime field, a single word pair on a chosen domain has **2,684,354,564** distinct bad labels there. For $d=k-1\ge3$ and $h\ge1$, the construction gives $4(e+1)$ labels at $n=4d+4h$ and $e=2d+3h-1$. Three generic rational maps supply $4d$ simple double sites with mutually disjoint reciprocal label pairs. A finite-type specialization produces the extension. At length 32 and rate $1/8$ an explicit prime-field instance has **84** bad labels at 20 errors. Lean verifies the edge identities and the conversion of separated slots to literal MCA events. The generic existence proof allows the field and domain to vary. The named production prime and its smooth subgroup remain open. [Proof and scope](four-head-extension-sharpness.md) · [Lean event reduction](../../../ArkLib/Research/ProximityGap/Frontier/FourHeadExtensionSharpness.lean) · [Finite verification](../../../scripts/probes/probe_four_head_extension_sharpness.py)

The full four-head capacity also occurs over **every sufficiently large finite field** for each fixed $d,h$. A specialization with constant rational maps and disjoint split denominators gives a rational point on an étale cover ordering the six root sets. Its absolutely irreducible component admits a uniform Lang–Weil estimate. The explicit degree bound certifies the construction on **both named prime fields** for dimensions **4 through 8** and every admissible length through $2^{30}$. The domains are chosen by the construction. At length $2^{30}$ and dimension 8 the certificate gives **3,221,225,444** labels at **805,306,360** errors. The factorial bound does not certify the production eighth-rate dimension on those primes. [Field criterion and degree calculation](four-head-extension-sharpness.md#all-sufficiently-large-finite-fields-including-prime-fields) · [Numerical certificate](../../../scripts/probes/probe_four_head_extension_sharpness.py)

### A four-plus-one eighth-rate family fits below the second-prime budget at five eighths

At $e=671088640$ errors and every earlier error count, four collinear polynomial heads and a fifth transverse head at dimension $2^{27}$ carry at most **2,058,021,547** distinct selected bad scalars. This leaves **89,462,101** labels below the named second-prime budget. The proof counts each assigned scalar once for every fresh site it requires. The first two collinear heads lose all incidences at their common sites and share one slot on sites owned by a third head. At most $46/3$ units of $2^{27}$ labels remain, plus 16,385 for integer core deficits. Lean verifies the bound from the actual rich family at every injective domain, including heads of arbitrary size. A separate interpolation estimate controls labels elsewhere. [Five-head theorem](../../../ArkLib/Research/ProximityGap/Frontier/EighthFourPlusOne.lean) · [Proof](eighth-four-plus-one.md)

At **671,088,640 errors** and all earlier counts, if three heads lie on a polynomial line and a fourth is transverse, the four account for at most **2,013,265,929** selected labels on any injective domain. This leaves **134,217,719** labels below the second-prime budget. The bound holds for every assignment and requires no head-population cutoff. It removes the collinear-triple case from the four-head question at five eighths. [Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/EighthThreePlusOne.lean) · [Counting argument](eighth-four-plus-one.md#three-collinear-heads-and-a-transverse-fourth)

At **671,088,638 errors** and all earlier counts, Lean checks the full five-head bound needed for the tangent allocation. Four collinear heads with at least 20,000 selected labels each and any transverse fifth head carry at most **2,049,000,000** distinct selected bad scalars in total. The **98,483,648** remaining budget is available to the other factors. The theorem internally sorts the heads by deficit and partitions labels shared by several heads. Its hypotheses concern just the actual rich family and its five line parameters. [End-to-end five-head theorem](../../../ArkLib/Research/ProximityGap/Frontier/EighthFiveRichSafety.lean)

### Six rich heads at eighth rate force one line, with a scalar count below budget

At 679,477,248 errors, dimension $2^{27}$ and length $2^{30}$, suppose six distinct polynomial heads each carry at least 1,216 selected bad scalars. **All heads carrying at least 57 scalars then lie on one polynomial line.** The union of the heads carrying at least 156 scalars contains at most **2,147,267,140** distinct selected scalars. Raising that cutoff to 1,216 lowers the bound to **2,066,952,976**. An over-budget family at the second prime with six such heads must therefore place at least **216,509** scalars outside the first union and **80,530,673** outside the second. The result holds for every field and injective domain at these parameters. It leaves open families with fewer rich heads or enough scalars on smaller heads. [Lean count and collinearity theorems](../../../ArkLib/Research/ProximityGap/Frontier/EighthCollinearOutlier.lean)

For a collinear cluster with primitive polynomial direction of degree $h$, any two distinct cluster cores overlap on at most $d-h$ sites, where $d$ bounds the head degrees. One transverse head meets the entire cluster union on at most $d+h$ sites. Consequently five collinear heads and one outside head with all cores of size at least $c$ satisfy $13c\le3n+13d$. Four collinear heads and an outside head satisfy $5c\le n+7d$. In particular, at $5/8$ errors a five-head configuration with four collinear heads, one outside head and five saturated cores of size $402653183$ is impossible by two units of degree. [Primitive overlap and saturated-core bounds](../../../ArkLib/Research/ProximityGap/Frontier/EighthCollinearOutlier.lean)

### Five rich heads at the second-prime quarter and eighth predecessors

At **553,648,128 errors** and quarter rate, any five polynomial heads carrying at least **119** selected labels each contain a collinear triple. At **679,477,248 errors** and eighth rate, any five distinct heads carrying at least **1,216** selected labels each contain a collinear four-subset. If three rich eighth-rate heads already lie on a line, at most one rich head may lie outside it. These conclusions hold for every production-length injective domain and use the full Reed–Solomon degree on each head. Summing the ten triangle determinants gives $5\sum C_i\le7n+20d$ in general position. Summing the five quadratic four-head minors gives $3\sum C_i\le3n+20d$ whenever each quartet contains a noncollinear triple. Here $C_i$ are joint-core sizes and $d=k-1$. The scalar packing inequality converts core size to population. [Lean incidence and population bounds](../../../ArkLib/Research/ProximityGap/Frontier/FiveHeadTrianglePacking.lean)

### A noncollinear four-cubic attack lowers the second-prime quarter-rate ceiling

At **553,648,129 errors** the second designated domain at rate one quarter has a single received pair with **2,214,592,518** distinct bad labels, exceeding the budget by **67,108,870**. This improves the previous kernel-checked upper bound by **11,983,725** errors. Four planar cubics on the sixteenth-root quotient have twelve disjoint pair-coincidence sites, with three noncollinear values at each occupied pair site and four in general position elsewhere. Six double fibers per head and a common locator give at least **520,093,694** defining coordinates per head. The characteristic-specific slope and overlap tables are verified over the literal second prime. Lean verifies the mass for every positive width throughout dimensions 268,435,456–520,093,694. [Noncollinear quarter-rate theorem](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimePlanarQuartet.lean) [Construction](second-prime-four-noncollinear-cubics.md) · [Exact verifier](../../../scripts/probes/probe_second_prime_four_cubics.py)

The quarter-rate witness now works on every length $64m$ multiplicative coset. At every dimension from $16m$ to $31m-2$, it gives $132m+6$ simultaneous bad labels at $33m+1$ errors whenever the field separates the labels. For lengths through $2^{62}$ a positive sponsor budget guarantees separation. At production length this gives the 553,648,129-error ceiling on every such coset with budget below 2,214,592,518. The four triangle determinants split into products of the six pair locators over every field with a primitive sixteenth root. [Uniform coset theorem](../../../ArkLib/Research/ProximityGap/Frontier/SmoothPlanarQuartetCoset.lean) · [All-characteristic factorization](../../../ArkLib/Research/ProximityGap/Frontier/SmoothPlanarQuartetSeed.lean)

At the predecessor, **553,648,128 errors**, four heads of the common-locator construction can account for at most **1,937,768,452** bad labels on any received pair. More generally, write $n=64m$. Outside a set $R$, suppose the four polynomial heads arise from a common pointwise injection of four residual planar heads of degree $d$, with three noncollinear and the fourth distinct. If $3|R|+4d+5\le60m$, Lean proves $2|G|\le231m+8$ for every set $G$ of bad labels decoded on those four heads at $33m$ errors. This shows the construction is sharp within this class. The unrestricted endpoint still requires ruling out other decodes. An exhaustive finite screen also excludes the direct antipodal degree-seven extension with opposite multiplicities $7,6,1$ on the thirty-second roots at the second prime. [Four-head predecessor cap](../../../ArkLib/Research/ProximityGap/Frontier/FourHeadCommonRootObstruction.lean) · [Antipodal search and transfer](second-prime-four-noncollinear-cubics.md#the-antipodal-degree-seven-extension)


### Both named production primes at length 32: no odd pencil, no 4-cycle, list size three at radius 9

The exhaustive fingerprint search of "Exact budget-three rate-half list threshold at length 32 over a 130-bit prime field" was repeated on $\mu_{32}$ inside each named production field ($p_1=365375409332725729550921208179070755120141565953$ and $p_2=730750818665451459101842416358141509841924915201$). The 2-Sylow subgroups have orders $2^{36}$ and $2^{30}$; the search sorts on two coordinates and tests the remaining four, and every hit is then decided exactly modulo $p$.

* Degree-7 three-split pencils: **none** at either prime (0 hits over all 52819 normalized 7-sets).
* 4-cycle vertex condition: exactly **33** solutions at each prime, all exact, all with both 8-sets invariant under $x\mapsto-x$. These are the characteristic-zero 33.

So over both named fields the rate-half code on $\mu_{32}$ has at most three codewords in every ball of radius 9, by the same characteristic-free pattern reduction. This is the length-32 instance of the statement that the first-prime half-rate left endpoint needs at length $2^{30}$ (no three-split pencil of degree $n/4-1$ on the smooth subgroup). It is evidence at the named primes, at a length where exhaustion is possible. It is not the production statement.

**No exceptional prime seen in the large-odd-degree range.** Theorem A excludes three-split pencils of odd degree $m\ge5$ with $3(m-2)>n/2$ in characteristic zero. At length 16 the only split prime with a degree-5 pencil is 17, where $\mu_{16}=\mathbb F_{17}^\times$. At length 32 an exact meet-in-the-middle count gives **zero** pencils of degree 9 and of degree 10 at $p=97$, the smallest split prime, and zero of degree 10 at $p=193$; a run over 25 primes up to 2753 is in progress. By contrast, low degrees 2 to 4 have many non-liftable pencils at primes of this size. **Correction to the reading of this census.** The zeros at degree 9 and 10 are what plain counting predicts and carry no evidence of extra rigidity: up to symmetry there are about $10^{14}$ colourings of $\mu_{32}$ into three 9-sets and about $7\cdot10^{12}$ into three 10-sets, against $97^{8}\approx8\cdot10^{15}$ and $97^{9}\approx8\cdot10^{17}$ possible values of the $m-1$ independent ratio conditions. The same count gives at most $4^n$ colourings against $p^{n/4-2}$ at degree $n/4-1$, so for $n\ge256$ no split prime is expected to carry a non-liftable pencil. The census was stopped after $p=97$ (degrees 9, 10) and $p=193$ (degree 10). Counting is not a proof for any single prime, and averaging over primes cannot help at production length, since the $4^n$ colourings vastly outnumber the split primes below $2^{256}$.

Reproduce: build the table with `probe_mu32_modp_fingerprint_table.py`, then `./modp tab.txt 7 7 9` (expect `hits=0`) and `./modp tab.txt 7 8 9` (expect `hits=33`), followed by `probe_mu32_modp_ratio_verify.py P 32 cycle FILE`. The small-prime counter is `scripts/probes/probe_small_prime_pencil_mitm.cpp`, run as `./mitm table 9 5` on a table from `probe_small_prime_dlog_table.py`; at length 16 it reproduces the census counts (1822, 510, 2 at $p=17$; 18, 27, 0 at $p=97$; 7, 23, 0 at $p=7681$).

For the first named prime at half rate, Lean now proves that failure at **268435457 errors** is *equivalent* to existence of a puncture and four distinct degree-at-most-536870910 messages within 268435457 errors of one punctured word. The equivalence holds at every positive interleaving width. In the reverse direction each of the four error sets gains the polynomial value at the hole as an extra symbol. Each augmented set has 268435458 elements and each pair meets at most once. Their union has at least **1073741826** symbols, which give distinct actual bad scalars for one received pair. Existence of the punctured list over the production field remains open. [Four augmented error sets](../../../ArkLib/Research/ProximityGap/Frontier/PuncturedFourWordLabels.lean) · [Full sponsor-event equivalence](../../../ArkLib/Research/ProximityGap/Frontier/HalfSuccessorListEquivalence.lean)

The same punctured-list criterion is equivalent to the first named operational supremum being exactly $268435457/1073741824$ at each positive width. A safe successor would advance the floor by another Hamming step, and a failing successor matches the established predecessor floor. The constructor and both named equivalences replayed independently with 40,647 declarations accepted in verified mode. [Operational equivalence and independent verification](https://github.com/SlopDotCash/proximityprize/pull/639)

### Lean check of the class-count step in the odd-pencil exclusion

`ProximityGap.DyadicOddPencil.three_odd_sets_one_class` in [DyadicOddPencilCount.lean](../../../ArkLib/Research/ProximityGap/Frontier/DyadicOddPencilCount.lean) formalizes the combinatorial part of Theorem A of the [dyadic list-three note](dyadic-radius-successor-list-three.md). On a finite set with a fixed-point-free involution and an invariant two-valued class function, take three pairwise disjoint sets of the same odd size $m\ge5$ such that three points of one set in a class force the other two to be symmetric on the opposite class. Then one class contains all but at most two points of each set, hence has at least $3(m-2)$ points. With classes of size $n/2$ this is the contradiction $3(m-2)\le n/2$. The file reports only `propext`, `Classical.choice`, `Quot.sound`.

Together with the earlier Fourier lemma, Lean now covers both internal steps of Theorem A. The forcing hypothesis is still an assumption in Lean: deriving it from a polynomial pencil needs the multiplicative independence of the cyclotomic numbers $1-\zeta^r$ in characteristic zero, which is cited and not formalized. The statement remains a characteristic-zero one and does not address the named prime fields.


## Nonlinear interpolation factors carry a bounded number of sections

### The Hodge-index incidence bound

Over an algebraically closed field of characteristic above $(2b-2)a+1$, let $F(X,\Gamma,Y)$ be irreducible of value degree $b\ge2$, coordinate degree $a$, scalar degree $h_\Gamma$ and total scalar/value degree $h$. Polynomial sections $(\gamma,P)$ with distinct scalars meet the received lines that are simple on $F$ in at most
$$16\,b^2(a+1)(h_\Gamma+1)(h-1)$$
points in total. On the resolved normalization of the surface, a section is a smooth rational curve $C$ in a fibre of the scalar projection with $C^2=-R\cdot C$, where $R$ is the ramification divisor over the coordinate/scalar plane. A simple received line $\Lambda$ is a component of a fibre of the coordinate projection with $-\Lambda^2\le h-1$. The Hodge index theorem on the classes orthogonal to a scalar fibre gives $R\cdot C\ge(1-1/b)^2m/(h-1)$ for a section through $m$ such lines. Riemann–Hurwitz on the branch curve bounds the sum of $R\cdot C$ over sections with distinct scalars by four times the product of the two branch degrees. The written proof cites the Hodge index theorem, Mumford's pairing on a normal surface, adjunction and Abhyankar's lemma. [Written proof](section-incidence-hodge-index.md)

For the terminal cubic of weight at most 290805098 at the second named prime the bound is **at most 360,973 sections**, and 734,604 for the quartic of weight at most 302954072. The exact threshold there has since been proved in Lean by the polar route with the cap 1,200,005,270; the present count is an independent written argument for the same step.

A core site where $F(x,\Gamma,Y)=f_b(x,\Gamma)(Y-\ell_x(\Gamma))^b$ forces every section whose scalar is not a root of $f_b(x,\cdot)$ to agree there. If there are $u>d$ such sites, all but $3h_\Gamma u/(u-d)$ sections lie on one affine head, and at most $h$ scalars of an irreducible nonlinear $F$ lie on a head. This step is elementary. At every other core site the section crosses a reduced fibre component of degree $\lambda<b$ over the vertical line, whose self-intersection is at least $-(b-\lambda)\lambda\beta_X$ by adjunction on the normal surface. This gives a population bound with no hypothesis on weight or interpolation multiplicity, of order $b^6h^2(a+n)/(t-d)$. The count is of incidences and cannot be replaced by a count of sections: $F=(Y-A-\Gamma B)^2-c(\Gamma)M(X)^2$ with $\deg M\le d$ has a section for every scalar.

### Tangent heads: a sharper bound below the Johnson radius

For a simple section $(\gamma,P)$ put $V=-F_\Gamma(X,\gamma,P)/F_Y(X,\gamma,P)$ and $R=P-\gamma V$. On a model where $(X,Y)$ is a morphism to the Hirzebruch surface, $V=s_2/s_1$ with $\deg s_1\le c$ and $\deg s_2\le d+c$, where $-c$ is the self-intersection of the section. At every agreement site where the section crosses the received line at an étale point of the normalization, $(R,V)$ takes the received values $(u_0,u_1)$. This holds at simple, multiple and totally ramified sites alike, and at most $c$ agreement sites of a section fail it. The sum of $c$ over sections with distinct scalars is at most
$$C^*=4\beta_X\beta_\Gamma+b\bigl(W(h-b)+h(W-bd)\bigr),\qquad\beta_X=(2b-2)h_\Gamma+1,\ \beta_\Gamma=(2b-2)a+1 .$$
Two sections whose regular agreement sets share more than $d+c+c'$ sites have the same pair $(R,V)$, and then $V$ is a polynomial of degree at most $d$ and both lie on one affine head. For cut-offs $\bar c,\bar n$ with $t'=t-\bar n-\bar c$, $d'=d+2\bar c$ and $t'^2>nd'$, a packing count bounds any family of sections with $t$ agreements and distinct scalars by
$$(4b-2)h_\Gamma+1+\Bigl\lfloor\frac{C^*}{\bar c+1}\Bigr\rfloor+\Bigl\lfloor\frac{hn}{\bar n+1}\Bigr\rfloor+h\Bigl\lfloor\frac{n(t'-d')}{t'^2-nd'}\Bigr\rfloor .$$
The argument uses the ramification budget but not the Hodge index theorem. It is a written proof. [Theorem D](section-incidence-hodge-index.md#a-second-route-below-the-johnson-radius-tangent-heads)

**Values.** At the terminal second-prime cubic and quartic the bound is **48,038** and **99,313**. At the first named prime and rate $1/4$, at 480946858 errors, polynomials of value degree at most six, total scalar/value degree at most 23 and weight below $3t$ outnumber the conditions for vanishing to order three along every received line. For an irreducible factor of value degree $2,3,4,5,6$ of such an interpolant the bound is **56,175, 176,645, 374,183, 648,789 and 1,000,463** sections. In the bracket $[447392428,480946859]$ every bad label outside a set of about $10^6$ therefore has its witness on one of at most six affine heads, and a nonlinear factor of value degree $b$ leaves at most $6-b$ heads.

**Limits.** This does not give the exact first-prime quarter-rate threshold. The three-head witness exceeds the budget by two at 480946859 errors, so a matching safety proof needs the head count to within less than the factor error, or a statement that excludes extra sections when three heads are nearly full. The constant grows like $b^2h\,W/(\theta n)$ with $\theta$ at most about a third of $t^2/n^2-d/n$. I found no parameters at which it improves the current second-prime floors at rates $1/2$, $1/4$ and $1/8$, where that slack is near $0.02$ and the required value degree is above thirty. It says nothing beyond the Johnson radius.

**Checked.** Lean derives the Bessel inequality from a bilinear form that is nonpositive on the complement of the fibre class, with all intersection numbers as hypotheses, and checks the counting step for totally ramified sites, the packing step, and every integer above, including the two Johnson-type conditions. All declarations use only the three standard axioms. The exact probe verifies the lattice inequalities on the quartic del Pezzo surface, the interpolation count with least degree 23, and all integers; it passes 780 explicit checks. [Lattice and packing steps](../../../ArkLib/Research/ProximityGap/Frontier/HodgeSectionLattice.lean) · [Population arithmetic](../../../ArkLib/Research/ProximityGap/Frontier/HodgeSectionIncidence.lean) · [Exact probe](../../../scripts/probes/probe_section_incidence_hodge.py)

### Lean check of the 4-cycle contradiction

`ProximityGap.DyadicFourCycle.four_cycle_false` in [DyadicFourCycleCount.lean](../../../ArkLib/Research/ProximityGap/Frontier/DyadicFourCycleCount.lean) formalizes Section 4 of the [dyadic list-three note](dyadic-radius-successor-list-three.md). Four pairwise disjoint sets of one odd size $q\ge5$ and four overlap sites fill both classes of a fixed-point-free involution ($2q+2$ points per class). If three points of $Q_j$ in a class force both neighbour sets of vertex $j$ to be symmetric on the other class, the hypotheses are contradictory. The proof derives 32 parity, two-special and two-owner implications from the sets and feeds them to an arithmetic lemma proved by 256 cases of `omega`. A brute-force check of the same arithmetic model finds it infeasible for $q=5,\dots,13$ and feasible at $q=3$, so the bound $q\ge5$ is sharp; the note's hand proof assumed $q\ge7$. Only `propext`, `Classical.choice`, `Quot.sound`.

Lean now covers the Fourier lemma, the odd-pencil class count and the 4-cycle contradiction. The pattern classification, the cyclotomic-unit step and the assembly into the list bound remain written. All of this concerns characteristic zero.


### Sixteen-site quarter-rate four-head overruns are excluded at both named primes

At eight agreements on the order-sixteen domain, exceeding 32 represented bad labels would force four seven-site cores and exactly two double sites per edge of the four heads. Every signed-minor layout in this class has a two-dimensional scalar spline kernel after subtracting head zero. The exact label census over all 24 singleton assignments gives a maximum of **22** at each named prime and at 65537. Of the 32,256 weighted assignments, 29,184 yield 16 directions, 2,048 yield 21, and 1,024 yield 22. At characteristic 97 the maximum is **32**, attained by 1,536 of 43,008 assignments. A common shear and direct witness checks turn the projective counts into finite bad labels. The generic inventory also holds over the complex numbers and every splitting prime above $432000^8$.

On the order-32 subgroup, at both named primes and at 65537, the separate degree-seven probe excludes all saturated noncollinear quartets whose pair labels admit a faithful order-four rotation or Klein four action. This covers all four faithful Klein four vertex actions and both reflection classes. A layout with no such symmetry remains open. These small-domain results do not certify a production list bound. [Proof, counts and replay commands](quarter-sixteen-splines.md)

The order-32 four-head exclusion now covers **all** saturated configurations over both named prime fields and characteristic zero. Each named field passes an exact bounded cyclotomic-unit check with 2,825,761 products per half, lifting every vanisher-ratio comparison on the subgroup. Across 9,300 affine orbits of a largest side, complete ternary kernel enumeration yields 57 first pairs, 1,886 oriented layouts and only two layouts satisfying all six necessary ratios. Both preserve all labels under the antipode, impossible for degree-seven rank-two heads. This also covers zero-size edge strata. [Proof and enumeration](quarter-mu32-unit-sieve.md) · [Two-center reflection in Lean](../../../ArkLib/Research/ProximityGap/Frontier/DyadicTwoCenterReflection.lean)

At order 64, every vanisher-ratio comparison on either named prime field now lifts to the complex roots. Exact lattice enumeration examines 1,025 and 97,043 vectors respectively; the only true bounded unit relation is zero. Consequently neither named order-64 subgroup supports the saturated four-head quarter-rate configuration. The exact maximum half-rate list size at **17 errors is three** on both domains, at every positive interleaving width. The order-32 transfer gives the same maximum at nine errors. [Transfer and list derivation](mu64-unit-lattice-transfer.md) · [Exact verifier](../../../scripts/probes/probe_mu64_unit_lattice.py) · [General Lean exponent bound](../../../ArkLib/Research/ProximityGap/Frontier/DyadicUnitExponentBound.lean)

At **order 128**, every vanisher-ratio equality between two sites in **either named prime field** lifts to the complex points with the same exponents, for all disjoint supports. The full logarithm certificates and two exact, differently based enumerations of all 128 displacement ellipsoids found only their origins. This excludes saturated rank-two quarter-rate quartets at 64 errors and proves the exact maximum half-rate list size is **three at 33 errors**, at every positive interleaving width. At order 256 a Minkowski volume calculation proves that the single-comparison ellipsoid already contains a nonzero exponent relation at squared radius 74 for either prime. The energy and volume arithmetic passed independent verified kernel replay of 5,843 declarations. [Derivation and scope](mu128-unit-ellipsoid-transfer.md) · [Exact verifier](../../../scripts/probes/probe_mu128_unit_ellipsoid.py) · [Full-field unit logarithms](../../../scripts/probes/mu128_unit_logs.json)

At **order 256**, both named fields have explicit disjoint degree-62 locators whose ratio is constant on four even test sites and separates over every primitive complex root. The first and second examples have 58 and 60 odd support sites, respectively, whose antipodes leave their support. Lean verifies the named roots, all four finite values, the disjoint supports, odd-site failures and complex separation using auxiliary prime 257. Pullback to each production length $2^{30}$ gives a modular-only ratio equality on **16,777,216 sites** between two locators of degree **260,046,848**, strictly below $2^{28}-1$. These are counterexamples to the individual ratio-transfer step. The shared six-row saturation problem remains open. [Proof, literal data and scope](mu256-actual-locator-counterexamples.md) · [Lean verification](../../../ArkLib/Research/ProximityGap/Frontier/Order256LocatorCounterexamples.lean) · [Independent integer calculations](../../../scripts/probes/probe_mu256_locator_counterexamples.py)

On each named order-256 subgroup, relative to the designated primitive root, **nine consecutive exponent evaluations determine a monic locator up to scale** away from its support. A different sufficient pattern is five consecutive sites together with their antipodes. At order 128, five consecutive sites determine even a signed locator whose weights have absolute value at most two. Ten separate congruence-lattice checks across the two primes eliminate both reflection sectors and the antipodal remainder. The five ordinary consecutive site problem at order 256 and the full production saturation problem remain open. [Arguments and scope](mu256-nine-centres.md) · [Finite certificate](../../../scripts/probes/probe_mu256_locator_windows.py) · [Lean reflection and norm identities](../../../ArkLib/Research/ProximityGap/Frontier/DyadicLocatorReflection.lean)

On either named order-256 domain, at most **eleven antipodal pairs** outside the supports of an asymmetric monic locator quotient can satisfy $R(x)=R(-x)$, even with different values on different pairs. Four pairs forming a parallelogram already force both supports to be antipodal. A three-term progression gives an antireflection; counting repeated distances gives the global cap. The finite certificate covers 12,034 congruence lattices. For a hypothetical three-fiber degree-63 pencil, at least 28 antipodal pairs must carry different fiber labels. [Proof and sharp scope](mu256-antipodal-collisions.md) · [Finite certificate](../../../scripts/probes/probe_mu256_paired_centers.py) · [Lean counting theorem](../../../ArkLib/Research/ProximityGap/Frontier/DyadicPairedCenterDensity.lean)

## The odd-redundancy spike and its parity endpoint

On any injective domain in any finite field of size $q$, write $n=k+2h-1$, with $h\ge4$ and $3\le k\le n/3$. The exact MCA error at every $e\le h-2$ is $(e+1)/q$. At $e=h-1$ the numerator lies between $h$ and $h+(h\bmod2)$, so it is exactly $h$ for even $h$. The power-two apolar count specializes at this step to $\max(h,2(\lfloor(h-1)/2\rfloor+1))$. Consequently, at any reciprocal-integer tolerance with integer budget $B\le2h+1$, the first failing index is $\min(B,h)$ except possibly when $B=h$ is odd. This classification covers all positive interleaving widths and does not assume symmetry of the domain. [Upper and lower bounds and arbitrary-domain budget classification](../../../ArkLib/Research/ProximityGap/Frontier/OddRedundancyApolar.lean)

### Arbitrary-center list bounds below Johnson on the large-period domain

At length 1024 in the 237-bit spectral witness field, every received word meets the 128-bit list budget at 702, 479, 315 and 191 agreements at the four sponsor dimensions. The improvement over strict Johnson is 22, 32, 46 and 63 coordinates. Conditioning agreement blocks on an exact intersection with a sampled subset, bounding both coordinate blocks by Cauchy–Schwarz and counting the samples works at every interleaving width. On its order-128 subdomain the half-rate budget holds at 67 agreements and fails at 65. At 66 agreements Lean constructs more than the budget of abstract blocks obeying the pairwise intersection cap. Deciding this last Hamming step for the prime field requires further information about the code or evaluation sites. Independent verified replay accepted 26,826 transitive declarations across the upper bounds and support obstructions. [Proof and exact parameter table](agreement-slice-packing.md)

### Squaring the evaluation domain attains the odd-redundancy endpoint

Let the even length be $n=k+2h-1$, with odd $h\ge 3$ and $k\ge3$. On every smooth finite-field domain, a degree-two map sends pairs of sites onto a quotient of length $n/2$. At dimension $(k+1)/2$ the quotient admits $h+1$ bad scalars at $(h-1)/2$ errors. Pulling back preserves all these bad events at dimension $k$ and $h-1$ errors. Combined with the apolar upper estimate, the exact numerator at this step is $h+1$ whenever $h\ge4$ and $3k\le n$. More generally, a degree-$m$ polynomial with complete fibers transfers a dimension-$b$ witness to every dimension $K$ satisfying $(b-1)m<K\le bm$. [Pullback theorem](../../../ArkLib/Research/ProximityGap/Frontier/FullFiberMcaLift.lean) · [Square construction](../../../ArkLib/Research/ProximityGap/Frontier/OddRedundancySquareLift.lean)

### Every faithful order-four affine exponent symmetry is excluded for a saturated complex 32-site quartet

The full group of 512 affine permutations of exponents modulo 32 includes cyclotomic Galois automorphisms. Its order-four subgroups have five cyclic and six Klein four conjugacy classes. For each cyclic class and each of the four vertex embeddings of each Klein class, a direct 24-column rank screen at 65537 excludes every invariant layout with four singleton holes and the required opposite-edge populations. A complex rank-two spline space would specialize to one of dimension at least two, contradicting this screen. The conclusion also holds at all splitting primes larger than $2^{736}$. The direct named-prime exclusions from the preceding entry cover the geometric order-four groups. Nonfaithful Galois actions and asymmetric quartets remain open. [Argument and exact replay](quarter-sixteen-splines.md#affine-exponent-symmetries-over-the-complex-numbers)

### A saturated 32-site complex quartet has at most two affine exponent symmetries

The census now includes nonfaithful vertex actions. After excluding geometric involutions in the label kernel, 22 cases remain. Their 142 rank-screen survivors reduce to 16 affine and vertex orbits. For each orbit the verifier exhibits a fixed triple collinear at zero and certifies that statement over the complex numbers by checking all sixteen primitive roots in a 64-bit splitting field. A saturated face would already have fourteen nonzero roots, so this extra zero rules out the layout. Combined with the faithful census, this bounds the full vertex-compatible affine exponent stabilizer by two. The obstruction also holds for splitting primes above $2^{736}$. No asymmetric layout has been excluded. [Proof and replay](quarter-sixteen-splines.md#the-full-affine-stabilizer-has-order-at-most-two)

## Both redundancy parities have one smooth prime-field threshold formula

Let $n\ge65536$ be even, $2\le k\le n/3$, and let $h=\lceil(n-k)/2\rceil$. On every smooth $n$-site prime-field domain, write $B=\lfloor p/Q\rfloor$ for $Q\ge2$. Through the two-head interval specified by the agreement test above, the first failing count is $\min(B,\max(h,\lfloor B/2\rfloor))$, except that it is $h-1$ if $n-k\equiv1\pmod4$ and $B=h$. Every positive interleaving width has exactly the open real interval below that first failing radius. At $e<h$ the worst numerator is $e+1$, with one additional label at $e=h-1$ if $n-k\equiv1\pmod4$. At and above $h$ it is $\min(p,2(e+1))$ while the interpolation bound applies. Equality $3k=n$ is included. On any smooth even-length finite-field domain satisfying the odd-redundancy assumptions, the exceptional budget already fails at $h-1$ without a large-length hypothesis. [All dimensions and both parities](../../../ArkLib/Research/ProximityGap/Frontier/SmoothParityThreshold.lean) · [Odd-redundancy mass and threshold](../../../ArkLib/Research/ProximityGap/Frontier/OddSmoothPrimeThreshold.lean) · [Two-to-one witness lift](../../../ArkLib/Research/ProximityGap/Frontier/OddRedundancySquareLift.lean)

## Dense arbitrary domains attain the odd predecessor

Let $n=k+2h-1$ with odd $h\ge3$. If the prescribed domain contains $h+1$ disjoint pairs with the same coordinate sum $c$, the worst MCA numerator is at least $h+1$ at $h-1$ errors. The quadratic $X(c-X)$ has one two-point fiber on each pair. A two-head attack downstairs lifts to these fibers, and a common locator extends it to the original domain. Counting all $n(n-1)$ ordered off-diagonal pairs guarantees such a sum on every domain whenever $2hq<n(n-1)$, for a finite field of size $q$. At $3\le k\le n/3$ and $h\ge4$, the apolar bound makes this exact. All 54,001-site domains in $\mathbb F_{65537}$ at dimension 10,312 and tolerance $1/3$ therefore first fail at 21,844 errors, at every positive width. This length does not divide the multiplicative group order. [Finite-domain proof and exact Fermat-field example](../../../ArkLib/Research/ProximityGap/Frontier/DenseOddRedundancy.lean)

### First-order hidden derivatives and proper received-site cuts beyond Johnson

On every length-128 domain, dimension 32 and agreement 62 admit a first-order symbolic certificate for every received pair. Lean verifies a surplus of twenty columns and height at most 11,264. Some pairs simultaneously admit an ordinary jet interpolant, and some have trivial ordinary kernels at all cutoffs. On every domain and every literal MCA subfamily of more than `n−t+1` scalars, Lean now proves that a received hyperplane cuts the family properly while retaining fraction at least `(t−d)/(n−d)`. Applied to Jeronimo's coefficient-space cover, Bézout induction gives the written bound `|E|+Δ(n−t+1)((n−d)/(t−d))^r` at differential order `r`. For order one the cuts produce ordinary surfaces for the retained subfamilies. A sufficiently small explicit coefficient-space cover for the sponsor parameters remains open. [Arguments, formal endpoints and primary sources](hidden-derivative-agreement-cuts.md)

The ordinary jet obstruction persists in every received direction sharing an obstructed intercept. On every length-128 prime-field domain, Lean constructs a separated pair carrying **128 actual MCA-bad scalars** at dimension 32 and agreement 62, strictly above the one-head cap of 67. Two polynomial heads meet at distinct site-dependent scalars; neither received intercept is jointly explainable on the other block plus the crossing site. A separate 67-scalar construction covers finite fields with no off-domain point. A written 30-fresh-site construction has both kinds of interpolant and 30 bad scalars. [Constructions](hidden-derivative-agreement-cuts.md#two-kinds-of-interpolation-at-length-128) · [Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/DirectionalJetObstruction.lean)

On **every length-1024 domain in the 237-bit spectral-witness field**, Lean proves actual worst-pair `epsMCA ≤ 2⁻¹²⁸` through **318, 545, 698 and 802 errors** at half, quarter, eighth and sixteenth rate. These are 18, 32, 35 and 32 steps beyond strict Johnson. The four explicit symbolic certificates feed canonical ArkLib’s retained-squarefree recovery. Full-agreement recovery restricts to every purported bad support. Lean verifies this bridge, the exceptional scalar counts and the named field budget end to end. The note also gives a direct Taylor and proper-cut derivation of quadratic growth already present in the canonical finite-length theorem. [Proof, exact counts and Lean endpoints](hidden-derivative-agreement-cuts.md#an-arbitrary-domain-bound-in-the-237-bit-spectral-witness-field)

### Half-distance at general lengths and the parity transition on a smooth 157-bit field

For even redundancy $n=k+2h$ on any finite-field evaluation set, with $h\ge4$ and $2\le k\le2h+4$, the exact bad-scalar probability is $(e+1)/q$ through $e=h-2$. At $h-1$ errors the numerator lies between $h$ and $3\lceil h/3\rceil$. For $B=\lfloor q/Q\rfloor\le 2h+1$, the first failing count is $\min(B,h)$ except possibly when $h\le B<3\lceil h/3\rceil$. There it is one of $h-1,h$, determined by the endpoint probability. The result includes all positive widths and all reciprocal-integer tolerances. [Finite cubic bounds and operational classification](../../../ArkLib/Research/ProximityGap/Frontier/CubicHalfDistancePlateau.lean)

The prime $p=240518169179\cdot2^{119}+1$ has 128-bit budget 469,762,049 and an explicit subgroup of order $2^{30}$. At that length the four prize dimensions, in decreasing rate order, first fail at **268,435,456**, **402,653,184**, **469,762,048** and **469,762,049** errors on every embedding. On every smooth embedding the adjacent dimensions **134,217,726** and **134,217,727** have first failures **469,762,049** and **469,762,048**. This one-step difference realizes the odd-redundancy exception immediately below the one-eighth prize dimension. Lean checks the prime, subgroup, exact thresholds and real safe intervals. [Prime field and six cutoffs](../../../ArkLib/Research/ProximityGap/Frontier/SmoothParityPrime157.lean)

### Lean: from the reflection equations to antipodal symmetry of the two sets

`ProximityGap.DyadicParity.symmetric_on_other_class` in [DyadicParityLemma.lean](../../../ArkLib/Research/ProximityGap/Frontier/DyadicParityLemma.lean) now states Lemma 2 of the [dyadic list-three note](dyadic-radius-successor-list-three.md) for actual sets. On $\mathbb Z/2^{e+1}$ with $e\ge1$, let $\alpha,\gamma$ be disjoint and let $f^-$ be the antipodal difference of $\mathbf 1_\alpha-\mathbf 1_\gamma$. If three distinct points $x$ of one parity class satisfy $f^-(x+i)+f^-(x-i)=c_i$ for all odd $i$, then $\alpha$ and $\gamma$ are both closed under $y\mapsto y+2^e$ inside the other parity class. The proof restricts $f^-$ to that class and applies the kernel-checked Fourier lemma. Standard axioms only.

This removes one assumption from the Lean chain: the forcing hypotheses of `three_odd_sets_one_class` and `four_cycle_false` are exactly the conclusion of this theorem. What Lean still assumes is equation (2.1) itself, which comes from the multiplicative independence of $1-\zeta^r$ in characteristic zero. The pattern classification and the final assembly are also still written. None of this addresses the named prime fields.

### Lean: Theorem A composed on $\mathbb Z/2^{e+1}$

`ProximityGap.DyadicOddPencil.odd_triple_bound` in [DyadicOddPencilExclusion.lean](../../../ArkLib/Research/ProximityGap/Frontier/DyadicOddPencilExclusion.lean): for $e\ge1$, three pairwise disjoint subsets of $\mathbb Z/2^{e+1}$ of the same odd size $m\ge5$ that satisfy the reflection equations (2.1) in all three roles obey $3(m-2)\le2^e$. So with $n=2^{e+1}$ no such triple exists when $3(m-2)>n/2$, which is Theorem A of the [dyadic list-three note](dyadic-radius-successor-list-three.md) with (2.1) as its only hypothesis. The file composes the set-level parity lemma with the class-count theorem and proves that each parity class has $2^e$ elements. Standard axioms only; checked against privately built oleans of its two imports, not by a full `lake build`.

The hypothesis (2.1) is where characteristic zero enters (independence of the $1-\zeta^r$). It is false in general modulo a prime, so this theorem does not transfer to the named fields.

### Lean: the 4-cycle exclusion composed on $\mathbb Z/2^{e+1}$

`ProximityGap.DyadicFourCycle.four_cycle_refl` in [DyadicFourCycleExclusion.lean](../../../ArkLib/Research/ProximityGap/Frontier/DyadicFourCycleExclusion.lean): for $e\ge1$, four sets of one odd size $q\ge5$ and four overlap sites in $\mathbb Z/2^{e+1}$, with $2q+2$ of these points in each parity class, cannot satisfy the reflection equations (2.1) at all four vertices of a 4-cycle. It feeds the set-level parity lemma into `four_cycle_false`. Standard axioms only; checked against privately built oleans of its imports.

Both exclusions used by the [dyadic list-three note](dyadic-radius-successor-list-three.md) are now Lean theorems whose mathematical hypothesis is (2.1). Still written only: the classification of overlap patterns, the passage from four close codewords to (2.1) through vanisher ratios and cyclotomic units, and the class counts from the partition. The result remains a characteristic-zero one.

### The 32-site affine stabilizer bound now holds directly at both named primes

The GMP replay uses the sponsor generator at each prime and normalizes placements only by domain rotations, inversions, and vertex relabellings. All 29 faithful affine exponent cases have incidence rank at least 23. Each prime has 188 representative records in the 22 nonfaithful cases, and every one fails a face evaluation at zero or the required rank. Thus a saturated quarter-rate quartet on either named 32-site subgroup admits at most two affine exponent symmetries compatible with its four heads. An asymmetric quartet remains possible in those finite fields. [Direct proof and commands](quarter-sixteen-splines.md#direct-affine-stabilizer-bound-at-both-named-primes)

### No saturated degree-seven quartet on the 32-site complex root subgroup

The unrestricted 32-site layout search now excludes a quartet with four nonzero saturated faces, including layouts with unequal or zero opposite-edge sizes. The heavy-color parity and antipodal-distance constraints leave 195 parity populations. Separate 2-adic valuation constancy tests on the six edge colors reduce these to 35 populations with 6,490,722,304 ordered layouts. After choosing one even half per affine exponent orbit, exactly 73,967,616 representatives remain. A two-site locator-ratio comparison at 65537 reduces this to 314,846, and no representative has constant ratios on all six colors. This exact native computation needs no symmetry assumption or comparison between different colors' ratio constants. It concerns saturation at 32 sites. The merged norm transfer of each individual ratio gives the same exclusion at both named primes. [Proof and replay](mu32-quarter-parity-tree.md)

### One percentage point beyond the finite Johnson radius on arbitrary domains

For every prime field, every supplied injective domain of length $n\ge4096$, and every dimension $n/16\le k\le n/2$, Lean bounds the worst-case list at radius $1-\sqrt{(k-1)/n}+1/100$ by $174000n$ at every interleaving width. The affine-line MCA error at the same closed radius is at most $2^{31}n^2/p$. Hence $p\ge2^{159}n^2$ gives 128-bit security. Sharper profiles at the four individual rates apply when $4096$ divides the length. These are certified safe radii. [Rate interval and proof](rate-interval-johnson-gain.md) · [Four-rate bounds](scaled-squarefree-security.md)

### An exact dimension-three predecessor criterion on arbitrary domains

Let $n=2h+2$ with $h\ge5$ odd. At dimension three and $h-1$ errors the exact MCA numerator over every finite field is $h+1$ precisely when a ratio of two polynomials of degree at most two has $h+1$ distinct finite values that each occur at least twice on the supplied domain. Otherwise the numerator is $h$. A separate secant argument proves the numerator $e+1$ for every domain with $k\ge2$ in the range $2(e+k-1)<n$. [Dimension-three criterion](../../../ArkLib/Research/ProximityGap/Frontier/DimensionThreePairCriterion.lean) · [Secant count](../../../ArkLib/Research/ProximityGap/Frontier/MaximalSecantCore.lean) · [Coset lower bound](../../../ArkLib/Research/ProximityGap/Frontier/CosetOddRedundancy.lean)

### A common remainder in the one-hole successor profile

In the first-prime successor profile with one single-core site and three two-core sites, the four heads exist exactly when three monic split polynomials of degree $h-1$ are proportional on the $h-2$ roots of a fourth, and the three pairwise combinations vanish at three further distinct sites. Any realization gives $4h+3$ bad scalars at $h+1$ errors, so on the first designated domain it would fix the half-rate first failure at 268435457. When the three sites coincide the four root sets are fibers of one pencil and the heads give exactly $4h$ bad scalars, the budget itself. An exhaustive search at $h=4,5,6,7$ over a prime just below $2^{31}$ finds no realization. A second search covers every four-head family at 16 and 20 sites: over a large prime none exceeds the budget, and at 16 sites the largest count is the budget 16. Over-budget families do occur over the isolated primes 97 and 337 at 16 sites and 41 at 20 sites, with 19 and 23 bad scalars confirmed by exhaustive decoding. The searches prove nothing at the production length and do not cover received pairs without four large cores. The first-failure interval stays $[268435457,313174699]$. [Structure, converse and census](first-prime-quarter-successor.md#split-polynomials-with-a-common-remainder) · [Profile search](../../../scripts/probes/probe_successor_common_remainder.cpp) · [All-profile search](../../../scripts/probes/probe_successor_four_head_census.cpp) · [Exhaustive checks](../../../scripts/probes/probe_successor_family_decode.py)

### The punctured half-rate four-list is impossible on every complex dyadic grid of length at least 64

For $n=4h\ge64$, none of the three four-fiber patterns for four degree-at-most-$2h-2$ polynomials with $h+1$ errors on $n-1$ sites can occur over the complex numbers. Each exponent parity has two heavy private classes and every private class is heavy somewhere. Choose complementary heavy pairs. In all nine combinations of overlap shape and pair split, the protected divisor signatures isolate a single globally odd class on both exponent parities. The three-center theorem would pair that entire class antipodally. At length 64 the separate unit computation transfers the protected ratios at both named primes and excludes the same punctured list there. At the production-length first-prime endpoint, any attack would force one monic locator ratio to take at least **44,739,242 distinct cyclotomic values** that reduce to a single named residue. Its private class has at least 89,478,483 sites on one exponent parity and every complex value there has at most two preimages. It remains open whether such a collapse can occur. [Proof and nine-cell table](half-four-fiber-parity.md) · [Lean counting and signature certificate](../../../ArkLib/Research/ProximityGap/Frontier/HalfFourFiberParity.lean)

### Sharp list thresholds at length 128 throughout a prime-field interval

Write $B=\lfloor p/2^{128}\rfloor$. For every prime with a 128-site smooth domain and $361269899996423739323753777598085\le B\le184239584937908329739504521356773474$, the first list failures at rates $1/2,1/4,1/8,1/16$ are respectively **63, 97, 113 and 121 errors**, at every positive interleaving width. Every real radius strictly below its first failure divided by 128 is safe. This includes the 237-bit spectral witness. The six finite tables and their link to arbitrary received words passed the Lean kernel. The transfer uses $p^2$ divisibility of a cyclotomic norm and applies to all smooth cosets and all enumerations. [Four-rate Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/Smooth128PrimeBand.lean) · [Field-uniform proof](two-error-cyclotomic-transfer.md) · [Arbitrary-center count](dyadic128-two-error-slices.md)

### A collision in the 1024-site penalty singles out the spectral witness prime

At separation 16 the triples $(9,7,18)$ and $(34,527,545)$ have the same product of site ratios exactly when the primitive root $z$ satisfies $z^{17}+z=1$ or $z^{17}-z^{16}=1$. An integer Bézout identity proves that the characteristic of any such prime field equals the specified 237-bit prime. The identity explains one field-dependent contribution to the larger-domain penalty. Other collections of triples can still contribute in other primes. [Lean factorization and characteristic proof](../../../ArkLib/Research/ProximityGap/Frontier/ExceptionalDyadicTriple.lean)

### Moving one evaluation site changes an exact MCA cutoff

For dimension three and twelve sites over $\mathbf F_{37}$, replacing $11$ in the domain $\{0,\ldots,11\}$ by $12$ changes the worst affine-line probability at four errors from $6/37$ to $5/37$. At tolerance $1/7$, the first failing radius changes from $4/12$ to $5/12$ at every positive interleaving width. More generally, for the dimension-three odd predecessor the pairing criterion is equivalent to a fixed-point-free projective involution of the domain. [Involution criterion](../../../ArkLib/Research/ProximityGap/Frontier/DimensionThreeInvolution.lean) · [Two explicit domains](../../../ArkLib/Research/ProximityGap/Frontier/DimensionThreePrime37.lean)

### Any punctured half-rate candidate has large rotation distance directly in the named field

For three full simple degree-$m$ fibers on the dyadic grid, $m$ odd, every nonidentity index rotation must change at least $m+2$ of their $3m$ labels. The determinant comparing a pencil to its rotation has degree at most $2m-1$, vanishes at zero, and is nonzero because an odd fiber cannot be rotation-invariant. Applied to the first named production endpoint, the minimum number of private sites leaving their private class under **every nonidentity rotation** is 357,913,939 in the six-double shape, 268,435,455 in the five-double shape and 268,435,456 in the triple shape. These bounds are independent of the complex comparison argument. [Proof and endpoint counts](half-four-fiber-parity.md#rotation-distance-over-the-production-field)

### An odd split pencil has at most six complete exponent classes modulo 16

At both named primes and every dyadic length from 256 to $2^{30}$, a three-split pencil of degree $n/4-1$ has at most six modulo-16 exponent classes contained in its three individual fibers. At the first named half-rate endpoint the six-double punctured shape consequently has at most eight complete private classes, and the other two shapes have at most nine. Taking products over whole cosets transfers signed class populations of magnitude up to 67,108,864 to complex order-16 roots. Exact unit-lattice and placement certificates plus the all-rotation distance bound give the exclusion. The unrestricted production four-list problem remains open. [Proof and finite verification](dyadic-orbit-norm-split-pencils.md) · [Lean variance bounds](../../../ArkLib/Research/ProximityGap/Frontier/SplitPencilBlockVariance.lean)

### Four transpositions on arbitrary dyadic complex roots force a dihedral involution

A parity descent gives a written proof at every power of two. A projective involution exchanging four disjoint pairs of dyadic complex roots is either negation or reciprocal scaling. The mixed parity pattern is excluded by the valuation above 2. The only other obstruction to descent would give three pairs in a smaller grid satisfying a conic equation with an odd-power coefficient, which the same parity split excludes. A second agent checked the algebra and the valuation cases. Lean proves the field transfer of every pair-product constraint under $12^{\varphi(n)}<p^2$, including all 128-site prize fields. The all-orders geometric descent is still being formalized. [Complete written descent](dyadic-involution-pairs.md) · [Lean determinant bound](../../../ArkLib/Research/ProximityGap/Frontier/CyclotomicPairDeterminant.lean)

### Dihedral rigidity at length 128 throughout the sponsor prime range

On every smooth 128-site domain in a prime field of size at least $2^{128}$, every projective involution exchanging four disjoint pairs of evaluation sites is either negation or reciprocal scaling. The Lean proof transfers pair collisions with determinant height $12^{\varphi(128)}$ and certifies the six auxiliary rows. In the specific 237-bit field, the length-1024 row at separation 16 has two-error penalty at least fifteen. [Uniform involution theorem](../../../ArkLib/Research/ProximityGap/Frontier/Smooth128Involutions.lean) · [Length-1024 obstruction](../../../ArkLib/Research/ProximityGap/Frontier/DyadicPenalty1024.lean)

### Exact odd-predecessor MCA values after replacing sites in a smooth domain

For $n=k+2h-1$ and odd $h\ge5$, $3\le k\le n/3$, replacing at most $\lfloor(k-3)/2\rfloor$ sites of an even smooth coset preserves the exact worst-case probability $(h+1)/q$ at $h-1$ errors. At dimension three, fixing $s=2h+1$ sites leaves at most $16s^2$ exceptional choices of the final site that give the larger numerator. [Near-smooth cutoff](../../../ArkLib/Research/ProximityGap/Frontier/ProjectivePairPadding.lean) · [Bound on exceptional completions](../../../ArkLib/Research/ProximityGap/Frontier/ProjectivePairCompletions.lean)

### Rotation symmetry at the first undecided eighth-rate count

At **671,088,640 errors** on the second named subgroup, any budget violation needs four rich heads for which every proposed rotation of order at least sixteen changes at least one particular side direction on **805,306,370** or more sites. This allows a constant projective change of direction coordinates and any permutation of the four heads. Even a labeled quarter turn is impossible. If the antipode fixes all six directions, the quartet and its residual factors carry at most **1,899,655,758** labels. A nonscalar labeled antipode forces deficit five and a saturated degree-67,108,863 quartet on the subgroup of half the size. Lean checks the quotient incidence bound on actual cores, the degree restrictions and the two-site direction count. The projective reduction and equality classification are written. The unrestricted first failure remains within **[671,088,640, 679,477,248]**. [Proof and verification](eighth-dyadic-head-directions.md)

### The cost of unrestricted higher-order interpolation

At order at least three the canonical general-order error coefficient already exceeds the 128-bit budget at length $2^{30}$ and field size below $2^{256}$, even at jet degree and height one. At order two the remaining degree and height are sharply bounded. A separate exact rank calculation excludes a full homogeneous simplex of Taylor coefficients as a route beyond the half-rate quarter-radius barrier in its stated length and agreement regime. [Bounds and hypotheses](higher-order-field-budgets.md)

### Cross ratios of arbitrary quadruples transfer throughout the 128-site sponsor range

The four rows $(1,x,y,xy)$ have Euclidean norm two on roots of unity. Their determinant is the cleared cross-ratio equality. Hadamard bounds its cyclotomic norm by $16^{\varphi(n)}$, and inversion supplies two common roots modulo the prime. Thus every prescribed quadruple equality on order $n>2$ transfers from prime characteristic to every primitive root in coprime characteristic when $16^{\varphi(n)}<p^2$. At order 128 this requires only $p>2^{128}$. Independently, in characteristic zero or $p>n+r$, a Möbius transformation that takes all but $r$ of the sites of an $n$-site multiplicative coset to another such coset must be a scaling or reciprocal scaling whenever $n>3r+2$. Both statements passed the Lean kernel. [Cross-ratio norm](../../../ArkLib/Research/ProximityGap/Frontier/CyclotomicProjectiveTransfer.lean) · [Dense Möbius theorem](../../../ArkLib/Research/ProximityGap/Frontier/DenseMobiusRigidity.lean)

### Five complete residue classes constrain the density of a third split fiber

At either named prime's production length, two fibers of a degree-$2^{28}-1$ three-split pencil cannot each contain three full exponent classes modulo 16. If one fiber contains three and another two, **every pair** of other classes omits at least 4,979,231 sites from the third fiber. These restrictions allow arbitrary site assignments on all unselected classes. The first exclusion holds at every dyadic length 128 through $2^{30}$. Two exact least-squares computations use the weighted quotient comparisons and the rotation bound. Both were replayed in reverse elimination order. [Proof and verifier](dyadic-orbit-norm-split-pencils.md#two-fibers-cannot-each-contain-three-whole-classes)

### An all-width list threshold from any bound on non-dihedral transpositions

For $r=n-k-3\ge2$, put $L=(\binom{r+1}{2}-\lfloor(r+1)/2\rfloor)(k+1)$. If every non-dihedral involution exchanges at most $T$ pairs of domain sites, Lean bounds the list through $r+1$ errors by $\max(1,\lfloor T\binom nr/L\rfloor)$ at every width. This holds for $r\le k$ or for $k\ge6144$ and $r+1\le16k$. Whenever the bound fits the budget and $nB<\binom n{k+1}$ on a smooth coset, the first over-budget error count is exactly $r+2$. Rational-function scalar packing removes any restriction comparing the size of the list with the field order. Every proper prime-field coset admits the Euler cap $T=\lfloor(n+1)/3\rfloor$. The length-128 theorem supplies $T=3$ at every sponsor-size prime. [Formula, proof and limits](reflection-list-sampling.md)

### Order-two interpolation on every injected prime-field domain

Lean proves the half-rate line-MCA bound of $2^{-128}$ through 324 errors at length 1024, and through 81,920 or 81,984 errors at length 262,144 under the respective exact field-size hypotheses. The named 237-bit witness prime satisfies all three. The proof counts Taylor coefficients by degree and derivative weight and carries the resulting local rank bound to the full symbolic interpolation matrix. [Thresholds and integer replay](restricted-order-two-interpolation.md)

For lengths divisible by 4096 up to 262,144 in the named 237-bit field, the scaled construction covers error fractions 1281/4096, 2203/4096, 2817/4096 and 3221/4096 at rates one half through one sixteenth. The same proof works at arbitrary positive multiples under its explicit field budget. [Scaled theorem](../../../ArkLib/Research/ProximityGap/Frontier/ScaledSecondOrderPrimeCuts.lean)

At length $2^{30}$ in the BLS scalar field, Lean proves the rate-one-sixteenth line-MCA bound through 3206/4096 of the sites on every injective evaluation domain. Accounting for the dimension at each interpolation stage adds 1,048,576 errors to the 3202/4096 result. [Production theorem](../../../ArkLib/Research/ProximityGap/Frontier/SecondOrderSharpProduction.lean)

### Four-center reflection holds at length 256 and fails at length 1,024

At both named primes on $\mu_{256}$, one full order-four center orbit forces an antireflection of the signed opposite-pair population difference. Two such orbits force that difference to vanish everywhere. In an odd-degree three-split pencil, if one fiber contains two four-site orbits, the other two fibers together contain at most one. On complex dyadic grids two antipodal pairs of equal centers already force the support to be antipodally invariant. The weighted $\mu_{64}$ transfer also extends to arbitrary coset populations of size at most 32.

At either named prime on $\mu_{1024}$ a degree-at-most-180 ratio can be constant on **any two prescribed order-four orbits** while its opposite-pair populations differ. At production length the same construction works on any two prescribed order-$2^{22}$ cosets, totaling 8,388,608 centers, with degree at most 188,743,680. For two prescribed four-site production orbits the degrees are at most 24 in the first field and 28 in the second. The counting proof supplies equal-cardinality, disjoint locators; their ratio has the stated selected centers. [Proof, scope and integer certificates](dyadic-four-centre-blocks.md)

### Sharp six-site projective bound at every dyadic order

Lean now proves that a nonsingular projectivity carrying seven distinct dyadic sites into a second grid of the same order is a scaling or reciprocal scaling. This applies in characteristic zero and, for order $n$, in any split prime field with $p>2^n$. Source and target cosets can be prescribed independently. A non-dihedral involution attains six matches at every dyadic order at least eight. The proof excludes five matches on the exceptional conic, including fixed sites, and then descends by parity. [Proof and theorem links](six-dyadic-projective-matches.md)

### A smaller Stepanov bound on prime-field projective intersections

At length $2^{30}$ and prime characteristic greater than $2^{40}$, a nonsingular projectivity that is neither a scaling nor a reciprocal scaling matches at most **3,143,679** subgroup sites. Counting the independent coefficient slots at each derivative order lowers the previous bound of 3,960,117. The transposition cap is consequently **1,571,839**. Lean verifies the resulting sufficient list budgets through $n-k-2$ errors at all four prize rates on every smooth domain. The named production budgets are below this near-capacity range. [Thresholds, parameters and independent integer optimization](reflection-list-sampling.md)

On the BLS scalar field at length $2^{30}$, counting each jet degree once along the separant chain gives 128-bit line-MCA security through 2176/4096, 2800/4096 and 3216/4096 of the sites at rates one quarter, one eighth and one sixteenth. This holds for every injected domain. [Stratified production proof](../../../ArkLib/Research/ProximityGap/Frontier/StratifiedSecondOrderProduction.lean)

### Sharp balanced weighted transfer on the order-64 quotient

For every zero-sum integer locator weight vector on either named $\mu_{64}$, equal ratio evaluations lift to characteristic zero through maximum weight **67 in the first field and 62 in the second**. Explicit equal-degree weight vectors of maxima 68 and 63 give finite equalities with distinct complex values. The proof retains the inversion phase and checks all 32 displacements by exact integer lattice enumeration and separating inequalities, replayed with reversed bases. At first-prime length 4,096 this certifies all complete-coset product comparisons of equal-degree simple locators; at the second prime an explicit quotient-product equality fails to lift at that length. [Proof and full certificates](mu64-balanced-weight-threshold.md)

### Every balanced order-128 locator comparison lifts at weight two, sharply

In both named fields every equal-degree order-128 comparison with integer weights of magnitude at most two agrees with its complex comparison. Explicit weight-three witnesses fail at exponents $0,51$ and $0,39$. Full forward and reverse runs verify 216,604 and 107,204 lattice points and 75 and 36 final separating rows. Consequently every pair of complete antipodal pairs at length 256 gives a lifting comparison on its signed populations. In an odd-degree three-split pencil, at least one quotient parity has at most one fiber containing three complete antipodal pairs of that parity. [Proof, witnesses and exact verifier](mu128-balanced-weight-two.md)

### All three-pair involutions on dyadic roots and a uniform weighted list estimate

An exact integer certificate classifies all 10,395 possible matchings of the twelve determinant terms, at every dyadic order. Apart from dihedral maps, the three transpositions are either one antipodal pair with two reflected pairs, or three sites $u,v,w$ with partners $-vw/u,-uw/v,-uv/w$. This gives a written bound of 29 penalty units on every weighted two-error row in characteristic zero and under the three-factor prime transfer bound. The certificate uses integer diagonalization and checks both unimodular basis changes. [Classification, weighted estimate and certificate](dyadic-three-pair-shapes.md)

### The exact eighth-rate list endpoint on 256 sites over both Pasta fields

For every smooth coset of length 256 and dimension 32 over the Pallas or Vesta base field, the first error count exceeding the 128-bit list budget is **223**, at every positive interleaving width. The same result holds for the certified prime $443\cdot 2^{245}+1$ and throughout the explicit integer interval in the Lean theorem. Ordinary agreement-subset packing at 34 agreements exceeds the budget at all three primes. The proof transfers the three-row determinants of four disjoint transpositions under $12^{\varphi(n)}<p^2$, applies the complex seven-site theorem, and bounds the preceding error shell using the resulting sharp cap of three transpositions. The general prime-field Paley problem remains open. [Height-12 involution theorem](../../../ArkLib/Research/ProximityGap/Frontier/DyadicFourPairPrime.lean) · [Smooth cosets and list counting](../../../ArkLib/Research/ProximityGap/Frontier/DyadicFourPairSmooth.lean) · [Kernel-checked prize resolution](../../../ArkLib/Research/ProximityGap/Frontier/DyadicList256.lean)

At length $2^{30}$ and every prime $p\ge 2^{222}$, Lean bounds the full list at every interleaving width on every injected domain at 1293, 2220, 2838 and 3245 errors per 4096 sites across the four prize rates. [List proof and constants](restricted-order-two-interpolation.md#complete-lists-at-every-interleaving-width)

A determinant sieve and two independent integer implementations give the twelve-unit weighted penalty in every split 128-site sponsor prime, with a kernel-checked exceptional prime below that range. The analytic sieve implications and the exceptional witness have Lean proofs. The universal finite norm calculation has an exact integer replay. [Finite certificate and sharpness](dyadic128-two-error-slices.md#the-twelve-unit-penalty-throughout-the-sponsor-prime-range)

For a rational function of degree at most $d$ on any dyadic grid in a normal extension of the rationals, at most $8d$ distinct matched sites lack a signed antipodal match. If neither antipodal identity holds identically, at most $12d$ sites can match in total. A quadratic row with two preimages per output contributes at most ten outputs under its stated coefficient hypotheses. [Degree bound](../../../ArkLib/Research/ProximityGap/Frontier/DyadicRationalSites.lean) · [Quadratic row](../../../ArkLib/Research/ProximityGap/Frontier/DyadicQuadraticRows.lean)

At dyadic length 512 and dimension 64 in the 390-bit prime field of order $235\cdot2^{382}+1$, Lean certifies the first failing list error count of 447 for all smooth domains and positive widths. The proof uses averaged cyclotomic minors. This field exceeds the 256-bit size highlighted in the prize paper. [Endpoint and realization](../../../ArkLib/Research/ProximityGap/Frontier/DyadicList512.lean)

### Four remaining edge profiles for a saturated septic quartet on the named 64th roots

At the second prime a saturated quartet with no three collinear cannot have a seven-site edge. Projection along its opposite edge would give the excluded septic pencil with three full fibers. This leaves exactly the edge profiles $(2,6,6),(3,5,6),(4,4,6),(4,5,5)$. A production-field census excludes a quarter turn cyclically permuting the four heads by one constant affine output transformation across 589,680 supports. Two reflection families of rational degree profile $(1,3,3)$ also fail. An unrestricted quartet on these 64 sites would lower the eighth-rate attack to 675,282,945 errors. The current verified endpoint remains 679,477,248. [Projection, symmetry restrictions and executable census](eighth-cyclic-septic-quartets.md)

### Root-product phases of the protected pencils

At the first production endpoint, every odd-exponent reciprocal reflection moves at least 268,435,457 sites out of their original fiber in each protected pencil. Coincident products raise this to 268,435,459. In the triple-overlap shape at least one pencil has distinct root products and its constant is determined by their chord ratio. In the six-double shape coincidence for all four pencils forces every opposite-edge product to be the same and the puncture and all-agree site to have the same exponent parity.

At both named primes on the order-256 grid, if two different fibers of a degree-at-most-63 split pencil contain complete antipodal pairs, their three root products all have the same exponent parity. For distinct products even a single complete pair lifts its prescribed folded ratio to the complex roots. The two exact 6,112-target enumerations have seven surviving lattice points altogether, each separated from the allowable weights. [Proof and arithmetic replay](split-pencil-root-products.md)

### A linear bound for dyadic matches of rational functions of any degree

Lean proves that a reduced nonmonomial rational function of degree at most $d$ over a normal extension of the rationals matches at most $12d$ distinct dyadic inputs to dyadic outputs of any common order. The outputs can repeat. If a global antipodal identity holds, the numerator and denominator each use one exponent parity. Removing their monomial parts and squaring the sites halves the degree; every squared site has at most two preimages. The resulting induction removes the symmetry hypothesis from the previous $12d$ estimate. [All-degree theorem](../../../ArkLib/Research/ProximityGap/Frontier/DyadicRationalDegree.lean) · [Polynomial reduction](../../../ArkLib/Research/ProximityGap/Frontier/DyadicParityPolynomial.lean)

### A weighted threshold at arbitrary length and a new four-rate prime-field interval

Lean proves an arbitrary-width list bound from a weighted two-error penalty $S$ at any length $n=k+3+r$ satisfying the endpoint payment inequality. With $M(e)=\binom e2-\lfloor e/2\rfloor$, the upper bound through $r+1$ errors is $U_S=\max(1,\lfloor6\binom nr/(M(r+1)(3(k+2)-S))\rfloor)$. On every smooth domain, $U_S\le B$ and $nB<\binom n{k+1}$ imply that $n-k-1$ is the exact first failing error count. An order-64 suborbit of the certified 128-site histogram supplies $S=12$ for every smooth 64-site coset over a prime $p>2^{112}$. At $p=441\cdot2^{167}+1$, all four rates have exact first failures **31, 48, 57 and 61** at every positive width. Its budget lies below the sufficient budget using only the three-transposition cap. This resolves the list-decoding predicate across an explicit four-rate prime band. [General bound, budget interval and witness](reflection-list-sampling.md#weighted-two-error-list-bound-at-arbitrary-length)

### Joint determinant bound at length 512 (Lean-verified)

The ordered Cauchy–Binet identity, rectangular Gram determinant bound, integral-norm divisibility, and four-collinear obstruction give the all-orders test $(12L^3)^h < (L(L-1)(L-3))^h p^4$, where $h=\varphi(2^m)$. Every smooth prime-field coset of order $2^m$ then has at most $L-1$ disjoint transpositions under any non-dihedral involution. At order 512 the resulting bounds are 55 at the named 237-bit prime, 16 on Pallas and Vesta, and 15 on the BLS12-381 scalar field. All four moduli support order 512. The full theorems `JointPairThreshold.cap` and `JointPair512.caps` report only `propext`, `Classical.choice`, and `Quot.sound`. [Derivation and checked sources](dyadic-joint-minor-transfer.md)

### Rational graphs on a prime-field dyadic domain

For a primitive root of order $N=2^m>2$ in a prime field, assume $[2(d+1)]^{(d+1)\varphi(N)}<p^2$. If $P(X)/Q(X)$ of degree at most $d$ maps more than $12d$ distinct input sites to powers of that root, then $X^sP=cX^rQ$ identically for some $r,s\le d$ and $c\ne0$. Outputs may repeat. The same conclusion holds for an unreduced interpolating pair with $Q\ne0$, even if some marked sites are common zeros. The proof transfers interpolation minors, removes the common divisor, uses the dyadic bound in characteristic zero and transfers the monomial identity back. The field-size inequality fails at the two named production parameters. [Prime theorem](../../../ArkLib/Research/ProximityGap/Frontier/DyadicRationalPrime.lean) · [Common-zero accounting](../../../ArkLib/Research/ProximityGap/Frontier/DyadicRationalGraph.lean)
