# What survives when one more agreement is required?

*A proposed route to Grand list decoding, with its failures and proof boundaries*

A list can be enormous for a surprisingly simple reason. A polynomial
message has a degree budget. If one can make a large set of its
agreements arrive together, each such choice can cost very little
information. On a multiplicative group, $X^h$ buys a whole fibre of
$h$ agreements at once. Giving every message the same factor buys
almost another fibre of common zeros. At the endpoints of interest
the construction can stop **one site short**. There is a great deal
of freedom in choosing a set of whole fibres. How much of that
freedom survives the last site?

The answer would settle a large part of the problem if every large
list could be put in this form. That qualification is the main issue.
The [prize](https://proximityprize.org/) asks for a statement about
every received word. See the [quantifier and error convention](grand-list-experiments.md)
for the adjacent error counts. This study has no proof of their
equality with the current construction endpoints.

## 1. The shape of a possible proof

Start with the scalar example $Y=X^h$. Suppose a message has a
prescribed residual

$$
 W_0-F=H(X)\frac{L_T(Y)}{Y},\qquad L_T(Y)=\prod_{y\in T}(Y-y).
$$

The constant coefficient of $L_T$ makes the pole term common. The
leading coefficient makes the top term common. Between them is a
message. A hit away from the roots of $H$ and the selected fibres
then prescribes a *nonzero value* of $L_T$. This turns an extra
physical hit into an inverse problem for products of chords.

Now reverse the question. If two candidate messages have many of the
same hits, their difference has many specified roots. Dividing out
these roots can reveal a much simpler relation between their remaining
coefficients. Doing this for a whole family at once is usually too
expensive. Instead one can compare two or three members at a time.
In the best case these local comparisons recover the same rational
function, bringing us back to the displayed example.

There are two independent difficulties. The locally recovered
functions might be incompatible. The agreements themselves might be
dispersed so that no choice of whole fibres sees enough of them.
These are concrete alternatives to look for in a putative overflow.
A successful proof must bound the population of both alternatives,
or exploit one of them to produce a better construction.

### A description that needs no fibres at all

There is now a common object even for completely dispersed physical
hits. Take the product vanishing on the complement of each selected
hit set. A short polynomial relation among these products is still
a relation when each is multiplied by its own message. The word
has disappeared, but it has left behind a rule for which messages
can be different. A long relation can fail by a multiple of the
grid vanisher. Surprisingly every such multiple within its degree
budget can be chosen independently.

The [relation-degree theorem](list-relation-degrees.md) gives an
exact test on the sets alone. As the permitted relation degree
increases, pairs of normalized coordinate vectors merge into
classes. The first merger tells us the smallest message degree
budget that can realize all the sets with distinct messages.
One computation works at all rates. At the candidate eighth-rate
level, 110 polynomial parameters suffice to generate every
compatible message list up to translation. This bound holds on
the original billion sites. The parameters can be high-degree
polynomials, and no bound on the number of separated rows follows
just from counting parameters.

Two consequences sharpen this description. [Counting locators
over two fields](list-locator-rank.md) shows how much degree must
be saved by allowing nonconstant coefficients. At eighth rate
the sum of the fractional savings must exceed 13.86. And in
[the moving-site test](list-moving-sites.md) some degree cutoff
would impose at least 37957 independent conditions on infinitesimal
movements of the physical sites. The first bound is sharp on
certain unions of whole fibres. The second still permits the
original domain to be an exceptional configuration.

The [binary hyperplane example](list-binary-hyperplanes.md)
changed how I interpret the rank. An additive grid in characteristic
two supports more than the entire budget with just one active
parameter. Try to put exactly the same sets on sites in an odd
field. The rank of a block would still have to be two, yet the
ratios around a triangle of binary directions now have the wrong
sign. This contradiction can be delayed by spending degree on
the ratios. Trying to do that simultaneously across three blocks
forces a large collection of extra linear factors whose assignments
cannot follow the original binary symmetries. The parameter count
alone misses this cost.


### Can we forget the names of the messages?

Two observations on arbitrary physical grids recover the list
size at a fixed word. In the [count of local errors](list-error-moments.md)
one keeps only the error sets and their multiplicities after
restricting to $t+128$ sites in every possible way. A signed
moment argument exactly tests the budget, including messages
with extra hits. Uniform random samples can miss all evidence
of a known failure. With a different size of restriction and a
condition on the shortest degree, even an [unordered set of
annihilators](list-erased-syndrome.md) recovers the word up to
translation by a codeword and rescaling.

The [product and derivative test](list-product-gradients.md)
asks for no list as input. Each word supplies one linear form
per site. In the quotient by the span of products on distinct
sites, one kernel counts the list, while adding a single derivative
counts exactly the messages lost at the next threshold.
[One symmetric product sum](list-product-gradients.md#4-one-symmetric-polynomial-removes-the-extra-multiplicities)
annihilates the extra multiplicities. At eighth rate, testing its
multiplication map on inputs of degree 9804 suffices for the budget.
Both calculations retain the unrestricted worst-case question of
how large these kernels can be.

### Can a second coordinate expose the list?

The most promising lesson I took from the [December
papers](list-local-heights.md) was to keep the same global
object while changing the way it is measured from place to
place. One way to use it here is to take *all powers* of the
messages. The order of contact of each pair has a fixed total,
including infinity. At each site lower the weights of the
messages which hit the word there, redistributing their weight
among those which miss. After summing across sites, the saving
has a linear term proportional to the surplus of hits over
degree, while the penalty is quadratic. Even at $17k/16$
this puts a cost on every new power of the list.

The [height argument](list-power-height.md) works without any
assumption that the hits cluster into fibres. A polynomial
operation of degree from 1760 through $m/2048$ on a putative
eighth-rate list of $m\ge2^{126}$ messages cannot even return
polynomials of degree below $k$. Requiring it to preserve all
the hits for a second word lowers 1760 to 29. Allowing
[rational operations](list-rational-height.md) changes the
calculation. The relevant quantity becomes the difference of
two distributions on a tree of residue classes. A resultant
recovers the total cost. Both arguments allow poles in the
coefficients of the operation.

There is an important reason to be cautious about using these
results as the final step. Choose a generic filling of a given
realizable pattern. Any nonlinear polynomial operation producing
a compatible filling could be used as a direction in which to
vary the initial one. Successive differentiation would produce
too many independent fillings. Indeed the
[derivation argument](list-power-height.md#5-changing-the-filling-eliminates-even-low-nonlinear-powers)
gives a choice over the prize field itself with no such
operation of degree between two and about a hundredth of the
list size. Even if a very large list exists, it could resist
this way of constructing a second coordinate.

For [rational functions](list-generic-filling.md) there is a
shorter explanation. The degree gap makes the admissible maps
into a linear space. Choose one using every available pole with
its full order. A further map cannot increase the degree or use
any other pole, since composition would have been available
from the beginning. This yields a choice preserving every hit
and every miss on which the only admissible maps through
degree $2^{59}$ are affine. In a chain preserving the exact
pattern, at most four steps can have degree greater than one.
The contradiction sought in the first proposal therefore has
a precise limitation. Recovering one scalar list from another
by a short formula can fail even for the same hit pattern.

The [four-rate version](list-generic-filling.md#5-at-all-four-candidate-thresholds-and-the-actual-budget)
keeps a whole list of one more than the field-dependent budget,
starting from any positive width. Hence a proof of the desired
bound can assume this rigidity. The question becomes how to
count all the entries of a list which has no such simplification.
One sufficient obstruction at eighth rate would be a single
[polynomial relation](list-power-height.md#7-what-if-the-derivative-is-only-known-implicitly)
of total degree at most 42 among the message and its first three
derivatives, common to the entire list. A relation may have
arbitrary rational coefficients in the site variable. The
presence of one extra agreement has yet to force such a relation.

There is also a geometric reason. Farther from the proposed
endpoint, at $9k/4$ hits, a [surface interpolation
argument](list-moving-plane.md) puts every sufficiently large
vector list on one line over the rational function field.
An expensive singularity on the surface necessarily uses up
some of a section's own derivative degree. Pricing that
singularity accordingly allows a second interpolation on
the surface. At this threshold [even nineteen scalar
messages](list-quadratic-collapse.md) already preclude a
quadratic operation supplying a second coordinate. What is
still missing is a restriction on the number of points the
line itself can carry.

My current conjecture is that the next useful invariant is the
joint behavior of these mergers under deletion of a small number
of *physical sites*. A relation which forces two messages together
has to survive every rearrangement of the other rows. In the
known construction the common factor saves almost a whole fibre
and the last agreement changes which relations can be short.
A proof along these lines must explain why keeping every pair
separate costs too much on the smooth grid, or find a different
way to keep them separate that improves the construction.

### What should remain the same when the witness changes?

Imagine erasing the symbols from the list, leaving just the sites
where each message agreed. The easiest possible explanation is
worthless. The zero word and a list of copies of the zero polynomial
satisfy all the displayed equalities. We need to retain distinctions
between messages. There is another way to make the problem too
easy. If we solve the equations on small samples, we might be
changing the word every time we sample.

The [local witness construction](list-local-witnesses.md) shows
how far this can go. One pattern is realized exactly on every
twenty rows, and on all rows after restricting to any 78 percent
of the columns. Yet on every 113 rows more than 400000 entries
must change before one can realize the whole pattern. Even
changing the partition into fibres does little to concentrate
these rows. The construction uses the same binary pattern for
every eligible prime. It fails as a counterexample to the prize
precisely because a *common* word is required.

The [December manuscripts](list-local-heights.md) suggested
keeping several presentations of a common object. In this problem
there are three ways to do that which have led to proofs.

* In [reconstructing the word](list-coupled-directions.md) we stack
  every possible filling of the blank symbols, then change the
  origin by moving to a neighboring message. At 33 agreements
  on 254 labels, a population at the BLS budget determines a
  common set of at least 227 labels on which every filling is
  a rescaling and a polynomial translation of the original.
  The proof comes from comparing two partitions into directions.
  Neither partition has to be given ahead of time.
* In [comparing two fibres](list-two-fibre-recovery.md) the same
  rational function gets two different denominators. The first
  retains every error in a comparison of three neighbors. Its
  only purpose is to prove a relation. Once the relation holds,
  any two correct predictions repair all the others. A smaller
  denominator is now justified. At 35 labels the comparison
  excludes a large list even with 1906501 missed physical sites
  per message. At 34 labels it instead recovers a formula for
  residuals on additional fibres.
* In [measuring the union of errors](list-dense-checks.md)
  the object is a divided difference. It can be written in the
  coordinates of the labels or in the coordinates of individual
  physical misses. The second expression is short, though it
  might initially depend on the message used to compute it.
  Testing the least frequent independent physical coordinates
  forces the two descriptions to be consistent at successive
  lengths. At 34 chosen labels and a population at the budget,
  92182 misses per message still give a union smaller than a
  single fibre.

An earlier guess was that the last step should always be one
multiplier of degree below $h$. [Two exceptional labels](list-hole-anchors.md)
give a counterexample to this guess under the near-fibre
hypothesis alone. On undoing the two different corrections in
the two rows, the multiplier can have degree nearly $2h$. This
costs a scalar coefficient. The same calculation that recovers
the multiplier forces a separate prediction beyond the selected
scalar hits. Trading a coefficient for common zeros is possible.
The difficulty is to pay for that extra prediction at the same
time as all the others.

The proposed proof strategy is to find a shared presentation
on dispersed hits too, then retain all its exterior predictions
during recovery. The restrictions on the present theorems mark
two open steps. We need a reason that a common physical word
gives a large family with a usable presentation, and a uniform
bound on how many different polynomials can use the same limited
set of exterior answers.

## 2. What the last site really measures

For a dyadic grid, squaring a chord and removing its phase gives
$2-z-z^{-1}$. The inequality of degree budgets becomes a problem of
how often one can change the roots without changing their product.
The identity

$$
 (2-z-z^{-1})(2+z+z^{-1})=2-z^2-z^{-2}
$$

organizes the choices into a binary tree. It is tempting to assign
one independent cost per leaf. That counts a change at the root
many times. The [BLS calculation](list-bls-chords.md) instead minimizes
the total squared change of the original occupancies among all
representations of a change in the leaf counts. This gave a
finite lattice certificate and an inverse theorem on 256 labels.
At eighth rate the last site reduces the whole
specified reserved-fibre family below budget. The
[average over primes](list-anchor-energy.md) addresses a different
part of the field-size question.

The [uniform proof](list-uniform-anchor.md) now removes all the
exceptional primes at eighth rate for this class. Imagine multiplying
the chord products of an entire list out over the complex numbers.
If two different products become equal in the field, their difference
has a very large norm. A list with many different products has to
sustain that separation in every pair. At each embedding all the
products have a common phase up to sign. Opposite signs help separation
but cannot occur on all pairs. The proof uses a degree-five polynomial
to measure that conflict. Exposing a random subset of the roots first
makes the required separation larger than the average the list can
afford. This forces many exact coincidences, whose multiplicities
the tree can control. The restricted first failure is 931135489
at every eligible prime.

There are reasons to be careful about this tree. A cyclic set of
measurements produces a [different forest](list-cyclic-inverse.md)
when the period has an odd part. Omitting one measurement can
destroy the conclusion. Also, an elegant Galois argument controlling
extra roots over the complex numbers can fail spectacularly over
the prime field. In the [power-sum example](list-power-descent.md)
every prescribed off-grid leftover root occurs, with more than
the budget of messages, in a regime where characteristic zero
forces a single common multiset of such roots. A transfer across
fields must pay attention to the **size of the relation**.

### What if we cut the fibres in half?

On moving from 256 to 512 labels, the old two predictions
alone leave many more choices. One can ask instead for the first
four sums of powers of the selected labels. Curiously, splitting
the new labels into two halves makes the same prime large enough
to recover one half from the other, once we remove all full
cosets of order eight. The recovery works in both directions.
The [four-moment argument](list-octet-moments.md) uses the
geometric mean of those two costs. It bounds even $2^{23}$
target tuples below the sponsor budget.

For a word with a suitable linear combination of rotations,
the four power sums are forced. Comparing two messages before
and after rotation makes the missing sites disappear from
their ratio. The residuals of *every* message then share one
factor after removing the complete fibres. This handles some
high-degree words with arbitrary odd perturbations. A change
on a single fibre can break the global rotation identity.
What is missing is a way to force a common factor, or an
equally strong restriction on the four sums, for arbitrary
words. There is also the separate issue of dispersed hits.

### Count the changes in the hit set

A contiguous interval of hits on a cycle can cost only one
endpoint in the ratio of a polynomial and its rotation.
In comparing two messages, even the endpoints shared by
both can disappear. This leads to the
[rotation boundary theorem](list-rotation-boundary.md).
It needs one scalar coordinate with a rational description.
It permits different rotations for different messages and
hits dispersed across the grid. One example has almost four
billion messages, no complete hit fibre and too many omissions
to pass the previous selector test.

For rotations of order $2r$ with $r=2^{21}$, there is enough
room to move a pole from zero to infinity in the degree count.
At one end a power sum of the selected labels is fixed. At the
other end a power sum of their inverses is fixed. Losing a single
degree can leave only the product at the transition between these
two regimes. This explains a specific obstacle in the old example.
It does not prove that every large list has to reach this transition.

### Keep the common changes, even for an arbitrary word

There is a version of the boundary test that never needs a rational
description. Read a window of consecutive rotations, allowing the
same offsets to be skipped by all messages at a given starting site.
The gain in successful windows pays for the skipped equations.
The [window argument](list-window-masks.md) also handles rotations
whose order is shorter than the degree by charging the lowest
occupied degree in each residue class. At eighth rate an overflow
requires at least 567157193 messages with separated changes for
every rotation of order at least $2^{23}$, after fixing an
arbitrary marking of hits for each member.

Can such a separated collection exist? The [one-site
extension](list-separated-marks.md) gives more than $2^{128}$
sets passing the pairwise and rotation tests. Remove one site
from each and a single word realizes them. Add it back and
90 randomly selected rows still admit a common realization with
probability above 0.999. The full collection is impossible.
[Moving six labels](list-six-chords.md) shows that a family of
$2^{22}+1$ rows can force this contradiction before anyone has
chosen where to put the additional sites. After those sites have
been chosen on the full product class, [at most five rows](list-five-rows.md)
already witness a contradiction. The common labels in that proof
also supply the replacements needed for local interpolation.

How could the proof work when an adversary can omit any of
those rows? [Give the selectors an auxiliary word](list-auxiliary-product.md).
Any 33 labels of one prescribed product interpolate on a particular
Laurent word. Add this as a coordinate when studying a completely
arbitrary physical word. It prevents the competing descriptions
on large regions that made reconstruction costly. Even with all
256 labels available and the remaining hits anywhere, the argument
gives less than $0.975304B$ for that product. A different reference
word for the 33 complete fibres gives less than $0.986748B$.
Here $B$ is the smallest sponsor budget. Summing over products
would lose the conclusion.

[Changing up to five entries](list-two-defects.md) of the auxiliary
word allows different products and still excludes an overflow.
What replaces the fixed product is a line equation for every pair
of missing labels. If two lines have different slopes they determine
a locator value. Equal slopes force the possible pair products to
solve a quadratic. With three exceptional labels the slopes
become points in a plane. Their reciprocal evaluations lie on
[a quintic with no admissible line component](list-three-defects.md).
Counting triples of points then extends the exclusion to eight
changed entries. [Pole components](list-pole-components.md) and
[compressed chord products](list-compressed-chords.md) extend the
physical result to 18 changes. [Weighted agreement](list-plurality.md)
also applies to a common multiplier with partial fibres.
This leaves the question of how much one common
word can do across unrestricted products.

## 3. Which local information can coexist?

On the 256-label quotient at eighth rate, select 36 labels. A
message with 33 complete fibres there leaves three errors. As
soon as the errors point in two independent directions, any
three alternative error locators live in a pencil. The product
identities involved in this pencil are small enough to transfer.
A [bound on the norms of two-row determinants](list-ratio-height.md)
allows that transfer at every eligible prime. This is the origin of
the [weighted count of three errors](list-fibre-directions.md).

Even a fibre with misses has a short description if there are few
of them. A missed site $x$ contributes a multiple of
$(X^h-x^h)/(X-x)$. Projecting away the contributions of three
messages gives a different quotient for each comparison, but the
scalar error locators remain the same. That is why their pencils
can still be counted. If a projected error can disappear, ignoring
its triple costs weight. Its many possible relations with other
errors supply enough credit to pay for that loss. The resulting
theorem allows no complete fibres under its stated dispersion
hypothesis.

## 4. When the choice of fibres is wrong

The most frequent prediction for a whole block and the most
frequent prediction at one site inside it can differ. The
[modal inequality](list-fibre-modes.md) measures the cost of
that difference. It forces many pairs to agree with the received
symbol while giving different answers on the rest of its block.
This works for every partition into equal blocks.

A second way to change the point of view is to let a rational
function $R(X)$ replace $X^h$. Its degree measures how much of
the original polynomial space can be described with a few
directions over $\mathbb F(R)$. This argument even allows poles
on the domain. A division in the function field is used only
to count dimensions.

The main saving comes from considering all possible next hits
at once. Two linear constraints can each leave a large family
on which many more sites are constant. Their shared direction
space inherits both sets of sites. A third constraint can do
the same. Counting the constant sites in their intersection
therefore prohibits charging the worst possible continuation
at every step. At sixteenth rate this takes the rank-three
bound from above twice the minimum production budget to below
11% of it. The individual bounds on constant sites are themselves
attainable. It is their simultaneous use that was too generous.

There is now a [classification of two possible maps](list-projective-blocks.md).
Here is what it says for scalar messages at eighth rate. Subtract one
message from the others. If the ratios of the differences generate a
subfield of index at least $h$ in the rational function field, an
overflow forces one of
$$
 X^h,\qquad X^{h/2}+cX^{-h/2},\quad c\in\mu_{512}.
$$
The conclusion also follows from a different hypothesis. Suppose
that after deleting up to $20h$ physical sites, at most 256 distinct
linear observations remain up to scalar multiples. The grouping
can be arbitrary in advance. The proof detects a rational parameter
in the span of sevenfold products. A logarithmic derivative then
forces the two special sites, zero and infinity, to have either
different images or a common image. The latter case gives the
reflection. Its coarse rank can be four. The large-index proof
uses a weighted interpolation count to force the same differential
identity even if there are initially many more than 256 observations.

A [second analysis](list-fibre-clocks.md) asks how long we have to
wait for enough distinct observations to interpolate. Give each
physical hit its own random arrival time. If many hits fall in
a single fibre, repeated arrivals there carry no additional
information. Summing over all possible arrival times lets each
message pay according to its own distribution. A Wronskian on the
curve of pairs with equal observations controls the number of repeats
outside the actual symmetries of the grid. This rules out every
index strictly between $32h/37$ and $h$. Doubling the allowed
number of projective directions to 512 now admits only one more
scale, $h/2$. Both power and reflection maps are still possible.
A tree construction at that scale shows why it would be costly
to insist on extracting a subfamily at the original scale.

What if the adversary combines many constructions, each with a
different parameter? The [overlap theorem](list-overlap.md) prices
agreement at each possible prediction within a label separately.
Two clocks at the same label can correspond to incompatible
predictions. The resulting loss forces a large majority of the
received symbols to behave predictably under rotation. Whenever
two sufficiently large families with index at least $h$ determine
distinct lines over $K(X^{h/2})$, one rational function must belong
to both and agree with the word at more than $158h$ physical sites.
In the degree-31 case the function has at most one pole after
passing to the parameter of each family.

There is also a consequence without any starting hypothesis
about the index. Mark exactly $34h$ hits per message. Unless the
whole list has the classified parameter, we can prescribe seven
physical hits simultaneously and still have more than $2^{68}$
messages with low index. The proof bounds intersections of families
with different fields, then uses a seventh moment to detect which
families could survive many different choices of the seven sites.

For two degree-31 families the possible exception to a common
polynomial is now explicit. The two maps must both be reflections.
In the coordinate $u=X^{h/2}$ the shared function has just two
extra terms, one at each end of the allowed powers of $u$.
The coefficients of those terms determine both multipliers.

[Replacing a hit in a sample](list-persistent-dispersion.md)
strengthens the seven-site result. What if almost every choice of
17 hits determines a large family with a parameter? On a sample of
18 hits compare all 18 ways to omit a site. All comparisons share
the same intersection. Except on a controlled small set of samples,
the answer is unchanged on replacement. We can then predict how
the omitted site behaves in the parameter without using that site
in choosing the parameter. This yields the following alternative
for a list at the minimum budget without the classified parameter.
More than $2^{69}$ low-index survivors occur on either one set of
32 physical hits or over $2^{402}$ distinct sets of 17 hits.

### Is the point at infinity allowed to move?

There is one more freedom in a putative construction. Instead of
translating and rescaling the message values separately at each
site, apply a fractional linear change of coordinates. It looks
as though this could preserve a simple description of the list
while destroying all ordinary ratios of differences. The invariants
that survive this operation are cross-ratios of four messages.

[Projective descent](list-projective-descent.md) shows why this
freedom is expensive. Consider a place where the transformation
degenerates. It sends almost all input values to the same output.
The exceptional input is a test on the local expansion of a
message. If we express the messages in well-chosen coordinates,
no such test can be passed by more than half the list. A second
choice of coordinates bounds the total excess weight of the tests
that occur too often. Both choices are legitimate because the
determinant inequality is valid in every coordinate system.

In the end just 120 local tests are enough for the first version
of the proof. Each message pays for its place in the list with
subsets of the tests it passes. The size of those subsets is its
intersection number with another message of the same level.
Once that many contacts are prescribed, a change of coordinates
separates the remaining messages at every point. Only 127 can
still have the required hits. The common parity of the intersection
numbers is what allows the factor of two at the final comparison.

[Keeping track of all pole conjugates](list-pole-conjugates.md)
leads to a second way to use the same tests. Center the binary
incidence vectors at the local frequencies of the poles. The
individual intersection numbers cancel out of the bound on the
inner product of two different vectors. Now use the received word
itself to split the list, always taking a side that fixes a large
enough deviation from that center. The remaining messages must
pay for every such split in their pairwise inner products.

This gives two conclusions for an eighth-rate overflow. If all
cross-ratios factor through a rational map of degree at least
2,130,441 and below the characteristic, the ordinary ratios of
differences factor through it too. At the opposite extreme, if
the ordinary ratios generate the entire rational function field,
the field of cross-ratios has index at most 3,260. Both statements
work on arbitrary sets of distinct field elements. The way the
domain is arranged becomes crucial when we try to classify the
maps or to exclude genuinely dispersed lists.

The same argument gives [bounds at all four rates](list-pole-conjugates.md#5-a-comparison-at-all-four-rates).
There is even a way to ask about the whole field at one site.
Separate the messages that hit there from those that miss. If
each side has at least $h$ members, the full cross-ratio field
is generated by quadruples with two on each side, even when
we require each quadruple to split repeatedly elsewhere. At
eighth rate, outside the classified case, at most eight such
quadruples at the chosen site already witness low index.
The difficulty is to relate the witnesses at different sites.

There is now a way to apply the moving-pole argument without
guessing a rational function at all. Suppose the
[evaluation rows repeat up to fractional linear transformations](list-mobius-rows.md)
in groups of size at least $0.95h$, with at most $0.1h$ sites
left over. Fix one observation. It determines the whole group
even when it yields no further hits. After enough repetitions
the surviving polynomials have very little degree left.
Accidental coincidences of their cross-ratios are then too few
to account for all the pairs in the groups. We recover a rational
parameter, at first only for the survivors.

The return to the whole list is the interesting part. The
survivors have few free coefficients. They satisfy all the
quadratic equations giving the original changes of coordinate,
and there are too many survivors to form a finite solution set.
Look at a point at infinity of this variety. It is one direction
polynomial whose zeros cover at least one end of *every*
nonaffine relation. After deleting those zeros we can recover
the power or reflection map by the earlier argument.

This also works with [different exceptional sites for every message](list-mobius-rows.md#5-different-exceptions-for-every-message).
A low index would already be visible on seven messages. A large
affine dimension would be visible on 47. Only for these small
witnesses do we discard all their bad sites at once. In the
intervening count we divide by the same vanisher for everyone
and keep the poles left by division. A pole costs only the
message which failed the observation.

The more surprising result is what happens when the class
sizes are [completely unrestricted](list-unequal-rows.md).
An adversary might put all the hits on small classes so that
learning a prediction reveals very few more values. But then
the large classes left over produce more pairs of equivalent
rows. Those pairs are exactly the evidence needed to recover
a rational map. This suggests stopping the count when the sum
of squares of the remaining class sizes pays for the intersection
bound on accidental pairs. Every possible order of learning
predictions has its own stopping time. Independent exponential
clocks sum over the orders in one integral.

For exact equivalences, 256 classes now suffice with no size
condition, even for a sublist of $43\cdot10^{36}$ messages
one hit below the target. The same proof also suggests a trap. One hit below the target
a tiny number of extra messages can make every row different,
and even force the field of cross-ratios to be the whole function
field, while an enormous structured family is still present.
Any attempt to find that family should be able to ignore outliers.

One approach to this difficulty is to ask a much smaller family
for evidence. In the [sample theorem](list-unequal-rows.md#7-a-test-on-1536-messages-without-a-supplied-partition)
the test sees just 1,536 messages and may choose a different
partition for each sample. If even a fraction $2^{-128}$ pass,
over 94.387 percent of the entire list shares a parameter. This
works because the partition can only change a bounded number of
times. Each new message which leaves it unchanged must fit a
model known before we sampled that message.

Another approach is to allow [errors in the comparison between rows](list-row-errors.md).
To see why recovery can be stable, first classify a set of
messages with few errors each. Now add a single outsider.
Multiplying that outsider by five ordinary differences creates
a second space of products. Unless it belongs to the same
parameter line, the two spaces are disjoint after one common
translation and rescaling. They have too many dimensions to
share the observations. This is why even messages with many
more errors can be recovered after identifying an initial core.

### A partition that was never given to us

What would tell us that we should be looking for blocks at all?
The [seven-intersection test](list-block-pencils.md#7-detecting-the-blocks-from-only-seven-intersections)
uses only the sizes of small intersections of the hit sets. If all
these numbers have the same remainder modulo a proposed block size,
then a failure involving more sets would have to occupy exponentially
many different membership patterns. Already at eight sets there is
too little room. This recovers a common partition from purely
numerical coincidences.

[Rounding the intersections](list-rounded-intersections.md) works
even if every measurement is off by up to two physical sites.
There may now be many tiny cells in the membership partition.
We recover the integer counts on the smaller side of each test
first. A greedy order for the remaining tests then assigns the
physical sites to blocks, recovering over 99 percent of each marked
set at once. This still requires the hypothesis on all intersections
of up to seven sets.

We can also avoid paying for the entire approximate partition.
For an exchange of two labels, compare its actual deleted sites
to the actual deletions of that pair in other exchanges. They
differ by at most ten sites in either direction. Consequently the
corrections to their vanishing polynomials have very small degree.
Around a cycle of exchanges gaining the same label the corrections
multiply to one, even when the exchanges start at unrelated
messages. The resulting [polynomial relations](list-rounded-intersections.md#5-exact-polynomial-relations-survive-the-rounding)
are exact despite the initial rounding.

Once the blocks are known, the interesting objects are their
vanishing polynomials. An exchange retaining 31 blocks can use
up the entire degree of a difference. In that case three exchanges
meeting in the right way identify a line of polynomials. There is
an apparent conflict between the count of lines and the probability
of seeing many of them in a particular sample. At the level of pairs
the conflict disappears. Each pair belongs to just one line. This
allows an orthogonal decomposition to turn the local exchanges into
a line large enough to violate a geometric bound for the multiplicative
grid. The [arbitrary-block theorem](list-block-pencils.md) excludes
overflow for exact degree and full selected blocks without assuming
any prior algebraic description of their partition.

One remaining degree changes the conclusion. The coefficients
relating three block polynomials can now depend on the evaluation
variable. There is still a single projective space in which to put
all the local relations, obtained by quotienting by short polynomial
relations at once. It forces at least 118 blocks on one line. But
the original objects can move inside that line. Counting the same
exchange at several labels excludes one natural way of doing this,
namely padding ordinary fibres with additional sites to make them
the right size. A [rotation argument](list-moving-rotations.md)
goes further. If rotating just three of the blocks lines them up
well enough with others, the same rotation acts on all the targets
by one fractional linear transformation with rational coefficients.
The degree of its iterates stays bounded because there is too
little room for three nearly disjoint copies of the blocks. So
the orbits of the targets are short. At large rotation order this
would make all the targets constant, contradicting the geometric
bound. The remaining alternatives include diffuse intersections
under rotations and lists without a block description.

### The original parameter

The [physical descent theorem](list-physical-descent.md) makes this
question particularly concrete at eighth rate over every eligible prime. Write
$h=2^{22}$. Suppose the differences have rational rank at most two
over the coarse parameter $X^{2h}$. An overflow would force every
message to have the form $F_0+C(X)f(X^h)$ with $\deg C<h$.
The multiplier would have more than $0.9076h$ physical zeros.
Over 63.04% of the messages would follow one common word on 33
fine labels with fewer than $h/2$ misses across their fibres.
The word can still be arbitrary and the remaining hit can move
between fibres. The argument uses full vector evaluations, so
the statement holds at arbitrary interleaving width.

[An argument for scattered misses](list-common-misses.md) gives a
different kind of structure without a rank hypothesis. Suppose a
family of at least the minimum budget size has 34 selected fibres
per message and at most $d$ misses across them, $225d\le h$.
All selected misses are confined to at most $224d$ physical sites.
The selected interpolation equations generate every degree-below-32
check on a common set of at least 215 labels. This forces a large
sublist into a vector interpolation problem in which each row can
lack only one prescribed label. There is a further restriction.
Some physical site must be missed within the selectors of more than
one fifth of the messages, even if we choose the best received
symbol at that site. This follows by repeatedly fitting the row with
the most defects and counting the messages lost when deleting the
defects. It rules out explanations in which the missing sites simply
wander through the common support.

### Can the labels use another group law?

The simplest construction buys many possible agreement sets by
prescribing their product. It seems plausible that the same count
could come from a completely different abelian group of comparable
size. A [triangle of selectors](list-sum-triangles.md) explains the
obstruction. The three differences between messages add to zero.
When their roots account for the full degree, this tells us that
the rule for pairing labels is a fractional linear map. Even if
some labels are missing we can recover the translations from
overlapping parts of these maps. Comparing the derivatives of the
two grid polynomials then determines the action. For a complete
sum class of order at most 379 on at least 254 labels we are back
on the power grid with its ordinary product.

This still allows a serious objection. We might only need a small
portion of one product class. There might be no single Laurent
formula explaining the whole received word. To address that
objection the [overlapping sample proof](list-product-samples.md)
uses 33-sets whose product is **wrong**. Such a set can be
explained by only one of the possible Laurent formulas with a
given ratio of extreme coefficients. A random sample which
overlaps an exchange of roots can be made to have the wrong
product while still telling us how many exchanges are possible.
At every eligible prime this excludes a palette overflow for a
single product on 254 or 255 labels, with arbitrary data. On 254
labels even without the palette an overflow within one product
would force agreement with a Laurent formula on at least 227
labels. The [auxiliary coordinate argument](list-auxiliary-product.md)
extends the physical exclusion for one product to all 256 labels,
including arbitrary placement of the other hits. The argument
loses its uniqueness as soon as the product is allowed to vary.

There is still information to use when the products vary. If two
different formulas work on the same 33 labels, take two other labels
where just the second works. The first formula fixes a ratio of
locator values at those two external labels. This becomes a
[second sampling argument](list-ratio-samples.md). The number of
choices in a 34-set is a coefficient of a product of linear factors.
After introducing multiplicative characters, the average count is
controlled by the 34th power of a mean chord length. A large mean
chord forces a large Fourier coefficient. A smaller one is well
approximated by a short trigonometric polynomial. Together these
two facts let us work with moments only through order six. This
is exactly the range where pairs and triples of roots suffice.

### Why the geometry of the sites matters

The [December tensor comparison](list-local-heights.md) suggests
a useful control experiment. Fix the field and the dimension. Even
if we know the ranks of every split of the entire code tensor,
we cannot tell whether 33 agreements on 256 sites allow the list
budget to be exceeded. Random sites almost certainly exclude it.
The 256th roots permit several times the budget. What changes is
the arithmetic of a walk around a cycle. Each step compares two
residuals by a ratio of chords. At a random site the other steps
predict its location. On a circle the prediction can come true
identically. A finite height calculation now lifts every such
nonantipodal cycle through length five at all eligible primes.
It also preserves local coincidences of predictions at the query
site. The proof still has to explain how the lifted regions can
fit together.

### How to use a path that might fail to lift

If a single walk can carry a new modular identity, compare all
walks with the same endpoints. A new identity requires that two
vectors of log magnitudes be far apart. A two-step walk, however,
subtracts two vectors from the same set. Its average squared
length is a variance. Moving back to the original list, an expensive
exchange seen from one message can be cheap from the other. These
observations meet in a [weighted count of paths](list-lifted-paths.md).
Another input is that samples of 30 to 32 sites already limit the
possible Laurent formulas, with different costs for different
support sizes.

Consequently at every prize prime the scalar list at the minimum
budget would have more than 105 independent cycles of length at
most four per message on average with exact complex product one,
even after identifying exterior sites with the same nonzero
residual value. Several cycles may still encode the same identity. In the
[antipodal example](list-lifted-paths.md#6-a-counterexample-at-one-message)
a single message at BLS has 108 such cycles even though the word
admits no rational formula of pole degree through 109. The way
these graphs fit together across the list matters. The reverse of
a repeated antipodal exchange cannot have a second copy itself.
Counting the two directions together forces more than 22 exact
cycles per message on average even after removing such duplicates.

### What if every prediction is a small integer?

The same two-site exchange tests an additive property of the
prediction set. Each change of prediction is a scale times two
ratios of chords. While the scale can depend on the message and
the gained label, it stays the same over **all** pairs of dropped
labels at that mark. A small integer grid would force short
relations among those products. One can lift the relations
outside a counted set of primes, then draw the products in two
different finite geometries. If many points land on one plane
in the first, the second plane must contain those same points.

This [projection test](list-palette-planes.md) excludes grids with
three generators outside fewer than $2^{166}$ possible exceptional
primes at volume $2^{22}$. A direct argument at BLS excludes
arithmetic progressions of that length. But a set of subset sums
can imitate the four independent changes forced at three marks
at **every** colour. To tell whether these changes can really
occur, one has to recover the scales from the same received word.

### The largest overlap gives the wrong answer

There is a more direct way to imitate the interpolation formula.
Give the alphabet a full affine copy of the reciprocal coordinates.
A star of exchanges can now hit all the allowed values it needs,
but the other stars of the same message at this mark have to use
**different slopes**. The total available on 33 slopes is small
enough. To compare slopes at every eligible prime we can choose
which of three pairings of four labels to use. This keeps the
number of antipodal factors down. For a vector word, even one
coordinate can usually pay for most of the marks. The exceptional
case forces a component polynomial with many extra agreements,
which can be counted by overlapping samples.

The [reciprocal-grid theorem](list-palette-stars.md) gives an upper
bound below $0.931B$ with such a query restriction in every coordinate,
at arbitrary positive width. A two-coordinate example projected
to scalars defeats the proposed inference from an abundance of
compatible triples. Just as with the independent differences, the
missing information is the scale shared by separate pairs.

## 5. The remaining mathematical question

Here is a specific obstruction at eighth rate. On the 256-label
grid with $h=2^{22}$ take arbitrary scalar data on 254 labels. At an external
label prescribe a set of $2^{22}$ allowed scalar predictions.
How large can the list of degree-below-32 scalar polynomials
with 33 agreements and a prediction in that set be?

This question occurs inside the unrestricted physical problem.
Take $H$ with $h-1$ roots on the other reserved fibre. Multiply
the scalar data and messages by $H$. Use zero on the fibre with
the common roots. On the query fibre use each of the allowed
values at one site, multiplied by $H$ there. Every member of
the scalar list gives a physical message with at least $34h$
hits. The [reciprocal matching proof](list-reciprocal-matching.md)
solves the scalar question for every coprime rational word with
pole degree through seven at every eligible prime. Poles are counted homogeneously and the
numerator has degree at most 31 plus the pole degree.
[The weighted count](list-plurality.md) separately excludes any
scalar data differing in at most twenty labels from a polynomial
of degree at most 31 plus a nonzero multiple of $Y^{32}-c/Y$,
$c\in\mu_{256}$. For arbitrary scalar data on 254 labels, an overflow would force more than 1043
product-changing exchanges per message on average at every
eligible prime. At BLS, [comparing the exterior graphs](list-exchange-cycles.md)
shows that an overflow would require over 2172 product-changing
exchanges per message on average even after dropping antipodal
deletions. There would have to be over 334 independent short cycles
on average in the simple graphs of these exchanges. The identities
obtained by going round the cycles can still be dependent.
The [three-site reconstruction](list-triple-exchange.md) gives
another constraint. On average more than 749 pairs of labels
outside a uniform 34-set give regular edges. Three independent
omissions on each edge determine the corresponding predictions
up to one affine change. This change is common across the entire
graph, even between different connected components. We have
no lower bound of $2^{22}+1$ on the number of distinct predictions.
Conversely an answer to this subproblem alone would still
leave arbitrary dispersed lists.

At sixteenth rate the analogous construction with 512 labels
and a smaller prime actually defeats a field-independent
rank-four extension. The [explicit example](list-fibre-modes.md#46-why-a-general-rank-four-theorem-needs-field-information)
explains why a general argument that only counts dimensions
and zeros loses the dependence on the size of the alphabet.

A possible next step is to keep the predictions at the query
fibre attached to the local exchanges of roots throughout the
count. Each exchange prescribes a ratio of small chord products,
so some of the arithmetic remains visible even when a global
formula for the received word is missing. The missing theorem
would bound how often a **single** set of allowed values can
serve those exchanges across many different messages. A
second requirement is a population bound for messages for
which no such exchange description is available.

This strategy is a proposal. The results linked here give
proofs, numerical replays and Lean verification boundaries for
the individual statements. The [separate-pole example](list-pole-separation.md)
also shows why optimizing a single centre by small edits can
miss a better construction. The contribution claimed here is
the combination of these tests and the particular inequalities
proved in each note. A literature-wide priority claim would
require separate evidence.
