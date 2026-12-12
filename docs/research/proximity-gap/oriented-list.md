# Both orientations of a half-rate locator

Let $q$ be the size of the finite field, $n=2^{30}$ the smooth
domain size and $k=n/2$. At every positive width, the first error count
with more than $\lfloor q/2^{128}\rfloor$ words in a closed ball satisfies
the following bounds.

| Range | Assignments before doubling | Signature vectors | Guaranteed agreements on the last fibre | First failure at most |
|---|---:|---:|---:|---:|
| $q<2^{256}$ | 44318220624565155935032017685359422865408 | 455,382 | 4 | 524,287,997 |
| $q<2^{255}$ | 21790928892117190578540360312969077194752 | 103,806 | 20 | 524,287,981 |
| $q\le P_{\rm BLS}$ | 19845317347029040135893115030770699730944 | 87,198 | 24 | 524,287,977 |

These bounds improve the [earlier formal ceilings](sponsor-list-lift.md).
The [written pole argument](pole-palette.md) counts a larger family and
gives still smaller ceilings of 524,287,967, 524,287,886 and 524,287,870
in the respective sponsor regimes. Determining the first failing count
requires a matching safety bound as well.

## Using the fourth roots of unity

Start with the 18 blocks of the [sibling construction](sponsor-regime-ceilings.md)
and an assignment of total block size 129. Index the 256 quotient points
by $\omega^{2j}$ for $\omega^{256}=-1$ and put $\iota=\omega^{128}$.
The extra site at index 192 gives the root $-\iota$. Replacing it by
index 64 gives the root $\iota$. Neither index belongs to the blocks.
Deleting the extra site recovers the assignment, so this doubles the
family exactly.

For the monic locator $L$ the three values at $0,1,-1$ change by the
factors $-1,-\iota,\iota$, respectively. For example
$1-\iota=(-\iota)(1+\iota)$. In the old formulas the common phase $z$
occurs as $z^2$ at zero and as $z$ at one and minus one. Multiplying
$z$ by $\omega^{384}=-\iota$ therefore absorbs both changes at zero
and one. At minus one only a sign remains. The original palette already
included both signs. The exponent of the phase remains even, giving at
most 256 labels modulo 512.

## Exact counts and the common word

For each of nine pairs of blocks take the triple of two within-block
child differences and the difference of the parent occupancies, each
shifted by two. A score table assigns a nonnegative cost to each triple.
The permitted **totals** in the three rows are respectively
$\{1,3,10\}$, $\{2,5,6,9\}$ and $\{3,5,7,9,11,13\}$. Retaining
nonconsecutive totals keeps many high-population signatures at little
cost in the number of possible locator values.

Let $N$ count assignments of size 129 passing the test and $V$ count
all vectors of nine triples passing it, including unrealized ones.
For the first count encode each pair by size plus 58 times cost. The
sum of the 18 sizes lies in $[72,180]$, whose only member congruent to
129 modulo 58 is 129. Thus the coefficient at $129+58c$ counts exactly
the desired assignments of cost $c$. Evaluating the polynomial at
$2^{150}>272^{18}$ allows digit extraction without carries. The count
of signature vectors uses just the cost and base $2^{64}>125^9$.

Some label contains at least $\lceil 2N/256\rceil$ locators. They
share the values at zero and one, and assume at most $2V$ values at
minus one. Use the [pole construction](pole-palette.md#a-single-centre)
with fibre size $h=2^{22}$. The common received word gives each member
at least $130h+(h-1)+\lfloor h/(2V)\rfloor$ hits. The count exceeds
the budget in each row, so the first failure is at most
$125h+1-\lfloor h/(2V)\rfloor$. Scalar repetition and transport along
the smooth coset preserve the conclusion.

## Verification

* [DoubleRoot](../../../ArkLib/Research/ProximityGap/Frontier/DoubleRoot.lean)
  proves injectivity and the three locator identities.
* [SiblingScore](../../../ArkLib/Research/ProximityGap/Frontier/SiblingScore.lean)
  reduces arbitrary tables to digit extraction.
  [SiblingCensus](../../../ArkLib/Research/ProximityGap/Frontier/SiblingCensus.lean)
  gives the three tables and their exact counts.
* [PoleLambda](../../../ArkLib/Research/ProximityGap/Frontier/PoleLambda.lean)
  turns the common word into a list lower bound.
  [OrientedTransfer](../../../ArkLib/Research/ProximityGap/Frontier/OrientedTransfer.lean)
  performs the lift and gives the first-failure implication for arbitrary scores.
  [OrientedList](../../../ArkLib/Research/ProximityGap/Frontier/OrientedList.lean)
  connects these counts to the operational answer on smooth domains.
* The [independent replay](../../../scripts/probes/sponsor_ceilings/oriented_list.py)
  enumerates all 14-bit masks and convolves integer histograms without
  using the Lean partition into 17 types or the digit representation.
