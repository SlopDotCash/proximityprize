# Coupling quotient weight, plane degree and ordinary order

Safety holds through **536,043,000 errors** for the named second prime
$730750818665451459101842416358141509841924915201$, length $2^{30}$,
dimension $2^{28}$, tolerance $2^{-128}$, every injective grid and every
positive interleaving width. No restriction on the received word, selected
witnesses or number of multiplier coordinates is imposed.

This extends [the retained-height and weight calculation](strict-weight-head-moments.md),
whose completed replay gives safety through 536,035,000 errors. The gain is
**8,000** beyond that result and **13,000** beyond the previous written
536,030,000 safe count. The
[verifier](../../../scripts/probes/probe_coupled_quotient_moments.py) uses
exact integers and rational checks. Its geometric input remains the written
[surface argument](mca-quarter-variance.md) and its cited dependencies.
[WeightedClippedMoment.lean](../../../ArkLib/Research/ProximityGap/Frontier/WeightedClippedMoment.lean)
proves the universal weighted clipping inequality below, including its
finite-sum consequence and the transfer of (1) from endpoint certificates.
It does not assert an MCA threshold.

## Keep the plane term of each quotient test

Use the notation of [the quotient proof](mca-factor-quotient.md#excluding-large-plane-degrees-and-weights).
For a nonlinear component of plane degree $m$, value degree $b$,
weight $W$, and ordinary order sum $I$, failure of an auxiliary test gives

$$
 A m+F(W)\le\delta I,\qquad A>0,\quad\delta>0.                 \tag{1}
$$

Here $F$ is concave, because it is a constant minus the positive-part
column count at weight $rt-W$. The earlier allocation retained a plane
cap and an order ratio separately, then took maxima across all surviving
weight intervals. Keep instead each surviving interval $[x,z]$, its
plane cap, and all four inequalities (1).

On a plane interval $m\ge m_-$, each test certifies

$$
 I\ge\kappa W,\qquad
 1000\kappa=
 \min\left\{
 \left\lfloor\frac{1000(A m_-+F(x))}{\delta x}\right\rfloor,
 \left\lfloor\frac{1000(A m_-+F(z))}{\delta z}\right\rfloor
 \right\}.                                                   \tag{2}
$$

Indeed the chord of $A m_-+F(W)-\delta\kappa W$ is nonnegative.
Take the largest certified ratio across the tests. Its plane term was
previously discarded. Intersect the surviving intervals with the strict
proper-resultant weight intervals; take the smaller plane cap on each
intersection. Missing intervals have already been excluded by a proper
quotient resultant and are charged in that branch. No gap is omitted.

For numerical convenience the checker may weaken $\kappa$ until the
centered second-moment numerator at both weight endpoints is nonnegative.
This does not assert feasibility or discard any component. It preserves
(2) and makes all later square bounds nonnegative on the entire interval.

## Bound the weighted deficit directly

For a site order $i$, put
$\lambda=\min(l,(i-1)_+)$, $a=l+1$, and choose $h>a>0$.
Then

$$
\begin{aligned}
 i(l-\lambda)&\le i(a-i)_+,\\
 4h(h-a)i(a-i)_+&\le a^2(i-h)^2.                              \tag{3}
\end{aligned}
$$

For $i\le a$, the second inequality is exactly

$$
 a^2(i-h)^2-4h(h-a)i(a-i)=((2h-a)i-ah)^2\ge0.
$$

For $i\ge a$ its left side is zero. At $i=0$ the weighted
clipping loss is zero as required. Let
$M=(b-1)(2W-bd)$, retain $I\ge\kappa W$, and use $h=b/2$.
The factorial moment bound supplies

$$
 S=M+nh^2-(2h-1)\kappa W\ge\sum_x(i_x-h)^2.
$$

The two correction sums therefore obey

$$
 \sum_x\lambda_x\ge nl-\frac{S}{4(h-a)},\qquad
 \sum_xi_x\lambda_x\ge l\kappa W-\frac{a^2S}{4h(h-a)}.          \tag{4}
$$

The first inequality is the inherited unweighted square bound. The second
uses (3), replacing its previous penalty $aS/(4(h-a))$ by
$a^2S/(4h(h-a))$. Since $a<h$, this is strictly smaller whenever
$S>0$. It introduces no new geometric assumption. The verifier rounds
$S/(4(h-a))$ upward to thousandths and both correction sums downward.
Each resulting graph coefficient is bounded at both weight endpoints.

## Exhaustive allocation and the small-head branch

The primary and companion orders are 228 and 354, with drops
one and two. Quotient orders are 500 and 550, the allocation coefficient
is 1557, and the unconditioned richness cutoff is $K=71036$.
The two slope boards have parameters $(7,2,14,205)$ and
$(9,3,18,76)$, with strict column surpluses 3,599,279 and
5,567,340,135.

For zero, one and two rich heads, retain primary/companion orders 204/318,
quotient orders 422/800 and allocation coefficient 2050. The richness
cutoff remains 71036 throughout; the branch does not redefine a rich
head. The unconditioned order-354 equation bounds the total head count
before this choice. The same determinant theorem permits both pairs of
ordinary equations. This distinction matters because the uniform new
orders give a bill of 2,255,980,570 in the two-head branch even at the
smaller error count 536,040,000. That calculation leaves safety undecided. Within the retained 204/318
determinant branch, keeping the weight intervals lowers the two-head bill
at 536,043,000 errors from **2,147,991,670** to **2,113,594,698**.
The zero- and one-head bills are 1,218,880,188 and 1,750,891,868.

At each larger head count the checker first tries a coarse valid price.
If needed it retains every quotient interval and uses (2). Only if that
price fails does it divide each plane interval into eight consecutive
integer intervals and repeat the stronger test.
For either actual slope degree separately, it computes the maximum of
the lower envelope of the available affine graph and resultant prices.
Endpoints and integers adjacent to every crossing suffice. The maximum
is exact for those affine majorants; no exact extremum of actual MCA
witnesses is claimed. The unchanged integer allocation then sums all
component fees under the value-degree budget.

Before pricing a rectangle with height lower endpoint $h_-$, use

$$
 o\le n-\max\left(0,\max_{1\le a<j}
 \left\lceil\frac{2ajC-j(j-1)(d-h_-)}{a(a+1)}\right\rceil\right). \tag{5}
$$

This follows by summing $(w-a)(w-a-1)\ge0$ over covered sites and
using the height-sensitive pair bound. It applies also when the inherited
bands supply no height upper endpoint. The theorem
`StrictWeightHeadMoments.covered_head_height_bound` checks the finite
inequality. The verifier independently checks the integer union minimum
by distributing the marks as evenly as possible. A rectangle whose lower
uncovered endpoint exceeds (5) has no witnesses and is recorded as empty.
For 51 full cores and $h_-=650000$, this reduces the uncovered cap
from 17,400,918 to 14,850,918 and the coarse bill from 2,152,748,890 to
2,030,960,151 at the stated target. No actual witness is removed without
this necessary condition.

If a parameter rectangle still exceeds budget, the checker bisects its
closed integer height or uncovered-site interval and checks both children.
It makes no inference from sampled parameter values. All leaves must pass.
The moving-center board proposals use the exact affine surplus and are
accepted only after checking the original column sums, the quadratic
majorant at every possible integer occupancy, and both uncovered-site
endpoints. An independently valid ordinary board is always available.

## Validation and scope

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/WeightedClippedMoment.lean
python3 -B scripts/probes/probe_coupled_quotient_moments.py --local-only
python3 -B scripts/probes/probe_coupled_quotient_moments.py
```

Local controls check 45,592 rational weighted-square identities, 600
independently computed graph bounds including interior weights, 600
quotient samples reconstructed from direct monomial sums, and 600 exact
weight and plane covers. The production quotient census has 104,782
weight intervals, of which 10,219 survive. All seven Lean axiom reports
use only `propext`, `Classical.choice`, and `Quot.sound`. The verifier
rejects optimized Python and caps address space at 4 GiB on Linux.

The full-core branch has completed with cap **2,147,398,114**. It checks
322 head counts, 1,220 uncovered bands and 6,080 height cases, including
449 restrictions from (5) and 142 empty rectangles. It performs 2,795,100
determinant and 91,845,006 transverse comparisons. The largest accepted
bill is at eleven heads, $82042809\le o\le82409474$, and
$1000000\le h_0\le1199999$, with primary caps $(79215,445)$
and companion caps $(59349,687)$.

The ordinary-core branch also passes, with cap **2,130,927,531**. It checks
328 head counts, 1,226 uncovered bands and 6,089 height cases, including
452 restrictions from (5) and 145 empty rectangles. Its determinant and
transverse counts are 5,499,372 and 56,860,250. The full-core branch uses
102 refined trials; the ordinary-core branch needs none. No recursive
subdivision is needed after the height restriction.

Two complete replays give the same maxima. The worst accepted bill is **2,147,398,114**, leaving **85,534** below the literal
budget **2,147,483,648**. Monotonicity and the inherited width reduction give
the claimed unrestricted written safety endpoint. Together with the
[known failing configuration](mca-two-rank-drops.md), the written first-failure
interval is **[536,043,001, 553,648,128]**.

At 536,050,000 errors, the separate eleven-head rectangle
$82435142\le o\le82801808$, $1000000\le h_0\le1099999$,
still gives 2,153,700,470 with one plane piece and
2,152,933,167 with eight. The certificate leaves safety undecided at that count.

The surface geometry, factor assignment and numerical allocation remain
outside Lean. The [end-to-end Lean bound](received-line-integer-occupancy-reserve.md)
gives first failure at or after **531,935,001**. The written improvement
concerns only second-prime quarter-rate MCA.
