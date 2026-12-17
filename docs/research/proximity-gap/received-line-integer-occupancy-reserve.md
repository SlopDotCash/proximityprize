# Integer occupancy pays repeated linear cofactors

At half rate the new second-prime certificate covers **311,950,000** errors,
an increase of **1,660,099**. At quarter rate it covers **531,935,000**,
an increase of **69,750**. The improvements use different arguments.
Half rate changes the interpolation and allocation. Quarter rate counts
how many agreement cores pass through each coordinate.

This note accompanies `ReceivedLineOccupancyGeometry`, `ReceivedLineOccupancyReserve`,
and `ReceivedLineOccupancyPopulation`. The new reserve is unconditional, characteristic
free, and applies to every nonzero surface, including repeated factors and coordinate
content. The production counting theorem still uses its existing characteristic guards
for logarithmic derivatives.

Let the received line at coordinate x_i be Y=u_i+Z v_i. Let p distinct polynomial
heads A_j(X)+Z B_j(X) have coordinate degree at most d and cropped agreement cores
C_j of exactly c sites. Suppose distinct cores meet in at most d sites. Write n for
the number of sites, w(P) for coordinate/value weight, b(P) for value degree, and
R(P) for the sum of received-line mixed orders. For any error parameter e, put
lambda(P)=w(P)+e b(P)-R(P), with signed integer subtraction.

Set r=p-1. For integers 0<=u<=v, define

```
K = (v-u)(u+v+1)
L = 2(v-u)r-K
A = r(r-1)d-2vrc+v(v+1)n
B = Ke-A.
```

If L>=0, every nonzero P satisfies

```
L w(P) + K lambda(P) >= b(P) B.
```

Here r(r-1) uses the natural predecessor. The r=0 case has product zero.
`received_reserve` proves this for the actual polynomial heads and received-line
orders. It assumes neither an abstract nef class nor a supply of compatible scalar
sections. The parameter e is arbitrary: the e terms cancel in the inequality.

## Proof

Orient the surface over K[Z], with X the coordinate and Y the value. An irreducible
factor of positive Y degree is primitive in Y. If its X=x fibre were zero, X-x
would divide every coefficient, contradicting primitivity. Its mixed order at
any received point is consequently at most b. This is `irreducible_order_le`.

Restrict to a polynomial head which is not contained in the surface. At each
core site, the full mixed order divides the restriction as a power of X-x.
Distinct sites give comaximal factors because their coordinate differences are
nonzero field constants. The restriction degree is at most the weight, so its
core contact sum is at most w. These are actual multiplicity statements over
K[Z], with no scalar specialization or genericity assumption.

An irreducible surface contains at most one distinct monic head factor. Choose
r=p-1 avoiding heads. Let o_i count their cores through site i and let a_i be the
local order. Then

```
0 <= a_i <= b,
sum o_i = rc,
sum o_i(o_i-1) <= r(r-1)d,
sum o_i a_i <= rw.
```

Both adjacent-root quadratics (o_i-u)(o_i-u-1) and (o_i-v)(o_i-v-1) are nonnegative
because o_i is integral. Multiply the first by a_i and the second by b-a_i.
Summation gives K R <= 2(v-u)rw+A b, exactly the stated charge. This is the
integer-scaled version of the written `IntegerHeadOccupancy` inequality. The new
work supplies the polynomial hypotheses and closes factor multiplicities.

A nonlinear irreducible avoids all p heads. `nonlinear_price` proves the stronger
version with r=p for that factor. The present production certificate uses the
uniform r=p-1 version for its arbitrary cofactor.

Value-degree-zero factors have nonnegative lambda by the ordinary coordinate
root count, including excess contact. Their L-weight charge is also nonnegative.
Weight, value degree, and received order are additive on products. Factorization
therefore proves the reserve with all multiplicities. For f dividing Q this gives

```
L w(f)+K lambda(f)+(b(Q)-b(f))B <= L w(Q)+K lambda(Q).
```

No squarefree reduction or positive loss assumption was introduced.

## Operational allocation

A parent weight cap W and loss cap T give the right side L W+K T. Let l=b(Q),
b=b(f), Wbar=W-(l-b)d, and S=(l-b)(B-Ld), with B>=Ld. Choose k so that Lk<=S
and k<=Wbar-bd. Split at w(f)<=Wbar-k. The low branch uses its smaller weight;
the high branch has

```
lambda(f) <= max(0,T-floor((S-Lk)/K)).
```

`split_price` proves the integer rounding. Both branches feed the existing fixed
Hasse price, then share the companion's degree once over all large assignments.
The extra guard k<=Wbar-bd keeps the low-branch degree/characteristic price valid;
it was caught by the independent replay before certifying the tables.

The pipeline also supports the original cofactor loss cap with (L,K,B)=(0,1,0),
and the three-section compatibility reserve with (1,2,t-d). This allows half
rate without imposing the quarter-only inequality 2d<=t.

## Checks and boundaries

The exact algebra probe checks 5,040 local occupancy cases, 8,064 polynomial
reserve instances, and 16 product-additivity cases. Its polynomial controls
include repeated linear factors, nonlinear factors, and coordinate content.
These are controls of the field-uniform Lean proof, not small-field evidence for
a production threshold.

Distinct heads are essential. With three identical zero heads, disjoint singleton
cores on three sites, P=Y and d=e=0, all other core bounds hold but the purported
charge would read -6>=-2. The high-weight zero-loss example Y-X^(n-e) also remains
possible. The theorem gives a combined weight/loss reserve rather than universal
positive loss for every linear factor.

At the existing half-rate parameters e=310289901, d=536870911, c=n-e-255, none of
the adjacent-root choices with p<=7 and L>=0 gives B-Ld>0. Eight heads allow
(L,K,B)=(6,22,3310583064), giving excess 89357598/22 at weight d. That cannot repair
the existing zero-head bottleneck. Half-rate improvements must also change the
interpolation/allocation, which the general pipeline permits.

The production checks below include the operational clients. The reserve alone
is not a claim of closing an unsettled prize cell.

## Checked production results

Both certificates are end-to-end Lean safety theorems for length 2^30, every
injective evaluation grid, and every positive interleaving width. They require
field cardinality at least 2^159 and the characteristic guards below. Each has
a specialization to the literal second prime P2. These are not BLS-only bounds.

| Rate | Safe errors | Gain over previous applicable Lean result | Heads | Scalar cap | Characteristic greater than |
|---|---:|---:|---:|---:|---:|
| 1/4 | 531,935,000 | 69,750 | 9 | 2,147,042,784 | 1,638,423,835,668 |
| 1/2 | 311,950,000 | 1,660,099 | 6 | 2,128,333,349 | 4,089,298,511,110 |

The scalar budget is 2^31. The respective slacks are 440,864 and 19,150,299.
The quarter operational `RankReview.mcaAnswer` lies in
**[531,935,001, 553,648,129]** on every smooth P2 domain. Half safety gives the
first-failure lower bound **311,950,001**. No new half failure witness is claimed.

Quarter uses order-28 primaries and the occupancy reserve at p=3 through 9,
with the previous compatibility reserve at p<=2. Its worst sector is p=3,
parent degree 52. Half uses order-44 primaries, retaining the last available
value-degree layer, and ordinary cofactor loss. Its worst sector is the six-head
tail, parent degree 56. The half gain comes from changed interpolation choices
and shared companion-degree allocation.
Neither rate adds heads compared with its previous applicable certificate.

The independent numeric replay checks all 25,080 quarter branches and all 23,982
half branches, plus respectively 95,902 and 79,064 direct/interior price controls.
It independently compares finite row/column sums with closed formulas. At quarter
rate, 356 old-price rows fail this same allocation. The first encountered
numerator ceiling is 797018633 against allocation 796043517. This comparison
excludes only that allocation with those old prices, not all older methods.

The generated certificates use `List.replicate` for constant runs and separate
small definitions for each head count. They have 923 and 647 lines. Nine new
Lean modules pass the required narrow checks. All 37 printed axiom reports use
only `propext`, `Classical.choice`, and `Quot.sound`. Six are empty. The complete
quarter answer build and the final half/deflation build also pass.

## Reproduction

```
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineOccupancyGeometry.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineOccupancyReserve.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineOccupancyPopulation.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineOccupancyQuarterCertificate.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineOccupancyQuarterSafety.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineOccupancyQuarterAnswer.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineOccupancyHalfCertificate.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineOccupancyHalfSafety.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineHeadDeflation.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ReceivedLineOccupancyQuarterAnswer ArkLib.Research.ProximityGap.Frontier.ReceivedLineOccupancyHalfSafety ArkLib.Research.ProximityGap.Frontier.ReceivedLineHeadDeflation
python3 scripts/probes/probe_received_line_occupancy_geometry.py
python3 scripts/probes/probe_received_line_occupancy_quarter.py
python3 scripts/probes/probe_received_line_occupancy_half.py
```

The JSON files contain finite choices only. Lean kernel reduction verifies their
encoded inequalities. The probes do not supply trusted computation to Lean.
Each probe caps its address space at 4 GiB.

## Stronger all-head reserve after deflation

`ReceivedLineHeadDeflation.actual_head_free_divisor` constructs a divisor P of
the interpolant Q preserving every actual retained scalar-section root, and
avoiding every selected head. Choose such a divisor of minimal value degree.
If a head factor divided it, the quotient would preserve all these roots because
each retained section is outside the head. Its value degree would be smaller.
Thus **all powers** of all selected head factors are removed. The statement does
not assume the quotient retains roots without proving it.

`deflated_weight` proves

```
w(P) <= W-(b(Q)-b(P))d.
```

`head_free_price` proves the reserve with r=p for this head-free surface, including
its repeated linear factors and coordinate content. `deflated_loss_le` transfers
the original signed loss budget whenever an actual large nonnegative component
supplies the avoiding-section argument. It uses the already proved quotient
nonnegativity, not a new geometric assumption. An exact polynomial control
removes five head copies and preserves three section roots.

This stronger deflation step is **not used in the production certificates above**.
To integrate it, the allocation must track the original degree l and the
remaining degree l', with weight cap W-(l-l')d and the original loss cap T(l).
Replacing T(l) by T(l') without paying for removed contacts would be unjustified.
The current certificate deliberately retains the uniform r=p-1 reserve.

The written P2 safety endpoints [536,043,000](coupled-quotient-moments.md) at quarter rate
and [314,030,000](mca-nef-alternative.md) at half rate remain
stronger by 4,108,000 and 2,080,000 errors. The new results close part of the
formalization gap. Both exact prize cells remain open. Recent stronger BLS MCA results require the larger BLS
field regime and do not supersede these P2 gains.
