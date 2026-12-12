# Two degrees for the polynomial solution count

This note continues the [quotient argument](telescoping-quotient.md).
Use the same prime fields $p\ge P_{\rm BLS}$, $n=2^{30}$ distinct
evaluation sites and arbitrary positive width. For any received word,
the number of codewords with at least $A$ joint agreements is at most
$\lfloor p/2^{128}\rfloor$ at the counts below.

| Rate | Agreements $A$ | Safe errors | Gain over the quotient proof | First failure at least |
|---|---:|---:|---:|---:|
| 1/2 | 724,705,370 | 349,036,454 | 180,363 | 349,036,455 |
| 1/4 | 476,530,125 | 597,211,699 | 295,369 | 597,211,700 |
| 1/8 | 313,905,045 | 759,836,779 | 357,159 | 759,836,780 |
| 1/16 | 207,880,380 | 865,861,444 | 577,328 | 865,861,445 |

The [Lean certificate](../../../ArkLib/Research/ProximityGap/Frontier/SeparateDegrees.lean) checks the final inequalities on supplied rank, moment and loss counts. The geometric and rank bounds are written proofs. The [integer verifier](../../../scripts/probes/fourth_order_lists/separate_degrees.py)
includes both the primary rank and the auxiliary rank.
The [local checks](../../../scripts/probes/fourth_order_lists/local_band_four.py)
exercise the two new rank savings independently. The bounds leave
a gap to the [known failing lists](grand-list-experiments.md#what-still-needs-a-proof).

## Why keep two degrees?

The quotient test pays for an equation in two ways. If it involves
many derivatives or has high degree, its multiples use little of the
interpolation space. We can find another equation and cut the family
of solutions. If its multiples use too much space, we have to bound
the solutions of the equation itself. The second part is very sensitive
to the way we count the Taylor coefficients.

A monomial with many undifferentiated copies of $f$ can have large
degree even though its derivative weight is zero. A monomial with many
derivatives is constrained by a *different* budget. A single positive
weighted degree allows both kinds of monomials to spend the combined
budget. Here we put the initial value alone in one projective space,
and the derivative coordinates in a second. Each Taylor step charges
both degrees separately. The resulting bound grows only linearly in
the degree in the undifferentiated variable when the derivative weight
stays bounded.

One more change matters for quadratic equations in the fourth
derivative. Keeping the fifth Taylor coefficient as an extra unknown
costs one equation. We can give it the same grading as the preceding
derivatives. This permits a small quadratic factor, or a pair of
linear factors, to survive the quotient tests without overwhelming
the count. Both changes use standard projective degree calculations.
The new part relative to the preceding estimates here is their use
together with the shrinking Taylor prefixes and the choice of which
quotients to test.

## Incidence in a product of projective spaces

Work at a transcendental Taylor centre over the packed coefficient
field and extend to its algebraic closure. Write $c_i$ for the Taylor
coefficients there. Put $B=kn/A$. For a remaining equation of total
jet degree at most $d$ and derivative weight at most $w$ put
$$
                D=\max(1,d-1),\qquad W=w-3 .
$$
Both numbers are positive. They are local to this section, independent
of the interpolation caps. On coordinates $c_0,\ldots,c_j$ replace
$c_i$ by $z_i^i+\alpha_i$ for $i\ge1$, leaving $c_0$ alone. Choose
shifts avoiding the finitely many listed coordinate values. This
finite surjection has $j!$ distinct lifts of every listed point, as
the characteristic exceeds $j$. A polynomial of total degree $a$ and
derivative weight $b$ now has degree at most $a$ in $c_0$ and at most
$b$ in all the other coordinates together.

Compactify to $\mathbf P^1\times\mathbf P^j$ and use the embedding by
all monomials of bidegree $(D,W)$. A constraint of bidegree at most
$(rD,rW)$ homogenizes to a degree-$r$ constraint in that embedding.
Indeed its monomials split into $r$ factors of bidegree $(D,W)$.
If the initial constraints have bidegrees at most $(a_i,b_i)$ and
cut properly on the open chart, the sum of the embedded degrees of the
resulting components of dimension $s=1+j-\#\{i\}$ meeting this chart
is at most
$$
         [x y^j]\,(Dx+Wy)^s\prod_i(a_i x+b_i y).                  \tag{1}
$$
For the cases here this can be read directly from Hilbert functions.
For zero cuts start with $(a+1)\binom{b+j}{j}$ in bidegree $(a,b)$.
For one nonzero equation subtract the shift by its bidegree. For two
equations remove any common factors outside the open chart first.
No common factor meets it by properness. The two resulting forms are
coprime, so multiplication by the second modulo the first is injective
by unique factorization. Subtract the second shift of the first
difference. In all cases evaluate at $(a,b)=(tD,tW)$ and take $s!$
times the leading coefficient in degree $s$ in $t$. Each difference
differentiates the leading homogeneous part in the direction of its
bidegree, giving (1). Passing to the reduced union and discarding
components at infinity can only decrease the count. Decreasing the
degrees used in (1) also decreases its right hand side.

For a regular Taylor recurrence with all initial coefficients retained
or recoverable and all prefix cuts of length $r$ within $(rD,rW)$,
the [pinned incidence lemma](pinned-incidence.md#the-incidence-lemma)
therefore gives (1) times $B^s/j!$. Its finite-fibre hypothesis holds
because the truncated polynomial records the initial coefficients and
the substitutions are finite. We count only the finite list in question.
The remaining points of the chart need not solve the differential
equation beyond the truncation.

## Equations linear in the last derivative

On the open part of $G=S Y_4-P=0$ with $S\ne0$, first suppose $S$
omits $Y_3$. Use $c_0,\ldots,c_3$ alone. Apply the
[direct recurrence](telescoping-quotient.md#the-coefficient-omits-y_3)
to total degree and derivative weight separately. The proof of the
recurrence uses only addition of degrees, so it permits zero weights.
The denominator of $c_{4+h}$ is $S^{h+1}$, with numerator bounds
$$
                 1+(h+1)(d-1),\qquad 4+h+(h+1)(w-4).
$$
For a prefix ending there, clearing earlier terms to that denominator
preserves those bounds, both at most the corresponding entries of
$((5+h)D,(5+h)W)$. Earlier prefixes fit as well. Formula (1) without
cuts gives the multiplier
$$
                         4DW^3/6                                  \tag{2}
$$
in units of $B^4$.

If $S$ involves $Y_3$ then $w\ge7$. Keep $c_4$ and use the
[proper pole cut](telescoping-quotient.md#the-coefficient-involves-y_3).
For $c_{4+h}$ the denominator is now $S^h$ and the numerator bounds
are $1+h(d-1)$ and $4+h+h(w-4)$. These give the same prefix estimate.
The cut $c_k=0$ has bidegree at most $(kD,kW)$, including the initial
four units of derivative weight since $W\ge1$. The two equations cut
properly over the original field by the pole argument. Dimension on
the open chart is preserved under field extension and the finite
surjection. Thus (1) with $j=4,s=3$ gives the multiplier
$$
              \frac{A}{24n}(d W^4+4w D W^3).                      \tag{3}
$$
Use the greater of (2) and (3) when both cases are possible.

## A quadratic or several factors

Let the remaining product have degree at least two in $Y_4$. Work
with each factor $H$ separately on $H_{Y_4}\ne0$, counting shared
solutions as many times as needed. Keep $c_5$ as a coordinate with
derivative weight five. Use $H$ and the coefficient of $T$ in its
Taylor expansion as the initial equations. The second is linear in
$c_5$ with coefficient $5H_{Y_4}$, so the intersection is proper.
With bounds $d,w$ for this factor, the equations have bidegrees at
most $(d,w),(d,w+1)$ after lifting.

The [extended recurrence](extended-taylor-chart.md#one-more-coordinate)
holds with $c_5$ included in the weights. In detail, give $c_i$ weight
$u+ib$ for $0\le i\le5$. Put $J=ud+bw$ and $\eta=J-u-4b$.
For $h\ge1$, $c_{4+h}$ has denominator $H_{Y_4}^{h-1}$ and numerator
weight at most
$$
                 u+(4+h)b+(h-1)\eta .
$$
For $h=1$ this is exactly the weight assigned to $c_5$. At $h>1$
a term other than the unknown linear term uses slots of indices $i$
at offsets $a$ with total offset at most $h$. Its denominator exponent
is the sum of $(i+a-5)_+$, at most $h-2$. For at least two positive
excesses $i+a-4$ this follows by summing the offsets and subtracting
one for each. A single positive excess is at most $h-1$ since the
unknown term was removed. Clearing to power $h-2$ costs a total
weight at most $J+hb+(h-2)\eta$, the claimed bound. The last division
is legal because the binomial multiplier is nonzero.

With $(u,b)=(1,0),(0,1)$ this gives the required prefix bidegree.
Use (1) with $j=5,s=4$. The multiplier of $B^4$ is
$$
       \frac{d(2w+1)W^4+4w(w+1)DW^3}{120}.                        \tag{4}
$$
A second option uses $u=10$ and a nonnegative integer $b$. Make
shifted power substitutions of degrees $10+ib$ in all six coordinates,
and put $e=\max(10,b+\eta)$. Prefix cuts have ordinary degree at
most $re$ because $e\ge10,b$ and $e\ge b+\eta$. Ordinary Bézout for
the two equations and pinned incidence give the multiplier
$$
              \frac{J(J+b)e^4}{\prod_{i=0}^5(10+ib)}.              \tag{5}
$$

In (4) or (5) use the same option for all factors. The bounds evaluated
on the **product** cover the sum. For (4) the $d$ and $w$ in the two
leading factors add over the factors of the product. The other factors
are nondecreasing in both degrees. For (5) use additivity of $J$ in
the same way. This accounts for regular solutions on every factor
including those at intersections. Singular solutions already belong
to the earlier charge.

## Two further savings in the auxiliary rank

Restore the notation of the
[local band calculation](telescoping-quotient.md#initial-rank-in-the-auxiliary-space).
For a contributing row block with $y>0$ put $M=m+y-t$, $z=W+1-M$
and $S=x_1+x_2+x_3+x_4$. The evaluation points have
$t\ge x_1\ge x_2\ge x_3\ge x_4\ge0$, $M\le S\le W$ and $x_4\le c$.
Write $(i,j,a,r)$ for monomial exponents in order. We bound the span
of evaluations of monomials of weight $i+2j+3a+4r<y$. The earlier
reductions retain only
$$
 i+j+a+r\le t,\qquad r<\min(z,c+1),\qquad
 4i+3j+2a+r\le4t-M .
$$

### The rectangle in two coordinates

The last coordinate $R=x_4$ and the sum $S$ together lie in a
rectangle with side cardinalities $c+1,z$. This gives a further
reduction
$$
                         a+2r < z+c .                              \tag{6}
$$
To prove it put $h=z-1$ and $B'=S-R$. In the algebra of evaluations
on the rectangle, the monic vanishing polynomials in $S,R$ give the
basis $S^\alpha R^\beta$ with $\alpha\le h,\beta\le c$. Reduction
lowers ordinary degree. In degree $e$ modulo lower degrees, for
$0\le e\le h+c$ there are $u=1+\min(e,h,c,h+c-e)$ such monomials.
An alternate basis consists of $(B')^{e-b}R^b$ for $0\le b<u$.
Indeed a dependent combination would be homogeneous and supported
only on exponents outside the rectangle. Setting $R=1$ gives a
nonzero polynomial with at most $e+1-u$ terms and a zero of order
at least $e-u+1$ at $1$. This is impossible since the first as many
derivatives as terms give the falling factorial Vandermonde on the
exponents. They are distinct modulo the characteristic.

Give $B',R$ weights $3,4$. The resulting basis terms through degree
$e$ have weight at most $2e+h+c$, by the upper bound on $b$ at
each degree. If $a+2r\ge z+c$ then $(B')^a R^r$ exceeds that bound
at $e=a+r$. Since $B'$ has unique highest weighted term $x_3$, this
reduces the offending monomial strictly in weight. All reductions
can be repeated until every constraint holds.

Set $q'=\min(z,c+1)$ and $d_0=z+c$. To count only omissions disjoint
from the previous ones, use the following saving when
$$
 y-2-2d_0+q'\le t,\qquad
 4y-9-10d_0+5q'\le4t-M .
$$
For $r<q'$ and $a+2r\ge d_0$, these left sides bound the total
degree and $4i+3j+2a+r$, by substituting the weight cutoff for $i$.
Write $a'=a+2r-d_0,\ r'=q'-1-r$. The count becomes
$$
 J(y-3d_0+2q'-2)-J(y-3d_0-2),
$$
where $J(v)$ counts nonnegative quadruples of weights $(1,2,3,2)$
strictly below $v$. Here $2(q'-1)\le d_0$ ensures $a\ge0$ in the
reverse substitution. The two pieces at $z=c+1$ give the arithmetic
progressions in `Rectangle.extras`.

### Remove the middle planes

Adapt the [two ends estimate](band-rank.md) to order four. Require
$t\ge W$, put $a_0=\lfloor M/4\rfloor$ and $d=y+a_0-W-1$, and use
the saving only for $d>0$ with
$$
 5y\le5t-m+4,\qquad 5d\le y,\qquad 5d\le4q',\qquad
 5d-1<2(z+c).
$$
Put $\ell=\lfloor(4d+2)/5\rfloor$, $h=4d-\ell$,
$s=y-5d=W+1-a_0-4d$. Every monomial of weight below $y$ with
$i\ge s$ survives the preceding reductions. Its degree is at most
$W$. Its reversed weight is at most $4(y-1)\le4t-M$.
After subtracting $s$ from $i$ the remaining weight is below $5d$,
giving $r<q'$ and $2(a+2r)<5d$, as required.

In each such retained monomial replace $x_1^i$ by
$$
               x_1^{i-s}\prod_{a_0+\ell\le j<W+1-h}(x_1-j).
$$
This triangular change preserves the span since decreasing $i$
preserves the constraints. The changed columns vanish except on
the first $\ell$ and last $h$ planes of $a_0\le x_1\le W$.
Let $g(v)$ count nonnegative triples of weights $1,2,3$ through
$v$ inclusive. At $x_1=a_0+e$ we have
$3(x_1-x_2)+2(x_2-x_3)+(x_3-x_4)=4x_1-S\le4e$.
At $x_1=W-e$ we have $x_2+x_3+x_4\le e$.
Taking differences of consecutive coordinates thus gives the
additional saving
$$
   \max\left(0,F_4(5d)-\sum_{e=0}^{\ell-1}g(4e)
                        -\sum_{e=0}^{h-1}g(e)\right),
$$
with $F_4(v)$ counting unrestricted quadruples of weights $1,2,3,4$
strictly below $v$. The four eligibility inequalities are initial
intervals in $y$, and $d$ increases by five when $y$ increases by
four. This gives the four progression sums used by `Slab.slabs`.
The earlier split between row and column estimates is still arbitrary.

## Putting the counts together

Use the [same primary support](codimension-two-jets.md#interpolation-and-notation)
and the [same auxiliary caps](telescoping-quotient.md#removing-the-factors-one-at-a-time),
with the following multiplicities $l$ and total jet degree limits.
The two sequences start at derivative weight four and eight
respectively. Each successive entry increases the weight by one.

| Rate | $l$ | Linear limits | Higher degree limits | Multiplier rounded up |
|---|---:|---|---|---:|
| 1/2 | 39 | 19, 16, 12, 6 | none | 296 |
| 1/4 | 44 | 23, 21, 18, 14, 9, 2 | 4 | 791 |
| 1/8 | 60 | 31, 29, 26, 23, 19, 14, 7 | 7 | 2,420 |
| 1/16 | 55 | 39, 36, 33, 30, 26, 20, 13, 4 | 16, 9 | 7,031 |

For $q=\deg_{Y_4}G=1$, test the quotient inequality at one more
than each linear degree limit and at degree one for the next weight.
For $q\ge2$, do the same at $q=2$ using the second sequence and
degree two for the next weight. These tests suffice by monotonicity
of the loss in all three caps and $w\ge4q$. When the quotient
produces a proper cut, charge and remove one factor as in the
[deletion proof](telescoping-quotient.md#removing-the-factors-one-at-a-time).
When the tests run out, apply (2) and (3) at $q=1$. For $q\ge2$
use (5) with $b=5$ at quarter rate and (4) elsewhere. The two
options at a given rate apply to mutually exclusive final products,
so we take the maximum. The stated multiplier times $(kn/A)^4$
plus the [off-factor and deletion costs](cross-order-lists.md#a-bound-off-the-exceptional-regular-solutions)
is below the BLS budget in each case. The verifier checks the
primary contact inequality with the new $l$, both ranks, all
quotient losses and these final strict comparisons.

At one fewer agreement the half-rate primary contact inequality
fails with the listed multiplicity. At each other rate the same
test of the quotient loss fails for at least one retained boundary
case. Neither failure gives an over-budget list.
