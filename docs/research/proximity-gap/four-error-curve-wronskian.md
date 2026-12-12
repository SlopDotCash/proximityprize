# A four-coordinate bound on the high-multiplicity curves

Let $n\mid p-1$ for a prime $p$, let $k/n$ be one of the four prize rates,
and evaluate on any multiplicative coset of size $n$. Write
$P=\binom n{k+1}/n$ and let $L(t)$ be the largest list at $t$ or more
joint agreements, for any positive width. Then, uniformly as $n$ grows,

$$
       p\ge n^{12/7}\quad\Longrightarrow\quad
       L(k+2)=O\left(P n^{-31/21}\right).                 \tag{1}
$$

This strengthens the [two-coordinate curve estimate](four-error-surface-punctures.md)
in both the exponent and the field range. It is a written asymptotic
estimate. It does not give the numerical list threshold at length $2^{30}$.

[The Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/FourCoordinateWronskian.lean)
establishes the finite sums of orders in both Wronskian arguments,
the four-coordinate bound on the common zeros and the implication
from the support and height inequalities to $n\ll h^7e$. The curve
construction and its application to the list remain written arguments.

## Which part of the surface argument changes

Use the four-error columns of the linked proof, with the same retention
conditions. The auxiliary polynomial in the last two coordinates has
degree $O(n^{4/3})$ and multiplicity at least $D\gg n^{2/3}$ at each
projected point. All arguments up to the low-multiplicity bound use only
$p\gg n^{4/3}$ with sufficiently large implied constant. In particular
the largest exponents for the independence test are $O(n^{4/3})$.
Low-multiplicity components away from the remaining curves account
for $O(n^{4/3})$ points. Lift each remaining curve to the ordered tuple,
retaining just irreducible components containing a counted tuple on
the indicated open chart. Their degrees $e$ in affine four-space satisfy
$\sum e=O(n^{2/3})$ by the bounded degree of that lift.

For $e<n^{1/4}$ use the [independent pair argument](four-error-surface-punctures.md#4-low-and-high-component-multiplicities)
unchanged. Its total is
$$
 O\left(n^{2/3+1/12}\sum e+(n^{2+1/4}/p)\sum e\right)
        =O(n^{32/21}).
$$
For larger $e$ we count on the lifted curve itself. We prove the bound
$$
                         O(n^{4/7}e^{10/7})                 \tag{2}
$$
per curve. Its sum is $O(n^{4/7}(n^{2/3})^{10/7})=O(n^{32/21})$.
Thus each column has $O(n^{32/21})$ retained tuples.

## The surface has no relation between two independent monomials

Write $C$ for one of the lifted curves with $e\ge n^{1/4}$ and
$x_1,\ldots,x_4$ for the coordinates. Work over the algebraic closure.
Choose a retained tuple on $C$. There is a unique irreducible surface
$S$ through this point in the two locator equations. Indeed for **any**
two coordinates $z,w$ the elementary symmetric functions of the
complementary pair are determined regularly near that tuple by the
invertible two by two system. The complementary roots are distinct
there. Thus the projection to $z,w$ is étale locally at the tuple.
The component has degree bounded by an absolute constant by Bézout,
contains $C$ and dominates the coordinate plane for every such pair.

For any two independent integer exponent vectors, the corresponding
Laurent monomials are algebraically independent on $S$. Pick two
columns $z,w$ of the exponent matrix with nonzero minor. Use the
good corner of their plane from [the chart argument](four-error-surface-punctures.md#2-a-rational-chart-and-independent-jets),
with local coordinates $r,s$ given by $z,w$ or their respective
inverses. The complementary sum is regular there and the product is
a unit since the two required Hankel determinants are nonzero.
Consequently the complementary roots and their inverses are integral
over the local ring. Give $r,s$ positive integer weights and use the
valuation on the rational function field given on polynomials by
the least monomial weight. Extend it to the finite function field
extension of the surface. Both complementary coordinates have value
zero by integrality of them and their inverses. In any proposed
nontrivial Laurent polynomial relation between the two monomials,
one can choose the weights so all its different terms have distinct
values, since the minor is nonzero. There could be no cancellation
at the unique least value. This also proves that a single nonconstant
character of the ambient torus is nonconstant on $S$.

On the smooth projective normalization of $C$ use the height $H(f)$
equal to the pole degree of a rational function, with constants of
height zero. Each $H(x_i)\le e$, and at least one is at least $e/4$.
Indeed the affine coordinates and one pull back the hyperplane series.
Their joint pole divisor has degree $e$, as the projective coordinate
sections have no common zero. The genus is $O(e^2)$ by a general plane
projection. Write $Z$ for the set of coordinate zeros and poles, of
size at most $8e$.

For an integer $h$ with $1\le h\ll(n/e)^{1/7}$ we have $e/h\to\infty$
uniformly in this range of $e$. A nonzero exponent of sup norm at most
$h$ therefore gives a nonconstant function on $C$, since the equation
that it be constant would cut $S$ properly in degree at most $4h$
after clearing denominators. Furthermore if two independent such
exponents have heights at most $H$ on $C$, then
$$
                              e\ll hH.                       \tag{3}
$$
Indeed their plane image on $C$ is a curve of degree at most $2H$
by pulling back a generic line. Substituting into its equation and
clearing denominators gives a polynomial of degree $O(hH)$ which
vanishes on $C$ and cuts $S$ properly by independence on $S$. Apply
Bézout again.

## Independence of the powers on the curve

Take
$$
            h=\lfloor c(n/e)^{1/7}\rfloor
$$
with a sufficiently small absolute constant $c>0$. This tends to
infinity uniformly. All the monomials
$$
           f_I=(x_1^{I_1}\cdots x_4^{I_4})^n,\qquad
                          I\in\{0,\ldots,h\}^4
$$
have a joint pole divisor of degree at most $4nhe<p$, since
$e\ll n^{2/3}$ and $p\ge n^{12/7}$. Every linearly independent
subfamily, and every basis of a subspace of their span, has a
nonzero ordinary Wronskian. At a place away from the poles choose
an adapted basis of strictly increasing orders. The joint pole
bound puts all these orders below $p$, so their Vandermonde is
nonzero. See also the [local Wronskian proof](quarter-split-wronskian-suborbits.md#self-contained-wronskian-gcd-bound-in-large-characteristic).

Suppose there is a minimal dependence among $t$ monomials. Let $H$
be the largest height **before taking the $n$th power** among the
quotients of two corresponding monomials. The exponent differences
have rank at least two over the rationals. Rank zero cannot occur
and rank one would give a relation between distinct powers of one
nonconstant function, by taking a primitive generator of the rank-one
lattice. Thus (3) gives $H\gg e/h$.

We need the following consequence of the product formula,
$$
                         nH\ll t^2e^2.                       \tag{4}
$$
For clarity, take the Wronskian differential $W$ of any $t-1$ of the
functions in the dependence. Omitting any other one changes it by a
nonzero constant, by minimality. It is a nonzero differential of
tensor degree $q=(t-1)(t-2)/2$. At each place of $Z$ omit the function
of least order. This gives
$$
 \operatorname{ord} W\ \ge\
 \sum_I\operatorname{ord} f_I-\min_I\operatorname{ord} f_I-q ,
$$
with the indices in this dependence. Elsewhere $W$ is regular.
The sum over $Z$ of the first term vanishes. The sum of the negative
minima is at least the height of every quotient $f_I/f_J$, since
the sum of the orders of $f_J$ vanishes and subtracting the minimum
from its order dominates the pole order of $f_I/f_J$. The degree
$q(2g-2)$ of $W$ now gives (4).

One also has
$$
                         t\le (h+1)^3(1+4H/e).             \tag{5}
$$
Fix the exponents on all coordinates except one of height at least
$e/4$. The spread of the remaining exponents is at most $4H/e$
by taking a quotient. This proves (5). If $H\le e$, (4), (5) and
(3) give $ne/h\ll h^6e^2$. If $H>e$, (4) and (5) give
$n\ll h^6H\ll h^7 e$, since $H\le4he$. In either case
$n\ll h^7e$, impossible for small enough $c$. All the $f_I$
are independent.

## Counting the grid points

Put $m=(h+1)^4-1$. Take the Wronskian differential of the $m$
functions $f_I-1$ for $I\ne0$, divided by the product of **all**
the $f_I$. This nonzero differential has tensor degree $q'=m(m-1)/2$.
At every counted place off $Z$, all four coordinates are $n$th
roots of unity. The adapted orders of the differences are at least
$1,\ldots,m$, giving differential order at least $m$. Distinct
counted points on the curve each have a place above them.

At a place of $Z$, expand the Wronskian by multilinearity. Every
nonzero term uses all but one of the original $f_I$, including
the possibility of using the constant $f_0=1$. After division the
order is at least $-\max_I\operatorname{ord} f_I-q'$. The maxima
sum to at most $4nhe$ by the coordinate zero divisors. The product
formula gives
$$
 m\#\{\text{counted points}\}\le4nhe+q'(2g-2+|Z|).
$$
Dividing by $m$ gives $O(ne/h^3+h^4e^2)$, which proves (2).

Finally the [row count and exceptional cases](four-error-surface-punctures.md#5-many-quadruples-or-a-nearly-rational-received-word)
remain valid throughout $p\ge n^{12/7}$. The shifted graph needs
$n\min(n^2,p)\gg n^{5/2}$, and the other subgroup sizes also suffice.
The exceptional contribution $O(P\sqrt{\log n}\,n^{-3/2})$ is
$O(P n^{-31/21})$. The robust messages contribute
$O(\binom n{k+6} n^{32/21}/n^4)=O(P n^{-31/21})$ as well. This
proves (1).

## Interpolation with the characteristic bound

For each fixed $\tau>0$ and $p\ge n^{5/3+\tau}$, replace $h$ in
the large-curve argument by
$$
 h=\left\lfloor c\min\{(n/e)^{1/7},p/(ne)\}\right\rfloor.
$$
This still tends to infinity uniformly and the common pole bound is
strictly below $p$. The term $h^4 e^2$ only decreases. An additional
$O(n^4e^4/p^3)$ per curve covers the increase in $ne/h^3$. The small
curves still contribute $O(n^{32/21})$ since $n^{35/12}/p\le n^{5/4}$.
Using $\sum e=O(n^{2/3})$, summing the new term and dividing by
the row count gives
$$
 L(k+2)\ll_\tau P\left(n^{-31/21}+n^{11/3}/p^3\right).
$$
