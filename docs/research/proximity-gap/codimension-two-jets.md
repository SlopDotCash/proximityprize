# Which common factors obstruct order-four interpolation?

An over-budget list at any one of the following error counts forces
an order-four factor of **every** simultaneous interpolation polynomial,
with at least the multiplicity in the table. Moreover the part of the
list off the union of these factors has a strict upper bound, so
many words must actually solve the factors. These are necessary
conditions. Safety at these counts remains open.

| Rate | Errors | Required multiplicity | Total degree at most | Derivative weight at most |
|---|---:|---:|---:|---:|
| 1/2 | 349,771,139 | 30 | 103 | 53 |
| 1/4 | 598,338,898 | 32 | 128 | 68 |
| 1/8 | 761,205,828 | 39 | 168 | 83 |
| 1/16 | 866,772,171 | 37 | 235 | 100 |

Take $n=2^{30}$, any injective grid over a prime field $p\ge P_{\rm BLS}$,
and budget $\lfloor p/2^{128}\rfloor$. The proof applies to every
positive width by first packing the rows over a rational function field.
The two degree bounds apply even to the product of the distinct
obstructing factors. [Exact verifier](../../../scripts/probes/fourth_order_lists/codimension_two.py)

A [further reduction](exceptional-hits.md) forces singularity at almost every hit on at least $10^{34}$ trajectories.

## Idea

The [first calculation with several equations](extended-taylor-chart.md#several-equations-through-order-four)
depends on the entire gcd. To separate genuine obstructions from
incidental factors, use all mixed derivatives and impose a high
multiplicity at each listed jet. One could compress in five variables.
The expensive parts of the set have at most **two transverse directions**.
Taking Frobenius coefficients just on these parts improves the degree
factor from five to two. An extra argument with the cofactor of each
individual factor permits the full multiplicity in the table, even though
the compressed equations themselves detect half that multiplicity.

## Interpolation and notation

Use the complete order-four partition support with parameters as follows.
Here $A=n-\text{errors}$, $L$ is a strict cutoff, $m$ is the contact
order, $v$ bounds total jet degree and $W$ bounds derivative weight.
Let $l$ be the required multiplicity above.

| Rate | $m$ | $v$ | $W$ | $L$ | $b$ |
|---|---:|---:|---:|---:|---:|
| 1/2 | 2330 | 3110 | 1601 | 1681425800869 | 47 |
| 1/4 | 2330 | 4102 | 2202 | 1101272824914 | 46 |
| 1/8 | 2850 | 6585 | 3249 | 883951493696 | 52 |
| 1/16 | 2850 | 8714 | 3734 | 584828520867 | 60 |

The verifier uses the [block counts](extended-taylor-chart.md) with
$(k-1)t<L$ in each layer and $L$ replacing $mA$. It uses a single
split between the two counts at each $t$, with the
[partition prefix formula](repeated-derivative-lists.md#4-reproducing-the-large-integer-counts)
expanded over the sixteen subsets of $\{1,2,3,4\}$.
The source surplus exceeds $L$. Take a basis $\mathcal Q$ of the full
kernel of the contact tests. Over the coefficient field $F$ it thus
has dimension greater than $L$. Every jet monomial coefficient has
$X$-degree below $L$, so these equations cannot all belong to a single
line over $K=F(X)$.

The strict cutoff satisfies $L+(l-1)(A-k+1)\le mA$. By
[mixed partial descent](frobenius-jet-lists.md#1-all-mixed-partials-vanish),
every listed jet belongs to the locus $Z$ in affine five-space where
each $Q\in\mathcal Q$ has multiplicity at least $l$. Define the locus
over the algebraic closure of $K$ by all partials through order $l-1$.
Give all its irreducible components the reduced structure.
View $X$ as a transcendental Taylor centre throughout the counts.
Give $Y_i$ weight $w_i=10+ib$ and put
$$
 J=10v+bW,\quad U=2J/l,\quad V=\lfloor2v/l\rfloor,\quad
 M_s=\prod_{i=0}^s w_i,\quad P_s=\prod_{i=1}^s\frac{n-k+i}{A-k+i}.
$$
All profiles have $p>lJ$ and $p>k$. Make the finite weighted
power substitution of the [weighted count](weighted-separant-lists.md)
with shifts avoiding the listed coordinates. Every listed jet has
$M_4$ distinct lifts. Separate the points of $Z$ on any component of
dimension at least three from the remaining points.

## Compression on components of high dimension

Suppose a polynomial $P$ over $K$ has order at least $q$ on an
irreducible component $C$ of codimension at most two. Put
$a=\lceil(2p-1)/q\rceil$ and form the pieces $H_r$ in
$P^a=\sum_{0\le r_i<p}Y^rH_r^p$ over the algebraic closure.
All pieces vanish on $C$.

Here is the local justification. Work at a smooth point of $C$
over the algebraic closure. These are dense by
[Stacks, Lemma 33.25.7](https://stacks.math.columbia.edu/tag/056V).
After choosing independent coordinate differentials, the component
in the completed local ring is a graph in at most two remaining
coordinates. Indeed the independent rows of its Jacobian solve
for the coefficients of those coordinates successively by homogeneous
degree, with the same invertible matrix at every step. The resulting
smooth graph has the dimension of $C$ and contains its germ, so they
coincide there. Write $z_1,z_2$ for deviations from the graph, with just
one deviation in codimension one. The coefficients of all monomials
in the deviations of degree below $q$ vanish as series on the graph,
since they are restrictions of the transverse partials divided by
factorials and $q\le l<p$. Thus $P^a$ lies in the ideal of the $p$th
powers of the deviations. That ideal is contained in the ideal of the
$p$th powers of the five original coordinate differences by Frobenius.
Reduction modulo this last ideal proves the assertion at the point by
the same monomial basis argument as for
[ordinary compression](frobenius-jet-lists.md#2-frobenius-coefficients-over-the-function-field).
The pieces are polynomials, so their vanishing extends to all of $C$.

Take coordinates of their coefficients in a $K$-basis of the finite
extension generated by the required roots. These projected polynomials
over $K$ vanish at every **$K$-point** of $C$, which suffices even when
the component is defined over an extension. For any nonnegative integral
weights giving $P$ degree $D$ with $qD<p$, each projected polynomial
has degree at most $2D/q$ by rounding as in ordinary compression.
If an irreducible polynomial $G$ over $K$ divides all projections,
then $G^p$ divides $P^a$ over the extension and over $K$. For the latter
implication project the quotient by a $K$-linear functional fixing $1$.

Apply this to every $Q\in\mathcal Q$ with $q=l$. We obtain a family
$\mathcal H$ of nonzero projected polynomials of weighted degree at most
$U$ and total degree at most $V$ vanishing on every listed jet on a
high-dimensional component. Fix any member $H$.

## The second equation on each factor

Take an irreducible factor $G$ of $H$ over $K$ involving $Y_4$, of
weighted degree $j$, and put $x=j/U$. If $G$ occurs with multiplicity
at least $l$ in every $Q$, set its solutions aside. This is precisely
the allowed exception. Otherwise there is a polynomial $T$ coprime
to $G$ that vanishes on every high-dimensional listed jet on $G$,
of weighted degree $j'$ satisfying
$$
                            x^2 j'\le U.                          \tag{1}
$$

If any member of $\mathcal H$ is coprime to $G$, use that one.
Otherwise choose $Q$ with least multiplicity $r<l$ of $G$. By the
divisibility observation, $ar\ge p$ for $a=\lceil(2p-1)/l\rceil$.
Hence $2r\ge l$ since $p>l^2$. Write $t=r/l$ and $P=Q/G^r$.
Then $P$ has weighted degree at most $J-rj$.

Consider a high-dimensional component containing a listed jet on $G$
where $G_{Y_4}\ne0$. If the component is contained in $G=0$, then
$G$ has order one on a dense open there. Otherwise $G$ has order zero
on a dense open. Thus $P$ has order at least $l-r$ on the component
by additivity and closedness of the order condition.
Compress $P$ with $q=l-r$ and take a projected piece coprime to $G$.
Such a piece exists since $G$ does not divide $P$. Alternatively
use $P$ itself. Both choices work simultaneously on all these
components. Multiply the cheaper choice by $G_{Y_4}$ to cover the
remaining jets, retaining coprimality because $p>v$. The degree obeys
$$
         j'/U\le x+\min(l/2,1/(1-t))(1-2tx).
$$
For $x\ge1/2$ the last product is at most $2(1-x)$, by $t\ge1/2$.
Thus $x^2j'/U\le x^2(2-x)\le1$. For $x\le1/2$ the product increases
up to $t=1-2/l$ and decreases thereafter. Consequently
$$
 x^2j'/U\le x^2(l/2-(l-3)x)\le \frac{l^3}{54(l-3)^2}\le1
$$
by maximizing the cubic and checking the four values of $l$.
This proves (1).

## Counting the sections

Write $w=w_4$ and
$$
 E(j)=w+k(b+j-w),\quad B(j)=w+k(b+2(j-w)),\quad
 C(j)=E(j)^2(E(j)+3k(j+b)),
$$
$$
 T(j)=C(j)P_3+j B(j)^2P_2+j^2B(j)P_1+j^3.
$$
First omit jets where the leading coefficient of $H$ in $Y_4$
vanishes. It includes every lower-order factor of $H$. This omission
costs at most $R_3$ of [the extended chart bound](extended-taylor-chart.md#order-three)
using $V,U$ for total and weighted degree, with $M_3$ lifts. The
proof there uses only those two bounds. Use the integral weight bound
$\lfloor U\rfloor$ for the graph embedding, then increase it to $U$
in the numerical comparison by monotonicity.

On the remaining jets take each factor $G$ under consideration.
The two coprime equations give a lifted initial variety of dimension
at most three and degree sum at most $j j'$. On each component take
the first generically nonzero last partial of $G$ and the preceding
derivative as a regular equation. The leading coefficient restriction
ensures existence. This works even on components where the first
partial vanishes. The [graph degree](extended-taylor-chart.md#the-graph-degree)
bounds the open cost per degree by $C(j)P_3$. On the complementary
proper section the degree increases by at most $j$ and dimension
drops. Repeat with ordinary charts, costing the last three terms
of $T(j)$, exactly as in the
[singular stratum count](repeated-derivative-lists.md#2-a-bound-for-the-singular-set).
A smaller initial dimension can also use these bounds by starting
with the ordinary chart if needed. Both $E(j)\le xE(U)$ and
$B(j)\le xB(U)$ follow from their nonpositive intercepts. Thus
$T(j)\le x^2T(U)$, and summing by (1) costs at most
$$
                 \sum_G j j' T(j)/M_4 \le U^2 T(U)/M_4 .
$$

It remains to account for jets on no component of $Z$ of dimension
at least three. Begin with one $Q$ as a first cut in lifted affine
five-space. Whenever an irreducible component is contained in the
lift of $Z$, discard it if its dimension is at least three, since
its image under the finite map was already considered. Otherwise
on a component of dimension above two choose any defining partial
nonzero there and cut by it. After three cuts the remaining jets are
covered by components of dimension at most two and total degree at
most $J^3$. This uses the principal ideal dimension theorem at each
proper cut and the degree bound $J$.

On such a component $Q$ vanishes. If all last partials vanish there,
its leading coefficient vanishes and we descend to that nonzero equation
in fewer jets. Repeat until a first generically nonzero partial exists.
A nonzero constant equation cannot vanish. Use the ordinary chart
for the preceding derivative, of whatever order is reached, with
uniform agreement degree $D=w+k(b+2J)$. Compute the whole recurrence internally, including the steps through
order four. Then replace the first five output coefficients by the
five given initial coordinates. This retains finite fibres and recovers
every actual solution. The cost of each retained coordinate after
clearing denominators is at most $w+2kJ$, within $D$. Cut the exceptional set by
the generically nonzero partial and repeat in lower dimension.
The total bound off the exceptional common factors is therefore
$$
               R_3+\frac{U^2T(U)+J^3(D^2P_2+JDP_1+J^2)}{M_4}.
$$
The verifier checks that this is strictly below the BLS budget in
each row. The comparison uses no assumption about the gcd of the
kernel. An over-budget list would have at least the difference
between its size and this bound on the exceptional factors.
Their product has degrees at most $\lfloor v/l\rfloor,\lfloor W/l\rfloor$
since its $l$th power divides every nonzero interpolant.

The unresolved step is to bound the number of solutions on those
repeated factors. The computation is a written reduction with exact
arithmetic. It gives no unconditional improvement of the safe radius
until the exceptional case has been handled.
