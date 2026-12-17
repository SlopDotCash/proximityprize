# A finite Taylor graph with a common base locus

The [eighth-rate calculation](eighth-cuts.md) spends its largest
auxiliary on three cubic cases. Can one keep those cubics instead?
For $(d,w,q)=(29,17,3)$ the [ladder degree](separant-ladder.md)
is too large even if every other charge is set to zero. But it
counts all functions in the filtration. Products of Taylor functions
occupy a smaller space because they vanish together at many points
on a deformation of the graph.

The [earlier subtraction](taylor-base-points.md) requires independent
gradients at the solutions. To use the common zeros while counting
all regular solutions, we retain a finite list of Taylor functions
long enough to perform every differential cut by a hyperplane.
We then bound the degree of this one graph. This separates two
tasks. We count solutions on the original graph over $F(X)$.
We move the coefficient polynomials only to bound a vector-space
dimension, after all differentiations have been performed.

## Counting on the graph

Work over $K=F(X)$ in characteristic $p$, with the
[scalar packing and jet notation](coupled-incidence.md).
Let $H$ be an irreducible order-four equation, $z=Y_4$,
$S=H_z$ and
$$
 \mathcal P=\partial_X+\sum_{i<4}(i+1)Y_{i+1}\partial_{Y_i},\quad
 R=\mathcal P H,\quad
 \mathcal V=S\mathcal P-R\partial_z,\qquad \mathcal D=\mathcal V/S .
$$
On $H=0$, $S\ne0$, retain the Taylor functions $c_0,\ldots,c_{k+400}$
and $Y_0^a$ for $1\le a\le 2401$. Here $c_i=Y_i$ through index
four and $(i+1)c_{i+1}=\mathcal D c_i$. Use the ordinary projective
degree $e$ of the closure of this affine graph, with constant one
among the coordinates. It contains the initial jet coordinates and
is isomorphic to the smooth open there. Assume $k>4$, $p>k+400$,
$e<p$, and $n/(A-k)\le7$ with $k<A\le n$.

**Claim.** The number of degree-below-$k$ polynomial trajectories
on this open with at least $A$ hits is at most $e$.

Use [differential cuts](differential-cuts.md) with the following
changes. At dimension $b$ a reduced integral component of degree $f$
contains at most $7^bf$ targets. Indeed the coefficient vector of
$\sum_{i<k}c_i(Z-X)^i$ consists of linear forms on the graph.
It determines the initial jets by translation, hence determines
the entire point on the open. On a positive-dimensional component
fewer than $k$ agreements can be fixed. Every other agreement cuts
by a proper hyperplane, so the assertion follows by counting
incidences and induction. A component of generic length at least
$7^b$ therefore pays for itself.

On an invariant component with $c_k=0$ let $W$ be its projective
coefficient image. We have $\deg W\le f$ by the Hilbert function
comparison for linear forms. The coefficients are differential
constants by Taylor telescoping. The
[stable-prime argument](differential-cuts.md#invariant-components)
then gives a generic evaluation slice at $X$ retaining the full
degree of $W$ in its affine part, since $\deg W\le f\le e<p$.
The affine graph slice $Y_0=\lambda$ for transcendental $\lambda$
is integral by localization and dominates the affine image slice.
Its degree is at least $\deg W$, again by the linear comparison.
But $(Y_0-\lambda)^{2401}$ is also a linear form on this graph.
Its section has length 2401 at the generic point of the slice,
by the successive quotients of powers of the nonzerodivisor
$Y_0-\lambda$. Thus $2401\deg W\le f$. Agreement incidence on
$W$ costs at most $7^b\deg W\le f$.

The original regular hypersurface is invariant since
$\mathcal V H=0$. Its first proper cut, if needed, is $c_k$.
At each remaining step remove the two classes just counted, including
all their intersections. Each other component admits a proper cut
by $c_k$ or by a derivative through order $7^b-1$ of a preceding
equation. Use the [generic length lemma](differential-cuts.md#derivatives-at-a-generic-point)
with $\mathcal D$ on the smooth open. All cuts are linear combinations
over $K$ of tail coordinates, since differentiating the coefficients
preserves $K$. They vanish on actual trajectories. One linear
combination avoids all remaining minimal primes, and the sum of
degrees with generic lengths cannot increase under proper hyperplane
sections of this open complete intersection. The total additional
order is at most $342+48+6=396$. Thus the retained coordinates
suffice, and dimension zero finishes the proof.

## The smaller degree estimate

For last degree $2\le q\le4$ take total degree cap $d$ and derivative
weight cap $w$ with $d\ge w\ge4q$, increasing $d$ if needed.
Put
$$
 E=d-1,\quad G=w-3,\quad L=k+1000,\qquad h=k+396 .
$$
Write $T(d,w,q)$ for the right side of
[the ladder estimate (1)](separant-ladder.md#a-degree-bound-for-the-graph)
and $\Phi$ for its normalized mixed directional derivative. Set
$$
 J(d,w)=\Phi\big((d,w),(E,G-1),(d,w+1),(E,G),(2E,2G)\big).
$$
Then the finite graph satisfies
$$
              \boxed{e\le L^4T(d,w,q)-h^4J(d,w)/6.}         \tag{1}
$$

### Differentiation and vanishing

Write $C_i=\partial_z^i H$, $u=R/S$,
$B=C_2$, $U=\mathcal P S$, $W_1=R_z$, $Z=\mathcal P R$, and
$$
 T_0=U-Bu,\qquad Q_0=W_1-Bu,\qquad
 F_0=Z-(U+W_1)u+Bu^2 .
$$
Then $\mathcal V S=ST_0$ and $\mathcal V u=F_0$.
For any polynomial in the original symbols and slots the derivative
under $\mathcal V$ is a multiple of $S$ after writing $R=Su$.
Consequently
$$
 \mathcal V T_0,\mathcal V Q_0\in(S,F_0),\qquad
 \mathcal V F_0+(T_0+Q_0)F_0\in(S).
$$
Assign local weights $3,1,1,2$ respectively to $S,T_0,Q_0,F_0$.
In the algebra generated by the original symbols and $u$, let the
filtration be generated by products of at least the designated
weight. The derivative of any coefficient is in $(S,F_0)$.
The displayed identities and the product rule increase the
filtration index by at least one. Thus the numerators
$$
 N_j=S^j c_{4+j},\qquad N_0=z,\qquad
 (5+j)N_{j+1}=\mathcal V N_j-jT_0N_j
$$
have weight at least $j$. Independently, the
[ladder recurrence](separant-ladder.md#why-adjoin-several-fractions)
with $t_i=C_{i+1}R^i/S$ presents them with total and derivative caps
$(1+jE,4+jG)$. Multiplying all finite graph coordinates by $S^h$
therefore gives sections of ladder level $L$ and weight at least
$h$, since $3(h-j)+j\ge h$ and $(L-h)E\ge2401$.

For the deformation use an independent formal symbol for each word
of $\mathcal P,\partial_z$ applied to $H$. A word with $a$ raising
and $b$ last partial operators has caps $(d-b,w+a-4b)$. Set to
zero words with an inner suffix of negative cap or ending in
$\partial_z^{q+1}H$. Differentiate by prepending letters with the
product rule, taking $\mathcal Pz=0$, $\partial_z z=1$.
No commutator identity is required for either recurrence.
This symbolic algebra maps to the actual expressions since all
discarded words vanish there. In the fraction algebra adjoining
$u$ use $R=Su$ throughout. Only finitely many words occur for
the indicated indices. Having computed both presentations in this
algebra, one may assign independent polynomials within the indicated
caps to all the remaining word symbols. The identities are
algebraic after clearing $S$. No differentiation of the assigned
polynomials is used.

### Counting the base points

As in [the finite free cover](separant-ladder.md#a-finite-free-cover)
replace $Y_i$ by $V_i^{12}$, multiply all caps by twelve, and move
the word symbols to independent generic polynomials over an algebraic
closure. Consider in the five original covered slots the equations
$$
                  H=S=R=W_1-U=BZ-U^2=0.                      \tag{2}
$$
We show that there are $12^5J(d,w)$ simple affine solutions with
$B\ne0$.

Homogenize in $a,b$ of degrees $(1,0),(0,1)$ with $V_i$ of degree
$(1,i)$. Work on the seven-dimensional open where one of $a,V_0$
and one of $b,V_1,\ldots,V_4$ are nonzero. Each orbit of the two
scalings has dimension two. The coefficient systems for the
symbols in (2) can prescribe values independently there, except
possibly for $R,Z$ when $b=V_2=V_3=V_4=0$. Indeed to realize
the specified weight use $b$ or a single nonzero positive slot
whose index divides twelve. Fill any remaining total degree with
$a$ or $V_0$. For $R,Z$ the weight can exceed the degree by one
or two before scaling, so an index at least two suffices when
$b=0$. On the possible exceptional locus of dimension at most
three, $H,S,W_1-U$ already impose three independent scalar
conditions. The generic intersection there has dimension at most
zero and cannot contain a two-dimensional orbit.

Elsewhere $B=0$ would force $U=W_1=0$ as well, giving six
independent conditions including $H,S,R$. This leaves dimension
at most one, again impossible. When $B\ne0$, (2) imposes five
independent conditions on values, using $Z$ for the last one.
This rules out either boundary $a=0$ or $b=0$ by the orbit
argument. In the affine chart $a=b=1$, conditional on the values,
all first derivatives of $H,S,R,W_1,Z$ vary independently since
their scaled caps include all linear monomials. A singular zero
there would impose one additional condition. These dimension
bounds follow by forming the incidence set with coefficient
parameters first and then taking the generic fibre.

The five bidegrees of (2) are twelve times the directions in $J$.
On the relevant open the transverse equations form a
[regular sequence at their common zeros](https://stacks.math.columbia.edu/tag/02JN).
The [Koszul resolution](https://stacks.math.columbia.edu/tag/08SH)
is exact there in positive degrees. As in the ladder proof, finite
generation makes its positive homology vanish at all sufficiently
large diagonal bidegrees $12s(E,G)$. Indeed it is supported on
the irrelevant complement and killed by a fixed power of
$(a,V_0)(b,V_1,\ldots,V_4)$. The same argument applies to the
kernel of restriction from the quotient to the union of the
simple point orbit closures. Fixed affine separators homogenized
using $a,b$ give surjectivity onto their values. Hence the number
of points equals the fifth backward difference of the ambient
monomial count. The twelvefold scaling fixes the residue classes,
so only the degree-five leading term contributes. This gives
$12^5J(d,w)$ as claimed.

### Subtracting simultaneous weighted jets

Above each point of (2) take $u=U/B$. Locally the graph is
described by $H=0$, $R=Su$, since $u=t_1/B$ and all higher
fractions equal $C_{i+1}R^{i-1}u$. On the graph
$$
                       S,\quad T_0,\quad Q_0,\quad BF_0
$$
are regular parameters. Adding them to $H,R-Su$ and eliminating
$u$ by $T_0$ recovers the transverse system (2). In particular
$S$ is a parameter, so these points lie in the closure of the
regular open. The four functions fit ladder levels at most their
local weights. For the last one use
$BF_0=BZ-(U+W_1)t_1+t_1^2$.
As $B$ is a unit here, the local filtration is unchanged.

At each such point retain coordinate monomials of weight below
$rh$. The local quotient has length $(rh)^4/(6\cdot4!)+O(r^3)$
by the four weights. The full ladder space at level $rL+O(1)$
surjects onto all these quotients together. Multiply parameter
monomials by fixed point separators, using the same four global
functions at every point. In increasing order of weight the
evaluation matrix is triangular with identity diagonal blocks.
Products of $r$ cleared finite graph sections vanish
in all the quotients, also after multiplication by the free
residue monomials of the cover.

To compare with the actual graph, use those products and all their
residue multiples. Clear remaining denominators by a common power
of $S$. In a sufficiently large ordinary degree cutoff $M$ add
columns for multiples of $H$ through multiplier degree $M-12d$.
Those columns have constant rank by injectivity. The rank modulo
them cannot increase on specialization. At the generic point this
computes the graph rank, since $H$ has degree $12d$ and is coprime
to $S$. On the actual cover further multiples and localization can
only decrease rank. The residues give $12^5$ independent copies
on that cover by freeness, even modulo $H$ and after localization.
Comparing leading coefficients in $r^4/4!$ therefore gives
$12^5 e\le12^5 T L^4-12^5Jh^4/6$. This proves (1).

## Extensions and verification

For $q>4$ the same proof applies using the
[fixed offset](separant-ladder.md#arbitrary-base-varieties)
in the ladder bound, truncating the sum at $j=4$ when $q>5$.
The fixed increase in residual levels is independent of $r$ in
the proof of (1). It can only enlarge the space used to realize
simultaneous jets and has no effect on the leading coefficient.

For $n/(A-k)\le8$ retain $Y_0^a$ up to $8^4=4096$ and the Taylor
functions through $c_{k+604}$. Assume $p>k+604$ and $e<p$.
The total extra order is at most $511+63+7=581$.
Use $L=k+1300$, $h=k+600$. Then $(L-h)E\ge4900>4096$ and the
same count gives (1). In both versions the generic slice is taken
over $K(\lambda)$ itself. Its integrality follows by localization,
including when its residue field is inseparable.

There is also a complementary total-degree bound at the original
$d$ when $d<w$. For $2\le q\le4$ it costs at most
$$
      (k+260)^4\sum_{j=0}^{q-1}
       \frac{(d-1)^{4-j}\prod_{i=0}^j(d-i)}{j!}.
$$
Use the ordinary ladder filtration at total cap $d-1$ and assign
$t_i$ total cost $i(d-1)$. The same formulas for $\mathcal V$
increase level by one. After homogenizing total degree alone,
the leading coefficient reduction in the ladder proof uses
generic forms of degrees $d,d-1,\ldots,d-j$ in projective
five-space. Their common zeros have expected codimension or are
empty, by incidence since each system is generated everywhere.
Taking successive differences of the ordinary binomial count
therefore gives the displayed products. Apply the original
[differential cut theorem](differential-cuts.md) in that filtration.

[TaylorBaseWeight.lean](../../../ArkLib/Research/ProximityGap/Frontier/TaylorBaseWeight.lean)
proves the parameter identities from the ratio derivative and
divisibility hypotheses, the increase in vanishing weight, the
numerator bound under the recurrence and unit pivots, clearing
and transport under specialization. The graph, comparison of
ranks, local lengths of the weighted quotients and resulting
population bounds remain written.

## Eighth-rate certificate

With the same fields, grids, length, dimension and widths as in
[eighth cuts](eighth-cuts.md), take $A=310731422$.
Then the first failure is at least **763,010,403**, improving
the earlier bound by 57,193 errors. The new proof uses only the
Primary, Small and Middle supports of that calculation.

The primary cutoff is unchanged. At $\ell=26$ the margin is 1974.
It becomes $-353$ at $A-1$, a failure of the fixed comparison.
The small support now leaves the following degree caps at successive
weights beginning at $4q$.

| $q$ | Total degrees |
|---|---|
| 1 | 71,69,67,65,63,61,59,57,54,51,48,45,41,36,31,25,18,10 |
| 2 | 63,60,58,56,53,50,47,44,40,35,30,24,17,9 |
| 3 | 52,49,46,43,39,34,29,23,16,8 |
| 4 | 36,31,25,19,12 |
| 5 | 5 |

All 54 first excluded tests have margin at least
$270446522145069733975049$. Use Middle on triples dominating one
of $(33,17,3),(28,18,3),(23,19,3),(10,21,2),(5,20,5),(11,20,4)$.
The weakest surplus minus loss is $596404186628928470879413274614$
at the first triple. Remove one missed factor and restart.

Use [the previous total](eighth-cuts.md#total-population) at the new $A$,
omitting the cubic charge and using $(71-d,21-w)$ for the Middle
aggregate. For the terminal sum maximize over partitions exactly
as before, taking the least of the earlier charge, (1) and the
ordinary total-degree bound on each nonlinear factor. The conditions
$7(A-k)\ge n$ and $k+400<p$ hold. For a factor charged by (1),
its right side is a degree estimate independent of the counting
argument. It is bounded by the total charge for the partition
containing it, below $10^{44}<p$. Thus the degree condition holds
before counting targets. For example, at $(29,17,3)$ the multiplier
$T=22809157/48$ and $J=2879975/6$ give a graph degree bound rounding
up to $128251252155741493729399723153133856349$.

| Maximizer by last degree | Rounded total ceiling |
|---|---:|
| $(0,0,0)$ | 6996451409363091653841731949119306252 |
| $(31,18,1)$ | 97474322254704654042845182844740229028 |
| $(30,18,2)$ | 144781840155914153204248265231316254696 |
| $(27,18,3)$ | 153963164344566389214277021504499936902 |
| $(31,17,4)$ | 147330103858615685313288744010059646764 |

The [verifier](../../../scripts/probes/fourth_order_lists/finite_taylor_graph.py)
checks 805 covered base counts by independent finite differences,
the weighted jet coefficient, 155,952 cofactor comparisons and 1,772
terminal triples. The maximum leaves $132023277392267214545133022401587583$
below the minimum sponsor budget. The exact crossing is open.
