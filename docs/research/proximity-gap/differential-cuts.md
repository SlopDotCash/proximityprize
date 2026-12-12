# Differential cuts for polynomial trajectories

The incidence bound pays a factor $B=kn/A$ per free dimension.
A jet of a listed polynomial carries additional information. An
equation that vanishes there vanishes identically as a function of
the Taylor centre. We may therefore differentiate the equation
before intersecting again. A non-invariant component gives another
proper equation. An invariant component requires a different idea.
If it also has zero Taylor tail, its image in polynomial coefficient
space has a cheap hyperplane section that retains the whole degree.

There are two hazards. One differentiation need not see a repeated
component. Also, in positive characteristic the constant field of
differentiation contains $X^p$. We account for the first by generic
lengths and handle the second directly over $F(X)$. Related
[work on multiplicity estimates along vector fields](https://arxiv.org/abs/1407.1183)
provides context for the use of cycles. We give the argument for
this finite-characteristic setting below.

## The count

Let $K=F(X)$ with $X$ transcendental, $\operatorname{char} F=p$,
and use the derivative with respect to $X$ on $K$. The field $F$
may already contain packing variables. Let
$$
 k>10^4,\quad k<A\le n,\quad n/A\le6,\quad n/(A-k)\le10,\quad
 p>k+1300.
$$
For $s=3,4$ put $L_3=k+80$, $L_4=k+260$. Work on an open chart
of affine jet space, possibly represented as a graph isomorphic to
that open set. Use the multiplicative filtrations in
[filtered incidence](filtered-incidence.md) or the
[successive derivative graph](separant-ladder.md), with normalized
degrees of closures. On an integral $b$-dimensional component of
degree $e$ the space of level $l$ has dimension
$e\,l^b/b!+O(l^{b-1})$. In dimension zero use eventual dimension.
All components and derivations in the proof can be taken over $K$.

Suppose an open complete intersection of pure dimension $s$ in
this chart has equations at levels at most $k-2600$. Let $E$ be
the degree of its cycle, summing reduced component degrees times
generic lengths. Suppose $E L_s^s<p$. We require the following
properties of the chart.

* The trajectory derivation $\mathcal D$ extends differentiation
  on $K$. A multiple $\mathcal V=S\mathcal D$ with $S$ invertible
  on the chart raises levels by at most two when $s=3$ and at most
  one when $s=4$. On a target point evaluation intertwines $\mathcal D$
  with differentiation in $X$.
* Taylor functions satisfy $\mathcal D c_i=(i+1)c_{i+1}$ for
  $0\le i<k$. The first $k$ functions retain the input jet coordinates.
  Clearing a common denominator invertible on the chart puts the
  first $a$ functions and the constant one in level $a$ for $1\le a\le k$.
  The function $c_0=Y_0$ has level one. A numerator $N$ of $c_k$
  with invertible denominator has level at most $k$.
* The targets are distinct $K$-points obtained from jets at $X$ of
  polynomials over $F$ of degree below $k$. The $c_i$ are their
  actual Taylor coefficients, including $c_k=0$. Each target has
  at least $A$ hits with one fixed received word on $n$ distinct
  sites in $F$.

**Theorem.** The target population is at most $E L_s^s$.

## Derivatives at a generic point

Let $P$ be a minimal prime of the current scheme with defining
functions $g_i$. At $P$ its local ring modulo the equations is
Artinian of length $m$. The $m$th power of the maximal ideal is
zero there, by the strictly decreasing chain of its nonzero powers.
Thus for any $y\in P$ one can express $y^m$ as a linear combination
of the $g_i$ in the ambient local ring. Derivations extend to this
localization. When $m<p$,
$$
          \mathcal V^m(y^m)\equiv m!(\mathcal Vy)^m\bmod P.
$$
Indeed a term in the product rule can survive only if every one of
the $m$ factors is differentiated exactly once. If $\mathcal V$
does not preserve $P$, choose $y$ with $\mathcal Vy\notin P$.
Differentiating the linear combination proves that some
$\mathcal V^i g_j$, $1\le i\le m$, is nonzero modulo $P$.
It still vanishes at every target satisfying the original equations,
by the evaluation hypothesis. The same argument proves stability of
a minimal prime of generic length below $p$ in a stable ideal.

## Invariant components

Suppose an integral component $C$ of dimension $b>0$ and filtered
degree $e$ is invariant and $c_k=0$ in $K(C)$. Invariance also
holds for $\mathcal D$ since $S$ is a unit. In $K(C)[Z]$ form
$$
       f(Z)=\sum_{i<k} c_i(Z-X)^i=\sum_{j<k}a_jZ^j .
$$
Keeping $Z$ fixed, the two sums from differentiating the Taylor
expression telescope to $k c_k(Z-X)^{k-1}=0$. Thus $\mathcal D a_j=0$.

Let $W$ be the projective closure over $K$ of the coefficient image
$[1:a_0:\cdots:a_{k-1}]$. It has dimension $b$ since these
coefficients recover the Taylor coordinates by expansion at $X$.
Pullback of forms of degree $l$ modulo the image ideal, followed by
multiplication by the $l$th power of the common denominator, injects
into graph level $kl$. Therefore
$$
                     \deg W\le e k^b<p .
$$
The strict bound will hold at every stage by the initial degree
hypothesis and the section bounds below.

Write $[u:x_0:\cdots:x_{k-1}]$ for homogeneous coordinates.
Coefficient differentiation fixing these coordinates preserves the
homogeneous ideal of $W$ by the vanishing of $\mathcal D a_j$.
It also preserves the ideal obtained by adding $u$. The section
$u=0$ has degree $\deg W$ by the first difference of the Hilbert
polynomial, since $u$ is nonzero on the integral variety. Its
top components have generic lengths at most $\deg W<p$. Their
primes are stable by the preceding argument. None contains
$$
                         H_X=\sum_{j<k} x_j X^j.
$$
Otherwise differentiating $k-1$ times gives $x_{k-1}$ in that
prime, since $(k-1)!$ is invertible. Continuing downwards gives
every coordinate, which is impossible at a projective component.

Take $\lambda$ transcendental over $K$. In $W_{K(\lambda)}$ cut by
$H_X=\lambda u$. This hyperplane section retains degree $\deg W$
on the affine chart. Indeed no top-dimensional part can lie at
infinity, by the previous paragraph. Also $H_X/u$ is transcendental
over $K$ in the affine image ring. An algebraic relation would
homogenize to force $H_X=0$ on the whole nonempty infinity
section. The affine hyperplane slice is integral since it is the
localization obtained by making all nonzero polynomials in $H_X/u$
invertible. This includes $b=1$, when the affine slice can be a
closed point of degree greater than one.

The pullback is the generic slice $Y_0=\lambda$ on $C$. It is
integral and meets the chart by the same localization. The
inclusion of affine image rings remains injective under localization.
The slice costs at most $e$ by the level-one section estimate.
Repeating the common-denominator comparison in dimension $b-1$
now gives
$$
                          \deg W\le e k^{b-1}.                \tag{1}
$$
This is the saving needed for invariant components.

Count the affine coefficient points by successive agreement
hyperplanes. A positive-dimensional integral variety cannot have $k$
fixed agreements, since they determine every coefficient. Each
other agreement gives a proper hyperplane cut. Counting target-site
incidences and iterating from dimension zero bounds the population
by
$$
 \deg W\left(\frac n{A-k}\right)^b\le e k^b ,
$$
using (1), $b\le4$ and $k>10^4$. All calculations used derivations
over the original rational function field. In particular no descent
from its differential constants was assumed.

## Cutting the other components

In dimension $b>0$ first count and remove every entire component
of generic length $m\ge6^b$. On its reduced support
[pinned incidence](pinned-incidence.md#the-incidence-lemma)
costs at most $eB^b\le me k^b$. The argument by proper sections
works over $K$ directly, with target points rational and the degree
of every closed point at least one. Count and remove also the
invariant components with $c_k=0$, by (1) and its consequence.
All intersections with removed supports are now covered.

On each remaining component $N$ is generically nonzero or the
component is non-invariant. In the latter case a derivative of an
equation through order $6^b-1$ cuts properly. All the available
functions vanish at all remaining targets. A single $K$-linear
combination avoiding every remaining minimal prime exists since
$K$ is infinite. Cut once by this combination.

On the remaining open scheme this is a nonzerodivisor. Indeed the
ambient chart is regular and every preceding proper cut retains the
[Cohen–Macaulay property](https://stacks.math.columbia.edu/tag/02JN),
so there are no embedded associated primes. The new cycle degree
is at most the level of the cut times the previous cycle degree.
To check this with lengths, localize at a new generic point. The
old ring there is one-dimensional. For multiplication by the
cutting function, length of cokernel minus length of kernel adds
over a prime filtration, by the kernel-cokernel exact sequence.
Finite-length pieces contribute zero. The other pieces are the
reduced component rings repeated with the old generic lengths.
The original kernel is zero. This identifies the new length with
the sum of the corresponding reduced section lengths including
the old weights. Apply the [filtered section inequality](tangent-caps.md#3-keeping-the-multiplicity-during-incidence)
to each reduced component. Restricting to an open can only remove
generic points.

The first cut costs at most $k$ because
$2(6^4-1)<2600$. Starting at dimension three the subsequent level
increases total at most $2(35+5)=80$. Starting at dimension four
they total at most $215+35+5=255$. Thus no level exceeds $L_s$.
Induction on the remaining dimension uses the budget $L_s^b$
times the current cycle degree. In particular the degree of any
remaining component times $k^b$ is at most $E L_s^s$ as required
above. Dimension zero follows from the cycle lengths. This proves
the theorem.

## Which charts have these level bounds?

Let $h=3$ or $4$, $z=Y_h$. In both cases choose a predecessor
equation $H_0$ vanishing at the actual trajectories, with
$S=(H_0)_z$ invertible on the regular chart. Define
$$
 \mathcal P=\partial_X+\sum_{i<h}(i+1)Y_{i+1}\partial_{Y_i},
 \quad R=\mathcal P H_0,\qquad
 \mathcal V=S\mathcal P-R\partial_z .
$$
The chart is an open of affine jet space or its isomorphic graph.
Evaluate the functions $c_0,\ldots,c_h$ as the jet coordinates and
then define $c_{i+1}=\mathcal D c_i/(i+1)$. At an actual trajectory
$H_0$ vanishes identically over $K$, so differentiating gives
$(h+1)c_{h+1}=-R/S$. The chart derivation agrees with actual
differentiation at the target by the chain rule. These facts require
no stability of the ideal before cutting.

### A three-dimensional component

Use the [primary cylinder](primary-cylinder.md) with independent
coordinate $t=-R/S=(h+1)c_{h+1}$. At level $l$ allow total degree
$lE$ and weight $lG$ on the original coordinates, independently
allowing degree $l$ in $t$. Take $E\ge\deg H_0$ and
$G\ge\mathrm{wt}(H_0)+1$. Adjoining a free coordinate multiplies
the Hilbert function by $l+1$, so the cylinder has normalized degree
four times the original threefold degree. The level-one equation
$St+R=0$ is a graph on the regular open and preserves its generic
lengths. In the chart
$$
           \mathcal V t=-\mathcal P R-tR_z-t\mathcal P S-t^2S_z .
$$
Each term lies within two extra levels, including $\mathcal P R$
which can need weight $G+1$. On polynomials in the original slots
one extra level suffices. Since replacing one occurrence of $t$
raises its degree by at most one and uses at most two extra base
levels, the product rule gives the required increase by at most two.

For completeness one can check prefix costs by writing the formal
trajectory equation in an indeterminate offset $U$. On the ambient
chart the formal Taylor solution keeps $H_0$ constant because
$\mathcal D H_0=0$. Use truncated Taylor series through order $k$,
valid since the integers are invertible. For $j\ge1$ the coefficient
$c_{h+j}$ clears with $S^{j-1}$ to a numerator of caps
$$
          1+(j-1)(d-1),\quad h+j+(j-1)(w-h),\quad j
$$
in total degree, derivative weight and degree in $t$, respectively,
where $(d,w)$ bound $H_0$. Here assign $t$ degree one and weight
$h+1$ in the first two caps as well. This only tightens the bound.
For $j=1$ use $t/(h+1)$. At offset $j\ge2$ take out the linear
unknown with coefficient $\binom{h+j}h S$. For every other term
the positive excesses $b=i+a-h$ from slot $i$ at offset $a$
are smaller than $j$ and sum to at most $j$. Thus
$\sum_{b>0}(b-1)\le j-2$. Clearing to $S^{j-2}$ adds at most
$(j-2)(d-1,w-h)$ to $(d,w+j)$, and division by the leading
partial gives the desired denominator. This also proves the bound
on the number of occurrences of $t$. Earlier terms of a prefix
can be cleared to the same exponent. Consequently the first $a$
coefficients fit level $a$ after clearing, and $c_k$ fits level $k$.
Counting on the regular part therefore costs at most $4L_3^3$ per
unit of base degree.

### Four-dimensional components

For the [successive derivative graph](separant-ladder.md), use its
caps and degree estimate. The displayed derivative formulas there
increase level by at most one, and the cleared Taylor bounds imply
the prefix and $c_k$ bounds. For a linear last slot one may work
without generators, with caps $(\max(1,d-1),w-3)$ as in
[isolated solutions](isolated-low.md). Here $S_z=0$ so
$\mathcal D S=\mathcal P S$. Clearing $c_{4+j}$ by $S^j$ gives
caps $(1+j\max(1,d-1),4+j(w-3))$. If a cap for the exponent of
$z$ is used, the operator raises this exponent by at most one,
since $S$ omits $z$ and $R$ has degree at most two in $z$.

For [the retained coefficient formula (25)](coupled-incidence.md#5-the-charts-used-for-final-factors)
with $q\ge2$, charge $t=5c_5$ inside the first two caps with
degrees $(1,5)$ and also bound its exponent by $l$ at level $l$.
Use $E=d-1$, $G=w-3$. The right side for $\mathcal Vt$ has caps
$(d,w+2,2)=(1,5,1)+(E,G,1)$, so this derivation raises levels
by at most one. The prefix argument above includes all three caps.
The alternative of using total degree $ld$ alone on original slots
and a separate $t$ cap $l$ also gives a one-level increase. In that
case the ambient five-coordinate degree is $d^5$, a level-one
hypersurface has degree at most $d^5$, and adjoining and cutting
the cylinder costs at most $5d^5$.

### Applying the open charts

In the [proper-intersection decomposition](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product)
first exclude the leading coefficient. Each remaining component
has a first positive last partial generically nonzero, since the
last degree is below $p$. For a fixed equation $H$ group components
by the order of this partial, starting with the smallest. Use its
predecessor as $H_0$. Count the open part by the theorem, and
its complement by the previous proper section and
[lower-dimensional stratification](graded-primary.md#the-cost-of-solving-a-regular-equation)
at cost $K_2$ per unit of original degree. In the next group remove
all earlier supports, since even their intersections have been
covered. Later groups disappear on the current regular open.
This realizes each group by restricting the original complete
intersection. The predecessor need only vanish on the reduced
components there, since its trajectory identity is checked at
actual points. The regular and complementary estimates give
$4L_3^3+K_2$ together. The same procedure works on a leading
equation in four coordinates with $h=3$. Its weight must leave
room for the extra unit required by the cylinder, or the
filtration must be enlarged accordingly.

All numerical applications must separately verify the starting
levels, characteristic bound on cycle degree, and the rate
conditions in the theorem. When one of the graph bounds is used
for a proper intersection, the level constraint is on the actual
equations, before normalizing by any lower multiplicity.

## Verification boundary

[DifferentialCuts.lean](../../../ArkLib/Research/ProximityGap/Frontier/DifferentialCuts.lean)
proves the local length bound and its denominator-cleared form,
the iterated product congruence, stability given $P^m\subseteq J\subseteq P$
and invertible $m!$, and existence of the simultaneous cut over an
infinite field. In the simultaneous theorem the power inclusions
and the component alternatives are inputs.
[DifferentialInfinity.lean](../../../ArkLib/Research/ProximityGap/Frontier/DifferentialInfinity.lean)
proves the telescoping calculation for ordinary polynomial
coefficients and the stable-prime coordinate test at infinity.
The chart constructions,
generic degree estimates, target vanishing and global induction
above remain written proofs.

The applications at [half](half-cuts.md), [quarter](quarter-cuts.md),
[eighth](eighth-cuts.md) and [sixteenth rate](sixteenth-cuts.md)
use the same lemma. They keep the extra unit of weight on the
leading equation even when the compressed polynomial omits $Y_4$.
