# A squarefree annihilator for nonjoint labels

For [#4780](https://github.com/SlopDotCash/proximityprize/issues/4780)
the proposed annihilator identity holds, even when a bad point lies on a
component that persists for every scalar. An exact finite presentation is
available in message degree equal to the locator dimension. It can still be
exponentially large. The count here is for one received line. Maximization
over lines remains necessary.

## The checks

Let $x$ run through $n$ distinct field elements, $P=\prod(X-x)$,
$1\le k<A\le n$, $e=n-A$, $V=F[X]_{\le e}$ and $\lambda_x$ evaluation on $V$.
Use the ring $R=F[z,t_0,\ldots,t_{k-1}]$, the message
$f_t=\sum_{i<k}t_iX^i$, the received line $u+zv$ and the module

$$
 M=(R\otimes V^*)/\langle g_x\lambda_x:x\text{ on grid}\rangle,\quad
 g_x=f_t(x)-u_x-zv_x.
$$

Set $\sigma_j(w)=\sum_x x^j w_x\lambda_x/P'(x)$ and
$\tau_j=\sigma_j(v)$ for $0\le j<A-k$.
For every polynomial $w$ of degree below $k$, $\sigma_j(w)=0$ already
in $V^*$ by taking the coefficient of $X^{n-1}$ in Lagrange interpolation
of $X^j w L$ for each $L\in V$. The degree is at most $n-2$.
Thus $\sigma_j(u)+z\tau_j=0$ in $M$ by summing the defining relations.

Write $B$ for the set of scalars $a$ at which $u+av$ has a message on
at least $A$ sites with no simultaneous explanation of $u,v$ on those sites.
In the presence of the folded message this last condition is exactly that
$v$ does not fit there. The following equality concerns the $F[z]$-span
of the checks.

$$
 \operatorname{Ann}_{F[z]}\langle\tau_j\rangle_{F[z]}
   =\left(\prod_{a\in B}(z-a)\right).
$$

In particular an empty set gives the unit ideal. The whole module can have
free parts.

## Descent without localization

For $S$ any subset of sites let $N_S$ be the $R$-span in $M$ of the
$\lambda_x$ outside $S$. It is all of $M$ for $|S|<A$ by interpolation
at $e+1$ missed sites. If $w$ fits on $S$, subtract its fitting polynomial
to see $\sigma_j(w)\in N_S$.

Take a polynomial $p$ vanishing on $B$ and $q=p(z)\tau_j$. Prove
$q\in N_S$ by induction on $|S|$. The small case is immediate, as is
the case when $v$ fits. Otherwise suppose the claim fails. Take a field
linear functional $\psi$ zero on $N_S$ with $\psi(q)=1$. For $x\in S$,
the induction hypothesis puts $q$ in $N_{S\setminus\{x\}}$, so
$g_xq\in N_S$ by $g_x\lambda_x=0$. Consequently the field coefficients
$\psi(t_i q)$ give a fitting message for $u+av$ on $S$ with
$a=\psi(zq)$. This is a bad scalar in the original field. Subtract its
check equation from $\sigma_j(u)+z\tau_j=0$ to obtain
$(z-a)\tau_j\in N_S$. Since $z-a$ divides $p$, this contradicts the
choice of $\psi$. Taking all sites gives $q=0$. Only one copy of each
factor was used. No algebraic closure, separability or disjointness of
the witnessed sets is needed.

Conversely take $a\in B$. Keep $k$ anchor sites and a discrepant site
for $v$, then fill to exactly $A$ within the hit set. Let $L$ be the
monic complementary locator. Specialize $z,t$ to $a$ and the witnessing
message and pair with $L$. This is well defined on $M$, since at each
site $g_x$ or $L(x)$ vanishes. The check values are

$$
 \sum_{x\in S}\frac{x^j v_x}{\prod_{b\in S\setminus\{x\}}(x-b)} .
$$

They cannot all vanish. Their matrix is a weighted Vandermonde of rank
$A-k$ killing all degree-below-$k$ evaluations, which already have
dimension $k$. This also proves finiteness of $B$, since each such
nonzero check fixes at most one label per support. Every annihilator
therefore vanishes at $a$. Pairwise coprimality finishes the identity.

Restricting to a locator subspace and an affine message flat (even a
flat in the combined label and message variables) takes a quotient.
It can only remove roots. For each label retain a witnessed pair and
the complementary locator of a **nonjoint** marked $A$-subset. More
generally, one locator with a nonzero check suffices by the same
specialization. A locator supported on a joint subset need not detect
the label, even when the full hit set is nonjoint. A vertical flat
with fixed scalar $a$ gives a quotient over $F[z]/(z-a)$. Apply the
fixed-word cutoff over $F$ there. On any other affine flat one may use
$z$ and a basis of the message directions in its kernel as coordinates.

## Degree cutoff

Here is an elementary proof applicable both to the fixed-word equations in
[the list problem](fixed-word-prolongation.md) and to this module over $F[z]$.
It avoids a regularity assumption. Use $r\ge1$ free message variables
and $m\ge1$ locator coordinates. The free message directions are independent
polynomials of degree below $k$. The constant part of the message may depend
affinely on $z$. Locator polynomials have degree at most $e$.
The restricted rows are linear in the free variables with constant terms
of degree at most one in $z$. All statements about truncation below count
only the free message degree.

**Claim.** Keep generators (coordinate times monomial) through degree $m$,
and site relations times monomials through multiplier degree $m-1$.
This presents the entire quotient over $F[z]$. The list version uses the
ground field in place of $F[z]$. With zero free variables the original
rows alone suffice.

First extend constants by independent indeterminates as needed. A kernel
or cokernel over the original field survives this operation by tensoring
with a nonzero vector space, so exactness descends. Add $s=r+m-1$ linear
combinations of rows, by interpolating the grid values at $s$ independent
indeterminates. The leading terms are $\ell_i(t)\lambda_i$, with
$\ell_i$ message evaluation and $\lambda_i$ locator evaluation at that
indeterminate. This uses $k-1+e<n$. There is no requirement that the
constant terms be multiples of these evaluation functionals.
Any $r$ of the linear forms are independent, and likewise any $m$ of
the covectors, by the evaluation determinant argument.

Take these $s$ rows alone first. Their homogeneous multiples in degree $m$
span the entire degree-$m$ space. Indeed for every $m$-subset, multiply
its forms together and use that its covectors span. The products of the
forms are a basis of the scalar degree-$m$ forms. Evaluate on the line
killed by the complementary $r-1$ forms to isolate one product, and
count $\binom{s}{m}$ of them. The source and target dimensions are equal,

$$
 s\binom{r+m-2}{m-1}=m\binom{r+m-1}{m}.
$$

Thus the leading map is injective up to degree $m$ (multiply any earlier
relation by a monomial). It is surjective in every degree at least $m$.
Triangular elimination leaves a free space through degree $m-1$ of rank
$\binom{s}{r}$, by subtracting the source dimensions from the target
dimensions in each degree through $m-1$.

**Why higher relations cannot shrink this space.** At degree $m+1$ the
leading kernel has dimension
$s\binom{s}{m}-m\binom{s+1}{m+1}=\binom{s}{m+1}$.
For each $(m+1)$-subset, the alternating vector of maximal minors is
a syzygy on those rows, including their lower terms. The leading
vectors are independent. In a fixed component $i$ their nonzero entries
are nonzero multiples of distinct products of $m$ forms excluding $i$,
a subset of the basis above. Thus every leading cancellation at this
degree lifts to an exact cancellation. In particular the degree-$m$
reduction space is unchanged on adding degree $m+1$.

For clarity, normal multiplication by $t_i$ on representatives through
degree $m-1$ means multiply once and reduce the degree-$m$ terms.
The reductions commute. Two successive multiplications give the same
class through degree $m+1$ since every reduction relation through $m$
can be multiplied once. That class injects back on representatives by
the preceding cancellation argument. The commuting operators now give
a polynomial module. Every chosen row vanishes on its generators, by
one reduction, and every representative of degree below $m$ is obtained
by successive multiplications without reduction. The maps to and from
the full quotient are therefore inverse. This argument works over
$F[z]$ because every leading pivot used above is a field constant.

Finally the maximal minors of the chosen rows annihilate this module
by the adjugate identity. Their leading terms span the scalar forms
of degree $m$. Thus every polynomial multiplier of an **omitted** row
can be reduced modulo those minors to degree below $m$. All needed
relations from the omitted rows are consequently present through
degree $m$. This proves the claim including compressed spaces. The
argument does not require that the chosen rows themselves be actual sites.

## Size, collisions and a head

The raw matrix has $m\binom{r+m}{r}$ columns and
$n\binom{r+m-1}{r}$ rows, each entry affine in $z$. A maximal nonzero
minor of size $d$ kills the torsion in its cokernel. Indeed a torsion
vector lies in the row span over $F(z)$, and solving on those pivot
columns with the adjugate clears the denominator. Its degree is at most
$d$. A more economical bound uses the free representatives above.
Each omitted row times a monomial of degree below $m$ reduces to entries
of degree at most $m-i$ in columns of message degree $i$, since each
degree drop costs at most one power of $z$. This gives degree at most
$m\binom{r+m-1}{r}$ by the same minor argument. For full prize dimensions
even storing the raw columns is prohibitive. At $n=16,k=4,A=8$, the raw
counts are 6,435 columns and 7,920 rows before sparsity or row reduction.

For comparison, choose one witness per label. If the pairs $(z_i,f_i)$
and monic locators have affine dimensions $d,s$, the crossed rows
$u+z_i v-f_i$ and $L_j$ have nonzero product for $i\ne j$. Otherwise
two labels explain both words on the marked set. The
[shared-label argument](shared-locator-rank.md) gives $\binom{d+s}{d}$.
Annihilator degree counts distinct labels even when many witnesses agree.
On one head $f_z=a+zb$ all variables except $z$ disappear. Each row
is a scalar linear factor times $\lambda_x$. Over $F(z)$ select a
basis of these nonzero rows. Each selected factor times its constant
covector vanishes in the quotient. Their product kills every torsion
element, since constant covectors outside their span give a free
summand. This proves degree at most $m\le e+1$, including vanishing rows.
It also follows by choosing a basis among the discrepancies. This
recovers the one-head bound and does not improve the universal baseline.

At positive width one may apply the scalar result after the
[nonjoint-preserving reduction](sixteen-cubic-coupled-gram.md). Over
a transcendental extension sum the rows against independent powers
of an indeterminate. A discrepancy vector after interpolation on $k$
anchors remains nonzero. This embeds the original bad labels into
those of the packed problem. For finite-field **counts** alone this
does not transfer field-specific theorems to the extension. When fewer
than $|F|$ chosen discrepancies need preservation, one linear form over
$F$ suffices by avoiding the union of their proper hyperplanes.

## Formal scope and replay

[LocatorAnnihilator](../../../ArkLib/Research/ProximityGap/Frontier/LocatorAnnihilator.lean)
checks the support descent, the construction from parity identities,
and divisibility by the squarefree product given detecting functionals.
[LocatorAnnihilatorRank](../../../ArkLib/Research/ProximityGap/Frontier/LocatorAnnihilatorRank.lean)
identifies simultaneous failures in [RankReview](../../../ArkLib/Research/ProximityGap/RankReview.lean)
with the support predicate for an arbitrary basis of the actual code.
The construction of the specific polynomial module, evaluation witnesses,
degree cutoff and degree estimates above are written mathematics.

Run `python3 -B scripts/probes/probe_locator_annihilator.py`.
The [probe](../../../scripts/probes/probe_locator_annihilator.py) compares
the least common multiple of the support check factors with direct
interpolation and constructs the monic polynomial. For the eight-site
$u=X^2,v=X^3,k=2,A=3$ case it independently tests membership in the
specialized truncated matrix at **every** scalar at 17 and 97, then at
all roots and selected controls at 65537, P1, P2 and BLS.
The distinct counts are 16 at 17 and 40 elsewhere, against a baseline
of 56. A persistent example has 12,868 nonjoint eight-subsets of sixteen
sites, all at zero. In the [cubic example](sixteen-cubic-double-extra.md),
choosing the omitted direction off the bad set gives degree **29** at
65537, P1, P2 and BLS, with $(d,s)=(5,8)$ and baseline 1,287.
Those 16-site runs use the support decomposition, not a polynomial
Smith form. None of these fixed-line counts is a global maximum.

## A direct matrix comparison at sixteen sites

The [independent matrix test](../../../scripts/probes/probe_locator_cubic_matrix.py)
uses all 6,435 columns and 7,920 defining rows, appending the four
constant check rows. It takes ranks over the field of order 65537 at
each scalar separately. At all 29 witnessed cubic labels the solution
space has dimension one and the four extra rows reduce it to zero.
At the first nonlabel the nullity is already zero. For the persistent
example the corresponding (nullity, rank gain) pairs are $(495,4)$
at zero and $(2,0)$ at one. The two joint solutions at one therefore
contribute no bad label. The test exercises the truncated module
without deriving the generator by enumerating all field elements.

Run with assertions enabled. The default FLINT implementation allocates
a dense matrix and rank workspace per worker. The optional
[streaming verifier](../../../scripts/probes/probe_locator_cubic_sparse.cpp)
uses a C++17 compiler and one process. It builds the same rows with
exponent vectors and eliminates at the largest nonzero column, storing
only the leading index and lower nonzero entries per normalized pivot.
The accumulator starts below $16p$ and receives at most 6435 updates
of size at most $(p-1)^2$ per entry, hence stays below $2^{45}$.
Both implementations check all 32 cases against the expected nullities
and check-row rank gains.

~~~sh
python3 -B scripts/probes/probe_locator_cubic_matrix.py --sparse
uv run --no-project --with python-flint python -B scripts/probes/probe_locator_cubic_matrix.py --jobs 5
~~~

## A weighted degree bound with persistent fits removed

The squarefree generator counts a label once. Its degree can be bounded
more tightly when there are extra hits, several messages for the same
label, or good components that persist along the line. Here is a
simultaneous estimate that permits compression on **both** sides.

Work on any injective grid $\Omega$ of size $n$, with $A>k$. Take any
affine flat of pairs $(z,f)$ of dimension $d\ge1$ with direction space
$E\subseteq F\times F[X]_{<k}$. For $S\subseteq\Omega$ put
$$
 b(S)=\binom{|S|-A+d}{d}\quad (|S|\ge A),\qquad
 b(S)=0\quad (|S|<A).
$$
For each polynomial $g$ of degree below $k$ with $(1,g)\in E$ let
$G_g=\{x:v(x)=g(x)\}$. Retain only the finitely many $g$ with
$|G_g|\ge A$. Define
$$
 W(S)= b(S)-\sum_g b(S\cap G_g).
$$

Take any nonempty collection of **distinct pairs** $(z,f)$ in the flat
with hit sets $H=\{x:u(x)+zv(x)=f(x)\}$ of size at least $A$ on which
$v$ does not fit. Let $V_S$ be the degree-at-most-$n-A$ locators vanishing
off $S$. Write $m=\dim\sum_H V_H$, including every locator in each
such space. Then
$$
 \#\{\text{represented scalars}\}
 \ \le\ \#\{\text{pairs}\}
 \ \le\ \sum_H W(H)
 \ \le\ \min\left\{ W(\Omega),\binom{m-1+d}{d}\right\}.                 \tag{1}
$$
Thus a flat covering one witness of every bad label gives a bound for
the generator degree. For arbitrary witnesses take $d=k+1$ and the
whole affine space. The ambient subtraction then uses **all** fits
to $v$ on at least $A$ sites, even when $u$ has no fit on those sites.
In particular, every pair with exactly $A$ hits costs one. With $A+1$
hits it costs $d+1$ unless it contains a counted fit on $A$ sites, in
which case it costs $d$. There cannot be two such fits because they
would share at least $A-1\ge k$ sites. A single affine head of slope
$g$ has $d=1$. Its ambient cap is $\min(n-A+1,n-|G_g|)$.

### Local rank identity

On $E$ use the test covectors
$$
 a_x(z',f')=f'(x)-z'v(x).
$$
For each $d$-subset $T$ of $S$ whose tests are independent, form the
product of the $d$ locator evaluations at its sites. These are formal
homogeneous polynomials on $V_S$, also over small fields. Their span
has dimension exactly $W(S)$.

Here is a slightly more general proof. Allow any $d$-dimensional
test space with $d\le A$ and any tests for which the common kernel
on every set of at least $A$ sites has dimension at most one. The
exceptional sets are the zero sets on $S$ of individual projective
directions, keeping sizes at least $A$. The kernel condition makes
this a finite family. In our application a nonzero direction vanishing
on that many sites cannot have $z'=0$ by interpolation, so these sets
are precisely $S\cap G_g$ of the requisite sizes.

For the lower bound assume $|S|\ge A$. If the tests on $S$ do not
span, $S$ itself is the sole exceptional set and the result is zero.
For $|S|=A$ one independent set of tests gives a nonzero product on
the one-dimensional locator space. For $d=1$ the rank is the lesser of
$|S|-A+1$ and the number of nonzero tests. Indeed after removing the
fixed vanisher off $S$, the locator evaluations are scaled Vandermonde
columns of dimension $|S|-A+1$.

Otherwise choose $e\in S$ with $a_e\ne0$ and delete that site.
Restricting forms to $V_{S\setminus\{e\}}$ gives at least the rank for
the deletion problem with the same $A,d$. In the kernel of restriction
are all products containing $e$. Divide out its evaluation, an injective
multiplication on the formal polynomial ring. The residual products are
the independent-test products on $S\setminus\{e\}$ with tests restricted
to $\ker a_e$, dimension $d-1$, and threshold $A-1$. For this contraction
the locator space still identifies with $V_S$ since removing $e$ from
both the grid and $S$ leaves the degree cap and compulsory zeros unchanged.
The kernel hypothesis is inherited by adjoining $e$ to every tested
set. The exceptional sets for contraction come only from directions
through $e$. Their contributions add to the corresponding deletion
contributions by Pascal's identity, as do the two ambient prices.
This proves the lower bound by induction. Contributions below
threshold are zero, including heads crossing the deletion boundary.

For the upper bound, every independent product vanishes on the locator
space of each exceptional set $J$. The combined restriction onto the
direct sum of degree-$d$ forms on these spaces is surjective. To see
this, fix $J$ and its direction $p$. Choose a different exceptional
direction $q$. The evaluations with $a_x(q)\ne0$ span $V_J^*$ upon
restriction. Otherwise a nonzero locator in $V_J$ would be supported
on at least $A$ sites killing both $p$ and $q$. Use these evaluations
as possible first factors. Each kills the space for $q$ and restricts
the remaining competitor directions to the hyperplane $a_x=0$ through
$p$. Repeat within that hyperplane, omitting factors zero on $V_J$.
Each step lowers the dimension of the remaining direction space.
After at most $d-1$ steps there are no competitors. At every step the
allowed factors span the full dual of $V_J$, so products built this way
span every required homogeneous form there, completing with arbitrary
factors when necessary. Subtracting the direct sum of the exceptional
dimensions gives the upper bound.

### Separating the blocks

An independent product on $H$ vanishes on the space for every other
pair. Otherwise its sites would all lie in both hit sets and the tests
would kill the nonzero difference of the pairs. Pick a basis of these
products on each $V_H$ and regard them as forms on the ambient locator
space. Their restrictions are independent even on $\sum_H V_H$, by
restricting back to each summand. Each pair gives at least one such
product since the tests span on its nonjoint hit set. Finally all the
products lie in the independent-test span on the full grid. The local
rank identity there gives the other bound in (1).

This explains the subtraction for persistent fits without a generic
position assumption on the line. For the full flat the same argument
also counts the direction at infinity. Apply the local formula with
$u$ and $v$ exchanged on each $G_g$. Its price splits into the weight
of the pair at infinity and one term for each simultaneous pair of
codewords fitting $u,v$ on at least $A$ sites in $G_g$. This partitions
the subtracted ambient contribution exactly. No persistent family is
charged once per finite scalar.

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/LocatorAnnihilator.lean)
checks the deletion and contraction arithmetic in `weight_step` and
the final cardinality comparison in `weighted_count`. The formal
polynomial rank argument above is written. The
[finite verifier](../../../scripts/probes/probe_locator_weights.py)
can be replayed with `python3 -B scripts/probes/probe_locator_weights.py`.

In the 14-site test over $\mathbb F_{97}$ two seven-hit quadratic fits
overlap in two sites. At $k=3,A=5$ the 12-hit block has rank
$\binom{11}{4}-2\binom64=300$, and the nine-hit block has rank
$\binom84-\binom64=55$. In a separate proper affine flat
$f=X^3+zX^2+a+bX$ on 14 sites, $d=3$ and the two finite blocks
cost 34 and 9. Their locator span has dimension seven, giving cap 84
instead of the uncompressed 165 before subtracting fits. At $k=4,A=8$
on the 16-site cubic example, all 29 blocks cost one. On the step control
there is only **one** finite scalar, but its weight is 1,285. Two joint
heads account for the remaining two dimensions of the ambient 1,287.
Thus (1) can distinguish the multiplicity of the locator presentation
from the degree of the squarefree generator. The example also shows
why one should not treat a saturated dimension bound as a large
collection of distinct scalars.

## Using the syndrome rank

The [locator pencil bound](locator-pencil.md) restricts the evaluation
products above to the kernels of the syndrome matrices as the scalar
varies. It gives a stronger degree bound when the affine pair dimension
and syndrome rank are both at least two. It also accounts for several
decoders at a single exceptional scalar in the weighted count. At the
four BLS test points, the resulting necessary inequalities combine the
message and kernel dimensions. They still allow large-dimensional
configurations.
