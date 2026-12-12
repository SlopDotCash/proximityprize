# Uniform exceptional sets for parity twists and sharp grid moments

Assume weak Bombieri–Lang over number fields. The result is conditional
on that arithmetic input and uses the
[fibered power theorem of Abramovich, Theorem 0.1](https://arxiv.org/pdf/alg-geom/9604024#page=1).
No effective constants are asserted.

Let $K$ be a number field, $n\ge1$ and $H\ge6$ integers. Let $F_i$
be squarefree binary forms over $K$ of even degrees $6\le h_i\le H$.
On $V=(\mathbb P^1)^n$ remove all branch divisors $F_i(t_i)=0$,
obtaining $V^\circ$. Each $c\in K^\times$ defines the parity cover
$$
                 z^2=c\prod_i F_i(t_i)
$$
in local trivializations of the half-degree line bundle. There is a
proper closed subset $Z\subset V$, depending on the forms but
**independent of $c$**, such that for every $c$ there are $O_{K,n,H}(1)$
points $t\in V^\circ(K)\setminus Z$ with $c\prod_i F_i(t_i)$ square.
Both the number and degrees of defining equations for $Z$ may be bounded
in terms of $K,n,H$ alone. Coefficient heights need not be bounded.

It follows that for any grids $B_i\subset\mathbb P^1(K)$ of size
at most $b\ge1$ the count of nonzero square products on the grid is
$$
                       O_{K,n,H}(b^{\lfloor n/2\rfloor}).               \tag{1}
$$
In particular **degree six suffices at every moment order**. For a
variant uniform in the number-field degree, see the separate extension
[below](paley-bounded-field-twists.md).

For an even number of slots and integer products, Lean checks
[the finite projection argument](../../../ArkLib/Research/ProximityGap/Frontier/PaleyTwistGrid.lean)
given the joint projection, uniform regular-fiber and exceptional
intersection bounds. The geometry below is written.

## General type of the untwisted cover

The geometric cover is integral by the odd valuation at any branch
component. On a smooth projective model $M$ mapping to $V$, let
$H_i$ be the pullback of the hyperplane class from coordinate $i$,
and $D_i\sim h_i H_i$ the branch pullback. For each prime divisor the
sum $u$ of the orders of $D_i$ is even, including at exceptional divisors,
by the square relation in a local trivialization. The Jacobian divisor of
$M\to V$ has order at least $\max(0,u-1)\ge u/2$ there. Indeed in the
wedge of coordinate differentials at most one marked coordinate can use
the differential of the local uniformizer to lose one order, and the
forms are squarefree. Hence
$$
                K_M\sim_{\mathbb Q}\sum_i (h_i/2-2)H_i+E
$$
with $E$ effective. The sum has positive coefficients and is big by
generic finiteness. This argument works over any characteristic-zero
field after geometric extension.

## A moving family inside the cover

We use the following geometric observation. Suppose a geometrically
integral family $X\to Y$ in characteristic zero has a dominant rational
map to a smooth projective variety $M$ of general type. If its restriction
to the geometric generic fiber is generically finite onto its image,
then a positive-dimensional geometric generic fiber is of general type.
Here we assume geometrically integral generic fiber. Everything can be
checked after passing to an algebraically closed ground field.

Take a smooth projective resolution of a compactification of the graph,
mapping to $M$ and a smooth model of the base, and restrict to the smooth
generic fiber $F$. Put $m=\dim M$, $f=\dim F$, and $l=\dim Y$.
At the generic point the $m$ independent pulled-back differentials of
$M$ span the $f$ relative cotangent directions by generic finiteness on
$F$. Complete them to a basis with $l+f-m$ differentials from the base,
using separability. Wedge with those base differentials. They are regular
on the generic fiber as sections of the restricted absolute cotangent
bundle. This gives a nonzero morphism
$$
                  K_M|_F \longrightarrow K_F
$$
where the notation on the left means pullback, and on the right the
one-dimensional factor from the determinant of the base cotangent
space has been trivialized. The pullback is big: write $K_M$ as an
ample rational divisor plus an effective one. The generic fiber is not
mapped into the support of the latter by dominance of the **total**
map, and the ample part restricts big by generic finiteness on the
fiber. This proves the observation.

## The family argument

Use a finite-type parameter space $B$ for the forms of fixed degrees;
there are only finitely many degree lists. The following induction
keeps all coefficients of the forms in the **original** parameter $b$.
Allow arbitrary auxiliary finite-type parameters $Y\to B$ including a
nonzero twist function $c$ on $Y$, and a locally closed family $X\to Y$
of pieces of the corresponding open covers. We claim that, outside
proper closed subsets $Z_b\subset V$ of uniformly bounded complexity
depending only on $b$, the number of rational points of each piece
$X_y$, $y\in Y(K)$ above $b$, is bounded by a constant depending only
on this family and $K$.

Use Noetherian induction first on $B$, then induction on the maximum
fiber dimension of $X\to Y$, then Noetherian induction on $Y$.
Finite unions at any step cause no problem: take the union of the
exceptional sets and add the point bounds. Work with reduced schemes.
For reducible bases treat each irreducible component separately.
If a component of $Y$ does not dominate $B$, apply the outer induction
over its image closure. In particular shrinking $B$ is allowed.
Fiber dimension zero gives a uniform bound by quasi-finiteness in a
fixed finite-type family.

We recall how to reduce to integral families. After shrinking integral
$Y$, separate the geometric generic components using a finite étale
cover of $Y$ indexing the components. Over the generic field take the
finite Galois set of geometric components, descend the component ideals
to the fields of their stabilizers, and spread out. Shrinking ensures
geometric integrality of each component fiber and that the union covers
the family. Remove intersections first, treating those by smaller
fiber dimension. A rational point on just one component determines a
rational component index by Galois invariance; the number of possible
indices is uniformly bounded. This reduction can be made at the start
of the induction step, treating every indexed component directly by
the argument below. Excluded closed strata on an indexing cover have
proper closed image in $Y$ since the cover is finite and each component
dominates $Y$. The same holds for shrinkings of that cover. Integral
bases not geometrically integral have their rational points in the
proper closed locus of intersections of geometric components, which
is handled by the corresponding base induction. Thus we can use
geometrically integral total spaces, bases and geometric generic fibers.

Consider the image of $X$ in $B\times V$ via its parameter and
its $t$-coordinates. If this image is not dense, its closure gives
exactly the required $Z_b$ after shrinking $B$ to ensure properness
in every fiber. This is why projection to $B$, rather than $Y$, is
essential. The excluded parameter stratum is handled by outer induction.

Otherwise work geometrically over the generic field of $B$. The generic
fiber of $Y\to B$ may split; its components are conjugate, so each
induces dominance in $V$ (a finite union of proper closed subsets
cannot cover $V$). After adjoining a square root of the twist to the
auxiliary parameter field we may map to the fixed untwisted cover by
dividing $z$ by this square root. This finite extension is only for the
geometric test, not an extension used in the arithmetic bound. The
map from the total family to the untwisted cover is dominant by
dominance in $V$ and geometric integrality and finiteness of the
open cover. Its restriction to the generic auxiliary fiber is
generically finite onto its image since that fiber is a piece of the
cover. Apply the moving-family observation. Thus the geometric generic
fiber of $X\to Y$ is of general type.

Resolve a projective compactification over the generic field of $Y$,
then spread out the smooth projective model and the birational open
identification. After shrinking, fibers are geometrically integral
and of general type: spread out a finite collection of pluricanonical
sections defining a generically finite map on the generic fiber, and
use constructibility of image dimension. The omitted locus in $X$
has smaller fiber dimension after shrinking.

For clarity, the arithmetic step on this model is as follows.
Abramovich gives a dominant rational map of a fibered power to a
positive-dimensional general-type target. His statement is over
$\mathbb C$. To use a finite extension of $K$, spread out a smooth
projective target model, the dominant map, and sections of one
pluricanonical bundle defining a generically finite map of the target,
over a finite-type $K$-subalgebra of $\mathbb C$. Shrink to preserve
smoothness, geometric integrality and both image dimensions, then
take a closed point. Weak Bombieri–Lang over that finite extension
gives a proper closed subset of the power containing all tuples of
rational points over a common rational parameter, including
indeterminacy. Taking the finite union of conjugates descends this
subset to $K$, as the total power is geometrically integral.

On a common dense affine chart and after shrinking $Y$, choose a
regular function on the power vanishing on the exceptional subset
but nonzero on every power fiber. For any $y\in Y(K)$, let $S$ be
the rational points of the chart in that fiber. If nonempty, specialize
successive slots to elements of $S$ while preserving nonvanishing
as a function of the remaining slots. This must stop before the last
specialization. At that stage every choice in the next slot makes the
function identically zero. Apply a $K$-linear functional to the tensor
factor for the later slots, chosen so the resulting function in the
next slot is nonzero. This gives a proper polynomial cut containing
$S$, of uniformly bounded degree in the fixed affine coordinates
because only finitely many monomials occurred originally. For empty
$S$ take the constant one.

Include the coefficients of this cut as further auxiliary parameters,
restricting to proper cuts by constructibility. Stratify constructible
sets into finitely many locally closed families. The cut and the chart
complement have strictly smaller fiber dimension. The induction then
gives exceptional sets depending only on $b$, simultaneously for all
choices of the extra parameters. For any given $y$ only one chosen cut
and its complement piece are required; there is **no summation over
possible cut coefficients**. Every operation used only finitely many
families. Their proper image closures in $B\times V$ have bounded
equation degrees on finite affine charts (or by projective closure),
as do the finite unions. This proves the claim. Apply it to
$Y=B\times\mathbb G_m$ and the whole open cover.

## Passing to arbitrary grids

For every subset $S$ of $\lceil n/2\rceil$ coordinates, take the fixed
exceptional set for those forms alone. On tuples outside its pullback,
fix the complementary coordinates and absorb their factors into
the twist. The count is $O(b^{\lfloor n/2\rfloor})$ for each $S$.
The remaining tuples lie in the intersection of all the pullbacks.
Its dimension is at most $\lceil n/2\rceil-1$, since otherwise on
some component $\lceil n/2\rceil$ coordinate functions are
algebraically independent, contradicting the corresponding proper
projection condition. A bounded-complexity variety of dimension $d$
has $O(b^d)$ grid points uniformly: project each component onto $d$
independent coordinates, bound finite fibers by degree, and repeat
on the smaller-dimensional locus of nonfinite fibers. The degree
bounds can equally be obtained by finite-type stratification.
This proves (1).

For the Paley application use the same repeated-row and smoothed
prime estimates as in [the grid note](paley-grid-moments.md), with
$h=6$ and $r=k$. Under the same additional analytic hypothesis,
$4\delta<\epsilon$ suffices and the cost in (5) becomes $12k\delta$
at every $k$. These statements concern prescribed libraries and
varying primes; they give no estimate at a single adversarial prime.
