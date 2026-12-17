# A locator quotient and a largest complete message subspace

At the BLS half-rate predecessor put

$$
 n=2^{30},\quad D=536870911,\quad A=549453955,\quad
 e=n-A=524287869,\quad g=A-D=12583044,\quad
 B=154095187621958656428822154526901524485.
$$

**Theorem (written proof).** On any injective grid of length $n$ over
a field of characteristic zero or greater than $n$, take $M>B$ distinct
messages of degree at most $D$ with at least $A$ hits apiece on one
received word. Mark any $A$ of these hits per label. Write $r,s$ for
the affine dimensions of the messages and their monic complementary
locators, and $c=d_V$ for the intrinsic degree of the locator series
in its own rational parameter. At all positive finite widths,

$$
 r+s=133\quad\Longrightarrow\quad
 c\ge s+7,\qquad c\ge s+8\text{ if }r\le63.                  \tag{1}
$$

In particular $(r,s)=(66,67)$ requires $c\ge74$. This strengthens
the [locator-fibre bound](locator-fibres.md) and extends the
[nodal exclusion](pp26-nodal.md) to arbitrary message series, even
when the two parameter fields differ. It does not exclude all lists
of combined dimension 133 or move an unrestricted first-failure bound.

## 1. A quotient using only the locator parameter

Pack width with powers of a transcendental, translate by one message,
and extend the constants to an algebraic closure $k$. Distinctness
and hits survive, locator dimension is unchanged, and the scalar
message span has dimension at most $r$. We use the original dimensions
throughout. The [degreewise contraction](pp26-sandwich.md) gives
$61\le r\le72$ under the theorem hypotheses. A
[later argument](pp26-curvature.md) excludes $r=61$, which is retained
in the tables here.

Use the [rational normalization](secant-rank.md) of the locators
$L_i$ only. In homogeneous notation they have common divisor $G$
of degree $e-ch$, parameter $t=a/b$ of height $h$ given by coprime
forms of degree $h$, and base-point-free residual series of degree $c$.
In particular
$$
 c\ge s,\qquad h\le e/s<g.                                    \tag{2}
$$
Choose parameter infinity away from all grid images and all zeros
of the residual locator forms. Thus $b(x)\ne0$ on the grid and
$L_i=G b^c Q_i(t)$ with $\deg Q_i=c$. Rescale each $Q_i$ to be
monic, allowing a nonzero scalar on the right. They span a space
of dimension $s+1$ since substitution and multiplication by the
fixed factor are injective. Monicity gives affine dimension $s$.

Every root $\tau$ of any $Q_i$ has a complete fibre of $h$ distinct
grid points, disjoint from the zeros of $G$. Indeed $a-\tau b$
divides the corresponding homogeneous locator, which splits with
simple finite grid roots and does not vanish at infinity. This also
shows that each $Q_i$ has simple roots and that none of them is
$t(\infty)$. Let $\Omega$ be the union of the roots of the $Q_i$,
$q=|\Omega|$, and $C$ the monic vanisher of the common marked hits.
The [common-divisor identity](common-agreement-quotient.md) uses only
the locator series here. With $Z$ the grid vanisher, up to a scalar,
$$
 Z=C G\prod_{\tau\in\Omega}(a-\tau b),\qquad
 \deg C=A-(q-c)h.                                             \tag{3}
$$
Every translated message $f_i$ vanishes on the roots of $C$.
If $R_i=f_i/C$, then for each nonzero $R_i$,
$$
 \deg R_i\le(q-c)h-g\le(q-c-1)h-1=(d+1)h-1,\qquad d=q-c-2.   \tag{4}
$$
The second inequality uses **$g\ge h+1$**. Since the list has at
least two members, (4) also proves $d\ge0$.

Now $X^u a^j b^{d-j}$, $0\le u<h$, $0\le j\le d$, form a basis
of the polynomials of degree at most $(d+1)h-1$. Indeed every listed
degree fits and there are exactly $(d+1)h$ members. Dividing any
relation by $b^d$ yields a relation in $1,X,\ldots,X^{h-1}$ over
$k(t)$. These powers are independent since $[k(X):k(t)]=h$.
Equivalently $a(X)-T b(X)$ is primitive and irreducible in $k[X,T]$
by coprimality and linearity in $T$, and has $X$-degree $h$. This
argument allows poles away from the grid and arbitrary degrees of the
dehomogenized $a,b$ with maximum $h$. In particular it requires no
monomial parameter and no absence of ramification off the palette.

Write uniquely
$$
 R_i=b^d\sum_{u=0}^{h-1} X^u p_{iu}(t),\qquad \deg p_{iu}\le d.
$$
On the fibre over each $\tau\in\Omega$, interpolate the $h$ values
$y(x)/(C(x)b(x)^d)$ of the translated word by one polynomial of
degree below $h$ in $X$, with coefficients $y_u(\tau)$. Both
denominators are nonzero by (3) and the choice of chart. For every
$i$ with $Q_i(\tau)\ne0$, all the points in this fibre are marked
hits for $i$. Interpolation gives $p_{iu}(\tau)=y_u(\tau)$ for every
$u$. This conclusion applies even to fibres on which all $R_i$ vanish.

Pack these coordinates with powers of a fresh transcendental $z$.
The polynomials $p_i=\sum z^u p_{iu}$ are distinct by uniqueness
above. Their span has dimension at most $r$, since the coefficient
maps used before packing were linear and packing is linear after
scalar extension. They agree with a single word $\sum z^u y_u$ on
the sets
$$
 Q(i)=\{\tau\in\Omega:Q_i(\tau)\ne0\},\qquad |Q(i)|=q-c=d+2.   \tag{5}
$$
Thus each $Q_i$ is the monic complementary locator for its marked
quotient hits. No bound on $q$ independent of $h$ is asserted. This
differs from descent by a common parameter, which can preserve the
original **intrinsic** message degree on a much shorter quotient.
Here the entire palette is kept at a possibly larger degree $d$.

## 2. Completeness from pair deletions

Suppose first $d+1\ge r$. Enlarge the span of the $p_i$ if necessary
to any $r$-dimensional space $U$ of polynomials of degree at most $d$.
No property of a nodal curve, generic cuts or GCDs of $U$ is needed.

For each $i$ consider evaluations on $U$ at the $d+2$ points in
$Q(i)$. They span the dual and still do after deleting one point.
Deleting two points loses at most one dimension, since degree-$d$
polynomials vanishing on the other $d$ points are a one-dimensional
space. Join the two points by an edge when the rank drops.

Every connected component is a clique. An edge is witnessed by an
evaluation vector supported on its two endpoints with both coordinates
nonzero. Two incident edges give the third by cancelling their common
coordinate. A component of size $k+1\ge2$ has $k$ independent such
vectors, from the edges of any spanning tree, by deleting leaves.
The different components have disjoint supports, hence
$$
 \sum_{\text{components}} k\le r,\qquad
 \#\text{edges}=\sum_{\text{components}}\binom{k+1}{2}.        \tag{6}
$$

For a component $S\subseteq Q(i)$ of size $k+1$, put $T=Q(i)\setminus S$
and write $W(T)$ for **all** degree-at-most-$d$ polynomials vanishing
on $T$. It has dimension $d+1-|T|=k$. All $k$ tree vectors above
come from members of $U\cap W(T)$, so
$$
                         W(T)\subseteq U.                      \tag{7}
$$
Conversely $W(T)\subseteq U$ implies every pair in $Q(i)\setminus T$
is joined, since the vanisher of the other $d$ points belongs to $W(T)$.

## 3. One largest clique controls every other label

If every $k$ in (6) is at most $\lfloor r/2\rfloor$, set
$a_0=\lfloor r/2\rfloor$ and take the fixed population to be empty.
Otherwise choose one largest clique across **all** targets, with
$k=r-a_0>r/2$, and keep its complementary set $T$. Thus
$0\le 2a_0\le r$. The fixed population comprises all labels with
$T\subseteq Q(i)$.

Every remaining label has all its clique parameters $k'\le a_0$.
Indeed, if $k'>a_0$, let $T'$ be the corresponding complement.
Both $W(T)$ and $W(T')$ belong to $U$ by (7), and their dimensions
sum to more than $r$. Their intersection $W(T\cup T')$ is nonzero,
so $|T\cup T'|\le d$. Now the dimension formula gives
$$
 W(T)+W(T')=W(T\cap T')\subseteq U.
$$
The inclusion into $W(T\cap T')$ holds by vanishing, and both sides
have dimension $d+1-|T\cap T'|$. If $T\not\subseteq T'$, the original
target would have a larger clique by the converse to (7). Thus
$T\subseteq T'\subseteq Q(i')$, contrary to the choice of a remaining
label. This is the subspace step checked in Lean.

## 4. Two separation counts

For the fixed population every message takes the same received values
at the sites $T$. Differences lie in $W(T)$, the product of one
fixed vanisher with the full space of polynomials of degree at most
$r-a_0-1$. Multiply the error rows (word minus message) by all linear
polynomials in the parameter. The resulting planes lie in dimension
at most $(r-a_0+1)+2$, since there are at most $r-a_0+1$ dimensions
of multiplied differences and two from one reference row.

Each error row meets the support of each other locator in at least
two points by (5) and the degree bound. The plane crossing condition
therefore holds. The [subspace separation inequality](shared-locator-rank.md)
with the locator lines in an ambient space of dimension $s+1$ yields
$$
           M_{\rm fixed}(s+1)\le\binom{135-a_0}{s}.           \tag{8}
$$
For a singleton the numerical inequality holds directly. If instead
$d+1<r$ in Section 2, apply the same plane proof to the entire list
with $T$ empty and degree allowance $r-1$. This gives (8) at $a_0=0$
with no remaining labels.

For every remaining target the edge count in (6) is at most
$\lfloor r(a_0+1)/2\rfloor$. Give label $i$ the space $P_i$ of
multiples of $Q_i$ by polynomials of degree at most two. These have
dimension three in an ambient space of dimension at most $c+3$.
Take products of coordinate functions indexed by bases of the
evaluations of $U$ on $Q(i)$. Each product vanishes on every other
$P_j$ because $p_j-p_i\in U$ is nonzero at some selected site,
forcing $Q_j$ to vanish there. On $P_i$ one gets a nonzero scalar
multiple of the product of the corresponding quadratic evaluations.

The [basis-product lemma](locator-fibres.md) gives at least
$\binom{r+2}{2}$ independent restrictions less the number of edges,
since the single drops vanish, every pair drop is at most one, and
any three quadratic evaluations are independent. The restrictions
for different labels occupy disjoint components. Counting all
degree-$r$ forms on the ambient space gives
$$
 M_{\rm rest}\left(\binom{r+2}{2}
       -\left\lfloor\frac{r(a_0+1)}2\right\rfloor\right)
                \le\binom{r+c+2}{r}.                         \tag{9}
$$
Using the full space $U$ in (9) and the smaller difference space in
(8) is legitimate because the populations are counted separately.

## 5. Exact comparisons and scope

For $61\le r\le72$, $s=133-r$, $0\le 2a_0\le r$, and $c\le s+6$,
the largest sum of the integer floors from (8) and (9) is
$$
 143765831240223036834427931505583639062<B.
$$
For $61\le r\le63$ the same test succeeds even with $c\le s+7$.
This proves (1). The nonnegative allowance in (8) is retained even
when there is no fixed population.

The stronger end comparison has maximum
$141758138462441412842973295120225151460$ at $(r,a_0)=(63,31)$.
At $(66,33)$ the same relaxed comparison with $c=s+7$ exceeds $B$.
That is a limit of this estimate, with no asserted realization.

The [hyperplane bound](pp26-castelnuovo.md) now implies, for every
positive integer $j$,
$$
             \dim V^j\ge (s+7)j-6 .
$$
The generic three-dimensional locator shortening has plane degree at
least nine, so its self-products are full through order eight. For
$r\le63$ both lower degree inputs rise by one. These statements
concern generic cuts or products of the parent series. They make no
claim of full mixed product rank at a particular specialization.

## 6. Verification

Run from the repository root.

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeMaximalSupport.lean
python3 -B scripts/probes/probe_pp26_maximal_support.py
```

[PrizeMaximalSupport.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeMaximalSupport.lean)
checks the forced-support argument from the dimension, intersection
and antitonicity laws of the vanishing spaces. It also checks the
finite table by kernel reduction and derives the strict budget bound
from (8) and (9). The axiom sets lie within propext, Classical.choice
and Quot.sound. The quotient construction, its geometric premises,
the graph-to-subspace argument, and the two separation inequalities
remain written proofs.

The [standalone verifier](../../../scripts/probes/probe_pp26_maximal_support.py)
checks all 408 parameter cells, 108 rational-map bases and 9,696
target graphs. These include all 400 hyperplanes of cubic polynomials
over the field with seven elements. A further check projects a genuine
three-label list on 18 sites to eight sites over three primes including
BLS. It has parameter $X^2/(1+X^2)$, a degree-one message ratio,
and locator ratios of coprime degrees two and three on the parameter
line. Thus the two original ratio fields differ. The example includes
a common hit, a common locator root, and an entire fibre on which all
messages agree while one label does not mark it. Its strict gap $3$
is just one more than the fibre size. These examples test the proof
mechanism, without extrapolation between characteristics.
