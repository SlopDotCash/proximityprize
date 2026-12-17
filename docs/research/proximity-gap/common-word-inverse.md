# An inverse theorem near the shared-rank ceiling

This answers a restricted form of [#4789](https://github.com/SlopDotCash/proximityprize/issues/4789).
The restriction is the **density relative to the binomial rank bound**.
A large absolute list alone does not imply the conclusion.

Take distinct messages of degree below $k$ on $n$ distinct field elements,
all agreeing with the same word on $A\ge k$ chosen sites each. Use arbitrary
marks. Translate the first message and the word together. Let $U$ be the
linear span of the translated messages and $V$ the span of the monic
complementary locators. Put
$$
 r=\dim U\ge2,\quad s=\dim V-1\ge1,\quad N=r+s,\quad
 D=\binom Nr,\quad E=\binom{N-2}{r-1}.
$$
Write $M$ for the list size and $g=A-k+1$. Work over an extension of
constants when necessary. For positive finite width, pack first and take
$r$ over the extension. The assertions concern those packed spaces.

**Theorem.** If $M>D-E$ then there is one rational parameter $t=P/Q$,
of degree $h$, such that after common scalings $U,V$ are the complete
progressions of lengths $r,s+1$ in $t$. There are exactly $N$ active
parameter values (defined below), each with a full fibre of $h$ distinct
grid sites. The locators have a possibly constant common factor and otherwise use full fibres.
Moreover
$$
  g\le h,\qquad (r-1)h\le k-1,\qquad sh\le n-A,\qquad Nh\le n .
$$
At equality $M=D$, the marked sets are precisely all choices of $r$
of these $N$ fibres together with the fixed common marks. This recovers
the geometry of the [known equality family](shared-locator-rank.md)
without assuming cyclic symmetry. It does not require an intermediate field
of the original ground field or say the parameter is a monomial.

The excluded fraction $E/D=rs/(N(N-1))$ is about one quarter at a
balanced split. The result holds in every characteristic on injective grids.

## Two pencils control the deficit

Use independent generic point cuts as in
[degree-resolved contraction](pp26-sandwich.md#keep-the-degree-through-both-contractions),
retaining dimensions $i$ and $j$ in $U_i,V_j$. Suppose the product
of the two resulting pencils $U_2 V_2$ has dimension four. The same
holds along every generic path ending at that shape since the dimensions
are ranks over independent indeterminates.

Write $t$ for the ratio of the basis of $U_2$. For any $j\ge2$,
$\dim(V_j\cap tV_j)\le j-2$. Indeed shortening $V_j$ at $j-2$
further independent points would otherwise retain a nonzero intersection,
giving a product relation. The further cuts commute with this intersection:
$t$ is finite and nonzero at those points. The same argument with roles
exchanged bounds $\dim(U_i\cap t' U_i)\le i-2$ for the ratio $t'$ of $V_2$.

Let $T(i,j)$ sum the dimensions of the **unlifted** diagonal kernels,
including degree zero. The pencil formula bounds the positive-degree
terms of $T(2,j)$ by $(j-a-1)_+$ at degree $a\ge1$. The reason is that
the possible coefficients form the space of $v$ with $v,tv,\ldots,t^av$
in $V_j$. These spaces decrease strictly until zero, by transcendence of $t$.
Thus $T(2,j)\le j+\binom{j-1}{2}$. In $T(i,2)$ only degrees zero
and one survive and their sum is at most $2+i-2=i$.
Contraction satisfies $T(i,j)\le T(i-1,j)+T(i,j-1)$ in the interior.
Subtracting these two edge bounds from $\binom{i+j-1}{i}$ gives
deficits $j-1$ and 1. Pascal induction gives deficit at least
$\binom{i+j-3}{i-1}$ everywhere. At $(r,s+1)$ this is $E$, contradicting
the assumed density by the [diagonal rank bound](locator-product-rank.md).
The [independent-cut failure](fixed-word-prolongation.md#why-independent-cuts-lose-the-word)
explains why we use unlifted kernels at this step.

Thus the two pencils have product dimension three (at least three follows
by increasing leading degrees). Fix $t$ from $U_2$ before imposing the
independent cuts on $V$. The intersection $V_2\cap tV_2$ is nonzero,
so $\dim(V\cap tV)\ge s$. Here evaluation at $s-1$ fresh points imposes
independent conditions up to the dimension of that intersection, by the
generic evaluation determinant. Since $t$ is nonconstant the dimension
is exactly $s$. Intersecting successively with $t^{-1}V,\ldots,t^{-s}V$
costs at most one dimension per step, because each new condition asks
that the last power, already in $V$, lie in $V\cap t^{-1}V$. Thus a
nonzero $v$ gives a basis $v,tv,\ldots,t^sv$.

Conversely fix a ratio $t'$ of $V_2$ before imposing the independent
cuts on $U$. The same proof yields a progression in $t'$ on $U$.
In the extension containing all cut parameters, shortening the complete
progression of $V$ leaves a common factor times $\langle1,t\rangle$
because the fresh parameter values are distinct. Hence $t'$ is a
fractional linear transform of $t$. The two complete progressions can
be expressed in $t$ after rescaling.

## Counting active values of the common word

Take relatively prime polynomials $P,Q$ representing the parameter.
A projective change can ensure $Q$ has no grid zero. Clearing denominators
gives
$$
 U=C Q^{r-1}\langle1,t,\ldots,t^{r-1}\rangle,\quad
 V=B Q^s\langle1,t,\ldots,t^s\rangle
$$
with polynomial $B,C$, by coprimality. The maximal degrees are
$\deg C+(r-1)h\le k-1$ and $\deg B+sh=n-A$.
In particular every monic locator, having the full latter degree
and being squarefree and split on the grid, has $B$ as its fixed part.
Each of its other $s$ linear factors in homogeneous parameter coordinates
pulls back to degree exactly $h$, with distinct grid roots disjoint from
the others and from $B$. This also rules out a root at infinity in those
parameter coordinates since $Q$ is nonzero on the grid.

A value is active if it occurs on a grid site where $BC\ne0$.
There are at least $N$ such values, since $UV$ evaluates injectively
by $k-1+n-A<n$ and has dimension $N$. At each active value some locator
is nonzero since $V$ is complete after scaling. The normalized word
$y/(C Q^{r-1})$ must be constant there on sites with $BC\ne0$, as one
such decoder supplies all those values. Each normalized decoder has degree
below $r$ and misses at most $s$ active values.

Select $N$ active values. Each decoder hits at least $r$ of them.
The collections of hit $r$-subsets are disjoint by interpolation.
Call a decoder plain when it hits exactly $r$ in this selection.
If $p$ are plain, counting subsets gives
$$
  p+(r+1)(M-p)\le D,\qquad p\ge M-(D-M)/r.
$$
Since $N(N-1)\ge(r+1)(s+1)$ for $r\ge2,s\ge1$, the density assumption
implies $p>D/(s+1)=\binom N{r-1}/r$. Two plain decoders therefore share
an $(r-1)$-subset. Both exhaust their $s$ possible misses on the selection,
so both would have to hit every additional active value. One additional
value would force equality of these two decoders. Thus the active
count is exactly $N$.

Every active value is missed by some plain decoder. Otherwise all
$\binom{N-1}r$ subsets avoiding it are unused or belong to nonplain
decoders. Their total is at most $D-p\le(1+1/r)(D-M)$, strictly below
$\binom{N-1}r$ when $s\ge2$ because $(r+1)\le N-1$.
For $s=1$ the strict hypothesis already forces $M=D$.
Thus each active value has a full fibre by the factor argument.
The two plain decoders sharing $r-1$ values have complementary locators
whose marked sets differ by just one fibre exchange. They agree on $A-h$
sites, forcing $A-h\le k-1$. This proves all inequalities. At $M=D$
every decoder is plain and every subset occurs. At lesser densities a
nonplain member can omit additional fibres outside the active set.

## Minimal product alone forces the grid

In fact the following conclusions already hold under $\dim UV=N$,
with **no list density hypothesis**. The preceding density test forces
this equality by the two progressions. Conversely, from a product of
dimension $N$ each independent generic point cut loses at least one
product dimension and cannot lower it below the sum of the two remaining
dimensions minus one. Thus the pencil product has dimension three,
and we recover both progressions exactly as above.

There cannot be more than $N$ active parameters. Write $w$ for the
normalized word there. Because $L_i$ span $V$ and $yL_i=f_iL_i$ on
the grid, the image of $yV$ on the grid is contained in the image of
$UV$. Hence each $t^j w$, $0\le j\le s$, agrees at every active value
with some polynomial $P_j(t)$ of degree below $N$. If there were more
than $N$ values then $P_{j+1}=tP_j$ identically by the root bound.
This gives $\deg P_0<r$. All normalized messages would equal $P_0$
since each agrees at at least $N-s=r$ active values. This contradicts
the message dimension. There are therefore exactly $N$ active values.

At each active value at least one decoder misses the normalized word.
Otherwise all messages agree there with the translated zero member,
impossible since $U$ is complete after scaling. Its locator must vanish
on this value, hence the value has $h$ distinct preimages on the grid,
all disjoint from $B=0$. These $Nh$ sites exhaust those fibres, though
some preimages can have $C=0$. There are exactly
$$
 c_0=n-\deg B-Nh=A-rh
$$
further sites away from $B=0$. On those $C=0$, so
$0\le c_0\le\deg C\le k-1-(r-1)h$, again giving $g\le h$.

**Completion on the same grid.** Even if the given list is sparse, there
is a possibly different centre with at least $D$ distinct messages at
$A$ agreements, already at width one over the original field. To see
descent, $V$ is defined over that field. Cut it to a pencil using $s-1$
independent grid evaluations, possible by injectivity. In progression
coordinates these remove distinct parameter values and leave a multiple
of $\langle1,t\rangle$. The ratio of two ground-field basis elements of
that pencil is therefore a fractional linear transform of $t$. Choose
this as parameter, moving its pole off the grid by another ground-field
transformation (there are at least $n+1$ projective values). Fibre
incidence and degree are preserved. Use $C_0$ the monic vanisher of the
$c_0$ further sites. For each $r$-subset $I$ of active values take
$$
 f_I=C_0 Q^{r-1}\left(t^r-\prod_{b\in I}(t-b)\right),\qquad
 y_*=C_0 Q^{r-1}t^r\quad\text{on the grid}.
$$
The leading terms cancel, giving degree at most $c_0+(r-1)h=A-h<k$.
The messages are distinct, and the hits are exactly the $c_0$ sites
and the chosen fibres. Copying coordinates gives every positive width.
This constructs a family for those dimensions, without asserting that
the original word realizes it.

## No loss under prolongation

Under the same minimal-product hypothesis the stable count in
[fixed-word prolongation](fixed-word-prolongation.md) is exactly $D$.
At $B=0$ every locator evaluation vanishes. When $B\ne0,C=0$ the word
vanishes because some locator is nonzero there. Everywhere else divide
the site equations by the common nonzero factors, leaving exactly the
$N$ distinct rows of the normalized problem. The message and locator
spaces now consist of all polynomials of degrees below $r$ and $s+1$
respectively. The normalized word need not separate the subsets.

For independent indeterminate word values on these $N$ sites, every
$r$-subset yields a distinct interpolating message with the complementary
locator. For every $t_0\ge s$, the whole sequence system through $t_0$
has nullity at least $D$ by the [separation argument](fixed-word-prolongation.md#the-projected-sum).
Specializing the word can only lower matrix rank, so this holds for the
actual word. The unlifted diagonal sum is at most $D$ by the Pascal bound
and the terms beyond $s$ vanish. Thus every depth has zero loss relative
to the unlifted sum. Conversely, attaining $D$ even in the unlifted sum
requires $\dim UV=N$. Indeed degree one has dimension $r(s+1)-\dim UV$,
and no degree exceeds its complete-progression bound
$(s+1-a)\binom{r+a-2}{a}$ for $0\le a\le s$. This last bound follows by
the two [graded contractions](pp26-sandwich.md) using the pencil or
one-dimensional edges and Pascal's identity. It sums to $D$.
Here zero loss describes the matrix bound. The actual number of distinct
messages can be smaller when several subsets interpolate the same word.

## Numerical reach and limits

At the BLS half-rate predecessor $A=549453955$, $g=12583044$ and
$\lfloor n/g\rfloor=85$. Thus for $N\ge86$ the theorem rules out
$M>D-E$ even on nonsmooth domains. At $N=134$ this still leaves the
central splits $56\le r\le78$. The [mixed-rank investigation](https://github.com/SlopDotCash/proximityprize/issues/4783)
excludes all of dimension 134 by additional geometric constraints. The inverse theorem is a density
criterion, independent of those sharper numerical exclusions.

Run `python3 -B scripts/probes/probe_common_word_inverse.py`.
The [integer and field checks](../../../scripts/probes/probe_common_word_inverse.py)
test the full and one-deletion examples, the two-dimensional pencil edge,
the strict counting thresholds, and the BLS splits.
A sparse example uses four marked secants among five active values.
Three of the values are collinear, so ten pairs give eight distinct
secants. The projected counts remain $4,3,2,1$ through depth five.
Replacing the word by $t^2$ realizes all ten. The generic-point
argument and rational-function classification are written proofs.

The [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/CommonWordInverse.lean)
checks the active-parameter bound for two distinct decoders with the
indicated lifts, the Pascal deficit, the two plain-count inequalities and the
capacity obstruction at 86. It does not assume the geometric conclusion
as a new axiom or establish that conclusion end to end.
