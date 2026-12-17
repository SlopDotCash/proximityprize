# Can a moving projective coordinate hide a large list?

## An extra freedom that disappears at large populations

An affine description $F_i=A+C z_i(R)$ for all the messages in a
list is quite restrictive. It allows the origin and unit of the
symbol at a physical site to vary. What happens if we give the
construction a third freedom, moving the point at infinity as well?
The natural invariant is then a cross-ratio of **four** messages.

Here is a result about arbitrary scalar words, with no partition of
the domain. Work over the algebraic closure $K$ of an eligible prime
field. At eighth rate put $h=2^{22}$, $n=256h$, $D=32h-1$,
$t=34h$. Suppose $M\ge2^{126}$ distinct polynomials of degree at
most $D$ each hit the same word at least $t$ times. Then for
any rational $R$ of degree
$$
 2236963\le d<\operatorname{char} K
$$
we have the implication
$$
 \boxed{\quad
 \text{all four-message cross-ratios lie in } K(R)
 \ \Longrightarrow\
 \text{all ratios of differences lie in } K(R).
 \quad}
$$
Ratios here are rational functions, formed before evaluation.
Thus, at the minimum sponsor budget, [the power and reflection
classification](list-fibre-clocks.md) already applies if the
**cross-ratio field** has index above $32h/37$. To see this,
a nonconstant field has a rational generator by the
[parameter extraction](list-projective-blocks.md), whose degree
is at most $2D$ by any nonconstant cross-ratio. A constant
cross-ratio field would allow a choice $d>2D$ in the theorem,
forcing an affine line, of size at most $n/(t-D)$ by counting
the zeros of its direction and the remaining hits.

The physical sites can in fact be any $n$ distinct field elements
for the boxed implication. Only its application to the prior
classification uses the grid.

### Why subsets appear

A fractional linear transformation can collapse distinct predictions
at a site. Its determinant measures the loss, with multiplicity.
One particular residue of the input can escape the collapse, and
sometimes several successive coefficients of its local expansion
matter. Record these as separate tests.

The apparent difficulty is that there can be arbitrarily many tests.
Also a test might carry several times the weight of another one.
The polynomial degree bound gives a limit on both problems. If the
point at infinity really moves, a determinant inequality holds
**in every choice of local coordinates**. Moving the coordinates
toward the tests of excessive weight bounds the sum of all excesses
at once. After this step we can count using just 120 tests.
A message contributes subsets of the tests it passes, with a
cardinality determined by how often it can coincide with its
neighbors. Each subset has at most 127 contributors. Parity cuts
the number of subsets in half.

## 1. General statement and coordinates

For $n$ arbitrary distinct finite sites keep $D>0,t>D$, and
$d=\deg R$ with $0<d<\operatorname{char}K$. Put
$$
 u=D/d,\qquad r=\lceil 2u\rceil,\qquad B_0=\lfloor n/(t-D)\rfloor .
$$
For $M\ge4$, if the cross-ratios descend and the ratios of
differences do not, we prove
$$
 M\le B_0 2^{r-1}+B_0(1+r)+1+2r . \tag{1}
$$

Normalize three messages to $0,1,\infty$ by one fractional linear
map over $K(X)$. The normalized messages are cross-ratios, so
writing $Y=R(X)$ we have
$$
 F_i=A(X)z_i(Y),\qquad z_i\in\mathbb P^1(K(Y)),\quad
 A\in\operatorname{PGL}_2(K(X)).
$$
Here a matrix acts on a projective column. If the pole
$A^{-1}\infty$ belongs to $\mathbb P^1(K(Y))$, first change the
coordinate over $K(Y)$ to put it at infinity. The resulting map
is affine and the conclusion holds. Assume throughout the proof
of (1) that the pole does not descend.

At each point $y$ of the parameter line choose a local coordinate
frame for the projective columns, given by a nonsingular rational
matrix over $K(Y)$, with identity at all but finitely many points.
This means that the column is expressed in this frame and the
matrix taking it to the physical line changes by the inverse
coordinate change on the right. Use primitive local columns for
$z_i$, meaning both entries are regular and some entry is a unit.
At a physical point $x$ over $y$, use this same frame pulled back,
and take the ordinary frame for the output at finite $x$.
At physical infinity use $(X^{-D}F_i,1)$ instead of $(F_i,1)$.
Represent the resulting map by a primitive local matrix $A_x$
by dividing out the minimum valuation of its entries. With $v_x$
the order of vanishing, write
$$
 c_x=v_x(\det A_x),\qquad
 w_{ix}=\min v_x(A_x z_i),\qquad
 C=\sum_x c_x,\qquad W_i=\sum_x w_{ix}.
$$
The minimum runs over the two coordinates of the image of the
primitive input. The adjugate matrix gives $0\le w_{ix}\le c_x$.
All sums of orders take place on the complete projective lines,
including points outside the grid.

Let $I_{ij}$ be the sum over $y$ of the orders of the determinant
of the two primitive input columns for $i,j$. It is a nonnegative
integer. The corresponding sum for the two output columns is
exactly $D$, by the finite roots of $F_i-F_j$ and the order
$D-\deg(F_i-F_j)$ at infinity. Taking determinants in each frame
gives
$$
 D=C+dI_{ij}-W_i-W_j,\qquad
 2I_{ij}=q_i+q_j,\qquad q_i=\frac{D-C+2W_i}{d}. \tag{2}
$$
Here the multiplicities of the pullback of each $y$ sum to $d$.
Using three indices gives $q_i=I_{ij}+I_{ik}-I_{jk}$.
Thus all the $q_i$ are integers of the same parity and at most
one is negative.

## 2. The cost of a moving pole

**Claim.** In every system of local frames, $C\ge D$.

Over a generic $Y$ take the $d$ distinct conjugates $x_\alpha$
solving $R(X)=Y$. The equation is irreducible over $K(Y)$ by
coprimality of the numerator and denominator and linearity in $Y$.
It is separable by the degree hypothesis. Use all ordered pairs
$(\alpha,\beta)$ on which the poles of $A(x_\alpha)$ and
$A(x_\beta)$ are distinct. The number with each given first or
last index is the same positive integer $s$, by transitivity and
failure of descent.

For each such pair set $\Phi=A(x_\alpha)A(x_\beta)^{-1}$. The
quantity $\Phi_{21}^2/\det\Phi$ is nonzero by the different
poles and independent of matrix scalings. The product over the
ordered pairs is invariant under the Galois group, hence a nonzero
rational function of $Y$. Its total order on the parameter line
is zero.

To compute an order locally use the valuation normalized by a
uniformizer at $y$. A physical point $x$ of ramification index
$e_x$ supplies $e_x$ branches, each contributing $v_x/e_x$ on
functions of its own coordinate. Indeed in a local parameter $z$
at $x$ the base uniformizer is $z^{e_x}$ times a unit, whose
$e_x$th root exists by coefficient recursion since $e_x<p$.
Absorbing this root into $z$ and inverting the resulting power
series gives the stated branches. The sum of the indices is $d$
by the homogeneous equation of the fibre.

Changing the downstairs frame cancels in $\Phi$. Changing to the
physical frames multiplies the ratio by the inverses of both
first-coordinate scaling factors, as follows by multiplying on
the left by $\operatorname{diag}(a,1)$ and on the right by
$\operatorname{diag}(b,1)^{-1}$. The ratio is divided by $ab$.
The only nontrivial scaling occurs at physical infinity and has
order $D$ there. The total order after this change, summed over
all ordered pairs and all $y$, is therefore $-2sD$.

In these frames the same transformation is represented up to
scalar by $A_{x_\alpha}\operatorname{adj}(A_{x_\beta})$, with
integral entries. Its determinant has order
$c_{x_\alpha}/e_{x_\alpha}+c_{x_\beta}/e_{x_\beta}$.
The order of the ratio is at least the negative of this.
Summing gives $-2sD\ge-2sC$, proving the claim.

### An alternative argument and the strict gap

In fact if $b=[K(X):K(R,P)]$ for the pole $P=A^{-1}\infty$, one
has $C\ge D+2b$. This argument works directly with polynomial
columns. The ordered-pair proof above also gives information about
the distribution of the contacts, used in the
[conjugate analysis](list-pole-conjugates.md).

Choose the infinity of the parameter coordinate away from the
finitely many exceptional frames. At a finite parameter place
write $H_y$ for the matrix taking local columns to the original
ones, scaled so its entries are integral there. Let
$H=\sum_y v_y(\det H_y)$, using identity away from the exceptions.
For a single global representative of $A$, write $a_x$ for the
minimum order of the entries of $T_x A H_y(R)$ before primitive
normalization, with $T_x$ the output scaling. Taking determinants
and using the zero total order of $\det A$ gives
$$
 C=D+dH-2\sum_x a_x .
$$

Seek columns $z$ of two polynomials in $Y$, each of degree at most
$L=\lfloor H/2\rfloor$, with $z\in H_y\mathcal O_y^2$ at all
finite places. Here $\mathcal O_y$ is the local ring of functions
regular at $y$. This imposes at most $H$ scalar linear conditions.
Indeed diagonalize each local matrix by invertible integral row
and column operations, using an entry of least order as the first
pivot. The two diagonal orders count the conditions on the two
transformed power series. The space of columns has dimension at
least $2(L+1)-H$.

Write $B$ for the bottom row of $A$. The map $z\mapsto Bz(R)$
is injective, since any nonzero kernel column would give the
descending pole. Every resulting function has order at least
$a_x-L e_x\mathbf 1_{R(x)=\infty}$ at $x$. A nonzero one gives
$\sum a_x\le dL$. For odd $H$ this proves $C\ge D+d\ge D+2b$.
For even $H$ take two independent columns. The ratio of their
images is nonconstant and belongs to $K(R,P)$, since the common
scalar in the bottom row cancels. Its degree is at least $b$ by
the tower law. It is at most $dL-\sum a_x$ by the common local
lower bounds, since the degree of the ratio of two functions
is minus the sum of the minima of their two orders. This proves
the strict gap in all cases.

## 3. Balancing and counting local conditions

We can choose the frames so that at each $y$ no residue of the
projective column occurs for more than half the messages.
Indeed minimize the nonnegative integer $\sum_{i<j}I_{ij}$.
If $k$ columns share a reduction, put it at $(0,1)$ by a constant
change and divide the first coordinate by a uniformizer at $y$.
Use primitive columns again. This decreases pair orders by one
within the $k$ columns, increases them by one within the other
$M-k$, and leaves mixed pairs unchanged. The total strictly
decreases for $k>M/2$. The same calculation in (2) says this
operation decreases each $q_i$ by one in the chosen class and
increases each other $q_i$ by one.

Fix such balanced frames. At $x$ take a primitive row of $A_x$
and complete it to an invertible integral matrix. In this basis
the second row, up to exchanging rows, has second coefficient of
order $c_x$. Thus $w_{ix}$ is the minimum of $c_x$ and the order
of the primitive row applied to $z_i$. For $1\le l\le c_x$,
the condition $w_{ix}\ge l$ prescribes a single projective
column modulo the $l$th power of the physical uniformizer.
On the parameter line it is either empty or prescribes a single
residue through depth $\lceil l/e_x\rceil$. In fact two primitive
columns give the same physical residue to that order exactly when
their determinant on the parameter line has order at least this
depth. This follows also by choosing a common unit coordinate.

Group identical prescriptions at the same place and depth, keeping
different depths separate even when the same messages satisfy
them. Ignore tests passed by no message. For such a test $v$ let
$s_v$ be its multiplicity, the number of pairs $(x,l)$ producing
it. Write $n_v$ for its number of followers. Then
$$
 \sum_v s_v\le C,\qquad n_v\le M/2,\qquad
 W_i=\sum_{v\ \text{passed by }i}s_v .
$$
At any fixed $y$ and depth the sum of $s_v$ is at most $d$, since
each $x$ contributes at most $e_x$. The children of a test are
the one-step refinements of its residue. The sum of their weights
is at most the parent's weight. For each $x$ a deeper test can
occur only if the preceding group of $e_x$ conditions was full.

### Controlling all large multiplicities at once

At each $y$ the tests with $s_v>d/2$ therefore form one initial
chain, possibly empty. We claim
$$
 \sum_v(2s_v-d)_+\le C-D. \tag{3}
$$
For a chain of length $b$ take a column passing the last test,
put this column at $(0,1)$ by a locally invertible change and
divide the first coordinate by the $b$th power of a uniformizer
at $y$. On the right of the physical matrix this multiplies the
first column by a factor of order $be_x$. The new common order
of all entries before making the matrix primitive is
$\min(be_x,w_{ix})$ for the chosen column $i$, since the
old matrix was primitive. Hence the determinant order changes
by $be_x-2\min(be_x,w_{ix})$. Summed over $x$ over $y$ this is
$bd-2\sum_{\text{chain}}s_v$. Make these changes at all the
places with such chains. The resulting $C$ is still at least $D$
by Section 2. This proves (3). Return to the balanced frames.

## 4. Compress to a finite set of tests

Write $c=C/d,\ a_v=2s_v/d$. We have
$$
 \sum_i q_i=M(u-c)+\sum_v a_v n_v,\quad
 \sum_v a_v\le2c,\quad \sum_v(a_v-1)_+\le c-u .
$$
In particular the mean of $q_i$ is at most $u$. First truncate the
$a_v$ to one. If their sum still exceeds $2u$, reduce them further
until it equals $2u$. The weights $b_v$ left in $[0,1]$ satisfy
$$
 \sum_v(a_v-b_v)
 =\max\left\{\sum_v(a_v-1)_+,\ \sum_v a_v-2u\right\}
 \le2(c-u).
$$
Since $n_v\le M/2$, we have $\sum_i q_i\le\sum_v b_v n_v$.

Now simply take the $r=\lceil2u\rceil$ most followed tests, or
all tests if fewer. They have at least this many incidences, by
moving weight to the largest counts first. Let $k_i$ count the
chosen tests passed by message $i$. We have
$$
 \sum_i (1+k_i-q_i)\ge M. \tag{4}
$$
The sign is useful here. A message passing fewer tests than its
level may make a negative contribution.

## 5. A subset can pay for only a few messages

First suppose a subfamily on any local frames has $q_i=0$ throughout.
By (2) its columns have pairwise distinct reductions at **every**
place. Write $L$ for its size. At a physical site with invertible
reduced matrix the received symbol selects at most one. With
singular reduction, the matrix has rank one by primitivity. All but
at most one column give the same output. Thus the number $b_x$
of hits at a site is at most one or at least $L-1$. For $L>1$,
$$
 (L-1)(Lt-n)\le\sum_x b_x(b_x-1)\le L(L-1)D
$$
by counting common roots of the differences on the domain.
Hence $L\le B_0$, also true for $L=1$.

For any positive $q$, take any $q$ distinct chosen tests. At most
$B_0$ messages of level $q$ pass all of them. Indeed if any pass
them, all tests at one place must lie along a single chain.
At that place the deepest test forces as many common successive
residues as its depth, which is at least the number selected there.
Perform that many one-step changes of Section 3, using just the
number selected. The columns of the subfamily stay together at
each required step, since a division removes just one order of
congruence. Over all places these changes lower the level of every
member from $q$ to zero. Apply the preceding bound in the new
frames.

For $q_i>0$ we have $1+k_i-q_i\le\binom{k_i}{q_i}$, including
the case $k_i<q_i$. Charge all those subsets. The common parity
of the levels allows at most $2^{r-1}$ subsets, by toggling one
fixed element of an $r$-set and padding if necessary. Zero levels
contribute at most $B_0(1+r)$. If one level is $-x<0$ all others
are at least $x$, so $(M-2)x\le Mu$ and $x\le2u\le r$. Its
contribution is at most $1+2r$. Combining with (4) proves (1).

For the eighth rate $B_0=127$, since $n/(t-D)=256h/(2h+1)$.
The degree threshold gives $r\le120$. Therefore
$$
 M\le127\cdot2^{119}+127\cdot121+241<2^{126},
$$
the desired contradiction.

## 6. A check on the need for a population bound

Let $U=X^{8h}$ on the normalized eighth-rate grid. Choose three
disjoint antipodal pairs $\{\pm a_j\}$ of 32nd roots of unity.
Take the eight products $\prod_{j=1}^3(U\pm a_j)$ with independent
signs. Under $U\mapsto-U$ all eight transform by
$z\mapsto-\prod_j(U^2-a_j^2)/z$. Hence all cross-ratios belong
to $K(U^2)$. Ratios of differences cannot all descend there,
since on three distinct symbols the displayed inversion cannot
agree with an affine map. Each product hits zero on $24h$
physical sites. Put zero on the six fibres and assign disjoint
additional sets of $10h$ sites to each message outside those
fibres, possible since $48h+80h<256h$. This gives a single
received word witnessing the required hits for all eight.

## Verification boundary

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/ListProjectiveDescent.lean)
addresses the scalar invariance, weight truncation, level-zero count,
negative level bound and eighth-rate numerics. In particular
`signed_subset_bound` proves the signed subset count including
the parity saving and the sum over all messages, assuming the
test system with its degree, parity and multiplicity bounds.
The arguments involving local frames, descent and the extraction of
the test system are written. This theorem rules out an additional
freedom in a high-index construction. It leaves the unrestricted
low-index case open.
