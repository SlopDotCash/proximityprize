# A fractional linear change on every row

At the eighth rate let $h=2^{22}$ and take at least
$B=154095187621958656428822154526901524485$ distinct scalar
messages of degree below $32h$ on an eligible multiplicative coset.
Each has at least $34h$ agreements with one arbitrary word. Work
over the algebraic closure $K$ and rescale the coset to $\mu_{256h}$.
The row at $x$ is the labelled vector $(F(x))_F$.

**Theorem.** Set aside at most $h/10$ sites. Suppose the rest
can be grouped in classes of at least $19h/20$ sites each such
that within each class any two rows differ by a single fractional
linear transformation, applied simultaneously to all entries.
There is no condition on how the received symbols transform.
Then the whole list has the [power or reflection description](list-projective-blocks.md),
with a parameter
$$
 R=X^h\quad\text{or}\quad R=X^{h/2}+cX^{-h/2},\qquad c\in\mu_{512}.
$$
In particular, 256 equal classes suffice, even when their
correspondences move infinity. There is no upper bound required
on the class sizes. [Section 5](#5-different-exceptions-for-every-message)
allows up to 20,971 errors per message as well.
No invariance of the partition under rotations
is assumed.

### Why shortening helps

Trying to pass from the grid to a rational map directly would
leave a large allowance for accidental coincidences. An equation
in two points of the grid involves products of message differences.
Its intersection with a second equation can have size proportional
to the **square** of the message degree.

Fix the value of a message at just one site. This fixes a whole
class, whether it gives any more hits or not. After several such
steps divide out the common differences. Their roots disappear
from the degree bound while most of the grid is still available.
The allowance for accidental coincidences has now shrunk much
faster than the number of pairs. After recovering a rational
map for the shortened family, we only need a single direction
from that family to return to the original list.

## 1. Fixing whole classes with a finite population

Measure sizes in units of $h$, and write $m=19/20$. Starting
with the entire list, fix classes until their total size $a$
reaches at least $28.5=30m$. When the current size is $b<28.5$,
each survivor has at least $33.9-b$ units of hits on the remaining
classes. Some site is hit by at least the fraction
$$
 p(b)=\frac{33.9-b}{256-b}.
$$
Keep all those messages, fixing their common value at that site
and therefore on its whole class.

The last class might be very large. Use the following two estimates
for the number of survivors, according to the final $a$.

| Final fixed size | Population strictly above | Upper bound on the shortened degree in units of $h$ |
|---|---:|---:|
| $28.5\le a\le29$ | 12,285 | 3.5 |
| $29<a$ | 5,343 | 3 |

Indeed there are at most 30 selections. Align them at the end of
a sequence of length 30, numbered from zero. Before selection
$j$ the cumulative size is at most $jm+1/2$ in the first case,
because the remaining $30-j$ classes including this one add at
least $(30-j)m$. In the second case work backwards from **before**
the last selection when the size was below $28.5$. The cumulative
size before $j$ is then at most $jm+m$. As $p$ decreases, the
respective lower bounds are
$$
 B\prod_{j=0}^{29}p(jm+1/2),\qquad B\prod_{j=0}^{29}p(jm+m).
$$
Unused positions only decrease these products.

In particular there are two different survivors, so $ah\le32h-1$.
Subtract a survivor from all the others and divide by the vanisher
of the fixed sites. Apply the same transformation to the received
word off those sites. The resulting messages have degree at most
$E=32h-1-ah$ and at least $34h-ah$ hits each outside the fixed
sites. The difference between required hits and degree is unchanged.
Within each remaining class the shortened rows still transform
by fractional linear maps.

## 2. From pairs of sites to a rational map

The cross-ratios of the shortened messages generate a nonconstant
field. If they were all constant, apply the
[projective subset bound](list-projective-descent.md#1-general-statement-and-coordinates)
to an arbitrary map of degree greater than $2E$ and below the
characteristic. With $B_0\le127$ and $r=1$, the nonaffine
alternative is impossible. Then every ratio of differences
would be constant, giving an affine line, of size at most 127
by counting variable hits. Degree zero itself also gives at most
127 messages by disjointness of the hits.

Take a generator $R_0$ of the cross-ratio field and write
$d=\deg R_0$. It exists by the
[rational field argument](list-projective-blocks.md#2-find-the-hidden-parameter-and-count-its-distinct-values).
Normalize three distinct survivors to $0,1,\infty$ and use the
coordinates of the others as generators of the field. They are
cross-ratios of degree at most $2E$. On the remaining classes
discard the sites where two of the anchors agree. This leaves
$Lh$ sites with
$$
 L\ge256-0.1-a-3E/h\ge216,\qquad
 \#\text{classes}\le\lfloor(256-28.5)/m\rfloor=239.
$$
Count the classes before discarding anchor coincidences.
Every ordered pair within a remaining class gives equality of
all the normalized coordinates, interpreted projectively.

For each nonconstant coordinate $A/B$ use the equation
$A(X)B(Y)-B(X)A(Y)=0$ in reduced form. The gcd of these
equations is the bidegree-$(d,d)$ equation $R_0(X)=R_0(Y)$,
by the separable gcd argument in the same field proof.
After removing it the residual equations have no common curve.
Two linear combinations have no common curve either, for a
generic choice over $K$. Indeed for any nonzero first choice,
avoid its finitely many irreducible factors in the second.
The constant residual case has no exceptional pairs.
By intersection on $\mathbb P^1\times\mathbb P^1$ the number
of remaining exceptional pairs is at most $2(2E-d)^2$, using
the bidegree bound $(2E-d,2E-d)$ on each equation. Thus by
Cauchy there are at least
$$
 (Lh)^2/239-2(2E-d)^2
$$
ordered grid pairs on the actual rational correspondence.

Suppose $t=d/h<1$. Write $s$ for the order of the subgroup of
grid rotations and reflections fixing $R_0$, divided by $h$.
The [grid collision bound](list-fibre-clocks.md#1-collisions-outside-the-symmetry-group)
gives
$$
 L^2/239\le2(7-t)^2+Ls+\frac{512}{7}(t-s)+34(t-s)^2. \tag{1}
$$
Here $s$ is dyadic and $t/s$ is a positive integer.
The left side minus $Ls$ increases for $L\ge216$. At $L=216$
use $t^2\le t$ and $(t-s)^2\le t-s$. The right side is at most
$$
 98+(512/7+8)t+(216-512/7-34)s.
$$
This is too small for $s\le1/8$ or for $s=1/4,t\le3/4$.
The only remaining possibility $s=t=1/2$ fails (1) directly.
Thus $d\ge h$.

## 3. Returning to the original messages through one direction

The projective subset bound now has $r=\lceil2E/d\rceil\le7$
in the first population case and $r\le6$ in the second. The
corresponding nonaffine caps are 9,159 and 4,966, below the two
surviving populations. So the ordinary ratios of differences
descend to $K(R_0)$. Clearing common factors on the parameter
line, as in the field proof, bounds the affine dimension of
the survivors by $1+\lfloor E/d\rfloor\le4$. Reversing the
shortening preserves this dimension.

Here is the reason this helps even for the messages previously
discarded. Work on the affine span of the survivors, with its
original polynomial coordinates. Impose all the known row
relations of the **full** list,
$$
 F(y)(cF(x)+d')=a'F(x)+b'.
$$
These are equations of degree at most two in the coefficients.
If the common zero set were finite, affine Bézout would bound
its size by $2^4$. One may cut by generic linear combinations
until the dimension reaches zero, avoiding any positive-dimensional
component at each stage. As there are thousands of survivors, a
positive-dimensional component exists. Its projective closure
meets infinity. A point there is represented by a nonzero direction
polynomial $H$ of degree below $32h$ in the difference space
of the survivors.

For any genuinely nonaffine relation the quadratic part forces
$cH(x)H(y)=0$. Consequently **outside the zeros of one polynomial
all of the row relations are affine on the full list**. Moreover
a row constant on the full list would give $H(x)=0$ too. This
argument uses every imposed equation, including those which may
restrict to zero on the affine span.

## 4. Recovering the power or reflection

There are at least $223h$ nonzero sites left after the original
exception allowance and the zeros of $H$. They have at most
$\lfloor256/m\rfloor=269$ affine directions. We spell out the
small adjustment to the [product-space proof](list-projective-blocks.md).

The full affine dimension $r$ is at least 29. At dimension $j$
the number of common zero sites of the difference space in units
of $h$ is at most
$$
 a_j=\frac{32\cdot269-223(j-1)}{269-(j-1)}
$$
by imposing zeros at the $j-1$ largest remaining directions.
This uses $a+(j-1)(223-a)/269\le32$ for the true common zero
mass $a$. Counting hits on variable sites, dimension at most 28
would give at most
$\prod_{j=1}^{28}(256-a_j)/(34-a_j)<B$ messages.

Sixfold products of the differences are determined on the remaining
sites and span dimension at most 269. Write $q$ for the degree
of the primitive homogeneous forms on the full difference-ratio
parameter line. The same product growth proof with five increments
gives $r+5\min(q,2r-3)\le269$, hence $q\le48$.
Projection from the degree-$q$ rational normal curve can identify
at most $q+1-r\le20$ excess parameter values, since
$2(q+2-r)\le q+1$ and the forest argument of that proof applies.
Thus at most 289 parameter values occur on these sites.

If the index of the full difference-ratio field in units of $h$
were $t\le32/37$, put $Lh$ for the remaining site count. Capacity
gives $t\ge L/289\ge223/289>1/2$, so $s\le1/4$ for the normalized
grid symmetry order of this parameter. The same collision bound
would give
$$
 L^2/289\le Ls+\frac{512}{7}(t-s)+34(t-s)^2
$$
which already fails at $L=223$ and only gets worse as $L$
increases. The [large-index theorem](list-fibre-clocks.md)
proves the claimed classification.

## 5. Different exceptions for every message

In fact the conclusion of the theorem still holds under the
following weaker hypothesis. Retain the same class sizes and
common exception allowance. For each class $J$ let $z_{i,J}$
be one projective symbol per message and let $T_x$ be a fractional
linear transformation at each site in $J$. Suppose
$$
 F_i(x)=T_x(z_{i,J})\qquad (x\in J)
$$
except at at most $h/200$ sites **per message across all classes**.
Thus each message may have its own 20,971 exceptions. There
need be no sites where the entire list is correct. Only the
agreement with the original received word is counted as before.

The point is to take unions of exceptional sets only for small
witnesses. In the middle of the proof even this is too costly.
There the exceptional sites become poles, each charged just to
the one message carrying it.

### A witness on at most seven messages

In Section 1 sample only hits where the model is correct, replacing
$33.9$ by $33.895$. A common correct observation fixes the latent
symbol of every survivor in that class. In the two population
cases the resulting sizes exceed 12,167 and 5,289, respectively.
Keep all selected classes for counting losses. On their union
each survivor has the same predicted observations off its own
exceptional sites. If a prediction is infinite we can replace
it by zero, since it must already be exceptional for every
survivor.

Fix three survivors as anchors. For any seven or fewer survivors
including these anchors there are at least $(28.5-7/200)h$
common evaluations on the selected classes. After subtracting
one member and dividing by this common vanisher, the tuple's
degree is below $3.535h$. In particular each anchored ratio
has degree below $7.07h$. If the cross-ratio field of all
survivors is nonconstant and of index below $h$, start with one
nonconstant anchored ratio and adjoin others whenever this
enlarges the field. At most three further ratios are needed
to get below $h$, since each strict enlargement at least halves
the index. This uses at most seven survivors in all.

For this tuple write $a$ for the full selected mass. The common
sites removed have mass at least $a-7/200$, so the shortened
degree is below $(32-a+7/200)h$. On the unselected classes
discard all errors of the tuple and the pairwise coincidences
of the three shortened anchors. There remain at least
$$
 (256-0.1-a-7/200-3(32-a+7/200))h\ge216h
$$
sites, in at most 239 classes. Apply Section 2 with $7.07$ in
place of $7$. Its estimate still contradicts an index below
$h$. Indeed at $L=216$, after bounding the squares as there,
the right side for $s\le1/8$ is at most 194.44, below
$216^2/239$. The other two ranges also pass by direct substitution
in the linear bound for $s=1/4$ and the original quadratic for
$s=t=1/2$.

We have therefore found a field $K(R_0)$ of index $d\ge h$
containing every cross-ratio of the survivors. In the constant
case just take $R_0=X^h$. Otherwise take a generator of the
field itself, of degree below $7.07h$.

### Shortening with uncancelled poles

Let $A$ be the selected sites, trimming the final class if
needed so that $|A|\le29h$. Interpolate the shared predictions
there by a polynomial $g$ of degree below $|A|$. Replace each
surviving message by the rational section
$$
 G_i=(F_i-g)/Z_A,\qquad E=32h-1-|A|.
$$
This affine change preserves both kinds of ratios. At infinity
each section grows at most as $X^E$, and at finite points it has
only simple poles, numbering $r_i\le h/200$.

Here are the precise modifications to the [subset count](list-projective-descent.md).
Suppose the pole of the normalizing transformation does not
descend. Keep the output frame at infinity with $E$ instead
of $D$. At each finite pole multiply the corresponding output
column $(G_i,1)$ by a uniformizer to make it primitive. The
sum of the determinant orders for sections $i,j$ is now
$E+r_i+r_j$, by summing the orders of $G_i-G_j$. Thus
$$
 q_i=(E-C+2W_i+2r_i)/d,\qquad 2I_{ij}=q_i+q_j .
$$
The ordered-pair calculation for the matrix gives $C\ge E$ in
every choice of frames, as it uses only the output scaling at
infinity. Balancing, the test multiplicities and their excess
bound are unchanged with $u=E/d$. Writing $N$ for the number of
survivors, the total of the levels in Section 4 of that argument
has the extra term $2\sum_i r_i/d\le N/100$. Consequently
$$
 \sum_i(1+k_i-q_i)\ge0.99N .
$$
The mean level is at most $u+0.01$. If one is $-x<0$ then
$(N-2)x\le N(u+0.01)$, so $x\le4$ in either population case.

The zero-level count uses the original physical messages and
the original received word. Pairwise distinct reductions of
the input columns at every place are independent of the output
frames. Compose the matrix with the affine transformation back
to $F_i$ and take its primitive representative at each site.
The same rank-one or invertible alternatives apply, giving
the original cap of 127. Subset charging and parity therefore
give $0.99N\le9159$ or $0.99N\le4966$ respectively, contradicting
both population lower bounds. The ordinary ratios of differences
of the survivors thus belong to $K(R_0)$.

Any six survivors agree on at least $(28.5-6/200)h$ sites.
After exact shortening their affine dimension is at most
$1+\lfloor3.53h/d\rfloor\le4$. Hence the whole surviving family
has affine dimension at most four, since a larger dimension is
witnessed by six members.

### Two small witnesses suffice to return to the whole list

Take just 17 survivors. Ignore their exceptional sites, and
impose every equation from $T_y T_x^{-1}$ on the rest of each
class on the affine span of these 17. They satisfy all the
equations, and $17>2^4$. Thus Section 3 gives one nonzero
direction polynomial $H$. Outside its zeros and the exceptions
of the 17, **the transformations between sites themselves** are
affine. The evaluations of the 17 are also nonconstant there.

If the original affine dimension were at least 46, take 47
affinely independent original messages. Discard their exceptions
as well. The total retained mass is at least
$$
 256-0.1-32-(17+47)/200>223.
$$
On these sites the 47 messages obey the affine transformations,
so the sixth power of their difference space has dimension at
most 269. But any polynomial space of dimension 46 has sixth
power of dimension at least $6(46-1)+1=271$. Choose a basis of
distinct degrees and use the increasing sums of six degrees.
This is a contradiction.

It now suffices to discard the exceptions of one affine basis of
the full list, of size at most 46, in addition to those of the
17. The affine relations on this basis extend by linearity to
everyone, including messages with errors there. The nonconstant
rows are guaranteed by the 17. Section 4 applies verbatim.

## 6. Three extra messages can destroy the pattern

At $34h-1$ hits, there is a list larger than the sponsor budget
for **every** eligible prime such that all physical rows are
inequivalent under fractional linear transformations and the
cross-ratios generate $K(X)$. This does not assert that such lists
exist at $34h$ hits.

Write $Y=X^h$. Reserve ten of the 256 labels, choosing a polynomial
$H$ of degree $h-1$ with that many distinct grid roots on the
first reserved fibre. On the 246 available labels prescribe
$W=H(Y^{32}+c/Y)$. Use zero at the roots of $H$. Take all
33-subsets $T$ of the available labels with $L_T(0)=c$, where
$L_T$ is the monic vanisher in $Y$. For a maximizing $c$ this
gives
$$
 \binom{246}{33}/256>1.1116\cdot 2^{128}
$$
as a lower bound by averaging in $\mu_{256}$. The distinct messages
$$
 F_T=H\left(Y^{32}+\frac{c-L_T(Y)}{Y}\right)
$$
have degree below $32h$ and at least $34h-1$ hits. Call these
messages the core.

At each site outside the roots of $H$ at least three different
core predictions occur. Fix 31 available labels $I$ avoiding the
label of the site, then vary the remaining pair of prescribed
product. The involution pairing by that product has at least
127 two-element orbits on the full group. At most 41 are ruled
out by the unavailable labels and $I$. The different sums give
distinct quadratic factors with equal constant term, hence
distinct values at every nonzero label off $I$.

For each of three new messages choose a disjoint set of $31h-1$
sites among the available fibres and independently choose a
uniform random polynomial of degree below $32h$ interpolating
$W$ on its assigned sites. Divide the nine unused reserved
fibres into three groups of three. Set the received word on
each group to the corresponding new polynomial. Fill remaining
unset sites arbitrarily. Each new message has at least $34h-1$
hits.

At any two distinct sites outside the roots of $H$, the core
determines at most one possible fractional linear equivalence.
At least one new message is unconstrained at both sites, and
has independent uniform evaluations there by interpolation.
Thus the equivalence survives with probability at most $1/p$.
Between a root and a nonroot it is impossible. At two roots
the three outsiders give independent pairs of evaluations,
while the common core value is zero at both sites. With
probability at least $1-6/p$ the first two outsiders and zero
are distinct at both sites, determining the transformation.
The third outsider respects it with probability at most $1/p$.

We can also require generation of the entire rational field.
Take three core messages with the same 31 labels $I$. Their
differences are constant multiples of $H L_I(Y)$. A fourth
outside their affine line exists by the variable-site line
bound, and gives a nonconstant cross-ratio $R_1$ with the
three. There are at most $2(32h-1)$ images of $X$ under the
embeddings fixing $K(R_1)$. For each image $X'\ne X$, agreement
of the normalized first outsider at $X,X'$ gives a nonzero
polynomial equation of degree at most two in its free coefficients
after clearing denominators. Indeed over the algebraic closure
of $K(X)$ the two values can be varied independently using the
vanisher of the assigned sites and its product by $X$.
The equation is therefore nontrivial and has probability at
most $2/p$ by the polynomial zero bound on the coefficient grid.
The probability of new messages coinciding with a core member
or one another is at most $3(\binom{246}{33}+3)p^{-h-1}$ by
their number of free coefficients.

The sum of all failure probabilities is less than one. The
extension is separable, so excluding every nonidentity image
proves field generation. Thus a construction with an enormous
structured core can have no detectable symmetry of the whole
list by either test. An inverse theorem that also works one
hit below the threshold must allow discarding messages.

## Verification boundary

The [integer and rational replay](../../../scripts/probes/probe_list_mobius_rows.py)
checks the population bounds and collision comparisons.
The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/ListMobiusRows.lean)
addresses the backwards bound, symmetry cases, collision inequalities
and quadratic leading term. The geometric argument is written.
This is an inverse theorem for a specified repetition pattern of
rows. The unrestricted challenge also allows lists without this
pattern and arbitrary words on the resulting parameter lines.
