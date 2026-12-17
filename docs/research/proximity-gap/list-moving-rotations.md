# Rotating a family of moving targets

Consider the [arbitrary block problem](list-block-pencils.md) at
$h=2^{22}$, $n=256h$, $m=h+1$, $g=h-33$. Each message hits all
$g$ common sites and every point of 33 blocks of size $m$, for
exactly $34h$ required hits. It may have further hits anywhere.
Write $S_i$ for the blocks and $P_i$ for their monic vanishers.
Scale the evaluation coset to $\mu_n$. We allow any positive width
by the scalar projection of the block theorem.

One extra degree beyond the exact case lets the parameter values
of the blocks vary with the physical site. Might the variation
just be a change of coordinates? There is a way to test this, by
rotating the physical grid. A relation from one rotation seems
weak because the degrees could grow under iteration. Three copies
of the configuration cannot fit on the grid while staying far
apart. This obstruction keeps the degrees bounded for **all**
powers of the rotation. We can then count the possible translates
of any one target.

## Result

Suppose the population reaches the minimum budget $B$ of the block
theorem. Then among the at most 254 blocks there are **118** with
the following properties.

1. There is a single rational map $R$ of degree $h+1$ or $h+2$
   and distinct rational functions $r_i$ of degrees at most 253
   such that $R(x)=r_i(x)$ on at least $m-253$ sites of each $S_i$.
   Three targets are the constants $0,\infty,-1$ and at least
   eleven targets must be nonconstant.
2. For any rotation $x\mapsto\gamma x$ of order at least $2^{16}$
   and any three distinct source labels and three distinct
   destination labels among the 118,
   $$
   \sum_{\nu=1}^3 |\gamma S_{i_\nu}\cap S_{j_\nu}|
     \le 2(h+2)+12\cdot253 .
   $$
   The two triples may overlap, including the case of testing
   three blocks against themselves.

This is a necessary condition for overflow. The result does not rule
out blocks whose rotated intersections are diffuse.

## 1. Why the map has degree strictly above the dyadic scale

Use Section 6 of the [block proof](list-block-pencils.md#6-what-persists-with-misses-and-extra-degree)
with $s=1,r=0$. We can insist that the line found there contains
a triple from an actual exchange. Indeed, for each original line
keep only the labels in triples supplied by the deletion graphs
on that line. Treat every pair no longer covered as its own
two-point line. Each pair is still on exactly one line, and every
two neighbors of a given vertex still lie together with the gained
label on a retained line. These are the only properties of the
lines used by the reciprocal and variance proof. Thus we get 118
genuine labels on an original quotient line containing such a triple.
Choose the 118 to include that triple.

Homogenize the associated relation as
$$
 L_aP_a+L_bP_b+L_cP_c=0
$$
with the $L_i$ nonzero linear forms, including the homogenizations
of constants. Write $G$ for the common divisor of the three terms,
taken maximal. At each zero of $G$ at least two of the $P_i$ are
units. Thus $2\deg G\le3$. Set
$$
 R=\frac{L_a P_a/G}{L_b P_b/G}.
$$
Its displayed terms are coprime by the relation, giving degree
$d=m+1-\deg G\in\{h+1,h+2\}$.

Use homogeneous minors for
$\Delta P_i=A_iP_a+B_iP_b$ relative to the two anchors,
of common degree at most 252. On $S_i$ the target is
$$
 r_i=-\frac{B_i L_a}{A_i L_b}.
$$
Take the values $0,\infty$ at the anchors. The triple relation
in the quotient gives $r_c=-1$, and distinctness follows from
pairwise independence of the quotient points. The cross product
of the unreduced target with the reduced pair for $R$ vanishes
where $P_i$ does, since multiplication by $G$ gives
$L_a L_b\Delta P_i$. More explicitly, if $G$ vanishes at a
nonanchor site of $S_i$, then both $L_a$ and $L_b$ vanish there
because $P_a,P_b$ are nonzero. Thus $L_aL_b/G$ is regular there.
For anchors the reduction could remove an anchor root, costing at
most one site. For other labels removal of the common factors
of the target pair costs at most 253 sites. Fix supports
$T_i\subseteq S_i$ of exactly $w=m-253$ matching sites.

### Constant targets have a collision cost

If $q$ targets are constant, the grid has at least $qw(w-2)$
ordered collisions outside the rotation and reflection group
fixing $R$. Indeed that group has dyadic order dividing $d$,
hence order at most two. By the [Wronskian bound](list-fibre-clocks.md#1-collisions-outside-the-symmetry-group),
$$
 qw(w-2)\le (512/7)h(h+2)+34(h+2)^2.
$$
The right side divided by $w(w-2)$ is below $107.156$, so $q\le107$.
In particular no change of coordinates can put all 118 targets
in the constant projective line, since three are already constant.

## 2. A rotation acts by fractional linear transformations

Use $D=253$. The height of a fractional linear transformation over
$K(X)$ is the maximum degree of the entries of a polynomial matrix
representative after cancelling their common factor. Inversion
preserves height and composition is subadditive. Heights of points
of the projective line are defined the same way on coordinate pairs.

There is a unique projective transformation $M_1(X)$ carrying
$r_{i_\nu}(X)$ to $r_{j_\nu}(\gamma X)$ for the three pairs in
the test. Its height is at most $6D$. Indeed, normalize each triple
to $0,\infty,1$ using the two linear determinants with the first
two points, scaled by their values on the third. Each such matrix
has degree at most $3D$.

If the asserted inequality on the intersections fails, discarding
at most $6D$ sites leaves more than $2d+6D$ comparisons of
$R(\gamma X)$ with $M_1(X)R(X)$. Their cross product vanishes,
even if the specializing matrix kills the point. The polynomial
degree bound gives the identity
$$
 R(\gamma X)=M_1(X)R(X)
$$
over the function field. Iterate by defining $M_0=1$ and
$M_{t+1}(X)=M_1(\gamma^t X)M_t(X)$, with the analogous inverse
rule for negative integers. Then
$$
 M_{a+b}(X)=M_b(\gamma^a X) M_a(X),\qquad
 R(\gamma^t X)=M_t(X)R(X).
$$
The heights $H(t)$ of these transformations are subadditive,
$H(-t)=H(t)$, and $H(1)\le6D$.

## 3. Three translates force bounded height

Call $t$ good if $H(t)\le6D$. If $a,b$ are both bad with
$H(a),H(b)\le12D$, we claim that $a+b$ is good.

For a bad $t$ at most two pairs of labels can satisfy
$M_t(X)r_i(X)=r_j(\gamma^t X)$ identically. Three would specify
the transformation and imply goodness. For any other pair,
$$
 |\gamma^t T_i\cap T_j|\le H(t)+2D
$$
by taking the cross product in this equation. For the exceptional
pairs use $w$. If $a+b$ were bad too, apply this observation to
the three translates at $0,a,a+b$ of the union of the $T_i$.
Their separation heights are at most $12D,12D,24D$. By
inclusion-exclusion,
$$
 n\ge3\cdot118 w-6w-(14+14+26)D\cdot118^2>n,
$$
a contradiction.

It follows by induction that $H(t)\le12D$ for all $t$. For $t>1$
split it into its floor and ceiling halves. Two good halves use
subadditivity. Two bad halves give a good sum by the claim.
In the mixed case doubling the bad half gives a good integer
adjacent to $t$. Adding or subtracting one proves the required
bound.

## 4. From bounded height to a finite orbit

The operation $\Phi(r)(X)=M_1(X)^{-1}r(\gamma X)$ has powers
$\Phi^t(r)(X)=M_t(X)^{-1}r(\gamma^t X)$. It has order dividing
the order $e$ of $\gamma$. In fact $M_e$ fixes $R$ and has height
at most $12D<d$. A matrix of height below $d$ fixing a point
$U/V$ of degree $d$ must be scalar. In the equation
$cU^2+(d'-a)UV-bV^2=0$ one has $V\mid c$ and $U\mid b$ for a
coprime homogeneous pair of degree $d$, after homogenizing the
matrix entries to a common degree. Thus $c=b=0$ and $d'=a$.

Each distinct target in the union of the orbits of the $r_i$ can
be represented by a pair $(t,i)$ and given support $\gamma^{-t}T_i$.
Two distinct targets have supports intersecting in at most $14D$
sites by the cross product for their relative transformation,
whose height is at most $12D$. This comparison is made on the
original two supports, so no new loss from cancellation is needed.
If the orbit union has size $k$, Cauchy on the point multiplicities
gives
$$
 (kw)^2\le n[kw+k(k-1)14D],\qquad k\le326.
$$
Every cycle has length a power of two, and therefore divides 256.
In particular $\Phi^{256}$ fixes the three constant targets, so
$M_{256}$ is the identity. Now each $r_i$ is invariant under
$X\mapsto\gamma^{256}X$, a rotation of order at least 256.
A nonconstant $r_i$ of degree at most 253 cannot have this
symmetry, since a generic fibre contains the whole rotation orbit.
This contradicts Section 1 and proves the test.

## 5. Interpolating the overlap matrix

The three-pair test misses the case of many moderately concentrated
rows. Use the 118 selected labels and let
$$
 w_{ij}=|\gamma S_i\cap S_j|,\qquad
 \mathcal E=\frac{\sum_{ij} w_{ij}^2}{118m^2}.
$$
Keep the order assumption on $\gamma$.

**Theorem.** The largest 103 entries sum to at most $219511098$,
so $\mathcal E<0.50812$. If the largest 50 entries sum to more
than $75750508$, in particular if $\mathcal E>0.36121$, then
the entries above $9614$ form a bipartite graph of maximum
degree two. Whenever a row or column has two such entries, their
sum is at least $m-9869$.

For the energy implications, divide the entries by $m$ and sort
them decreasingly as $z_i$. They lie in $[0,1]$ with sum at most
118, so $\sum z_i^2\le\sum_{i\le118}z_i$ by filling the largest
entries first in the dot product against $z$. The average of
the largest 118 is at most that of any shorter prefix.

### An interpolation bound

Select $q=(l+1)(s+1)-1$ entries. Over $K(X)$ find a nonzero
bihomogeneous polynomial $F(X,Y,Z)$ of bidegree $(l,s)$ in
projective pairs $Y,Z$ vanishing at all selected
$(r_i(X),r_j(\gamma X))$. Its coefficients can be taken polynomial
of degree at most $H=q(l+s)D$ in $X$. Indeed use a maximal system
of independent equations and the signed minors on one more
column than its rank, including an invertible minor.
The intersection sites of the selected pairs are disjoint.
At most $2qD$ of them need to be discarded to restrict to $T_i$
and $T_j$. Consequently
$$
 \sum_{\text{selected}}w_{ij}>(l+s)d+H+2qD
 \quad\Longrightarrow\quad F(X,R(X),R(\gamma X))=0. \tag{1}
$$
Work with an irreducible vanishing factor over $K(X)$, clearing
denominators and removing content. Its coefficient height is at
most $H$ since degrees in $X$ add in the polynomial factorization.
If $H<d$, both projective degrees are positive. A pure factor
vanishing at one of the two maps would have to contain its
linear equation, already of height $d$.

We will use two elementary resultant facts. A homogeneous
polynomial in a projective pair with polynomial coefficients
of degrees below $d$ cannot vanish on $R$ unless zero, by the
same primitive linear factor argument. Also, if the vanishing
factor has bidegree $(a,1)$ and height $e$, it expresses
$R(\gamma X)$ as the ratio of two forms in $R$ of degree $a$.
After homogenizing in $X$ to degree $e$, substitution gives
a pair of degree $ad+e$. Their common divisor has degree at
most $2ae$. Indeed the two binary forms defining the ratio are
coprime over $K(X)$ by irreducibility. Their Sylvester determinant
is nonzero and homogeneous of degree $2ae$ in the base coordinates.
The adjugate expresses the determinant times either pure monomial
of degree $2a-1$ in the binary coordinates as a combination of
the forms. After substitution those pure monomials are coprime.
Thus the common divisor divides the determinant, including at
infinity. It follows that
$$
 d\ge ad-(2a-1)e .
$$
If $3H<d$ this forces $a=1$. The argument works with the two
variables interchanged too.

### The first threshold

Use $(l,s,q,H)=(51,1,103,1355068)$. A sum above the first threshold
forces (1), hence a fractional linear relation by $3H<d$.
Each entry exceeding $H+4D$ gives an identical match of the targets
by this transformation. Indeed the relation on the two maps holds
at the $w_{ij}-2D$ or more retained comparison sites, while
the target cross product has degree at most $H+2D$.
At least three selected entries have to exceed this cutoff, since
even two entries of size $m$ with 101 at the cutoff would not
suffice. The associated source and destination targets are each
distinct by invertibility. So the matrix height falls to $6D$ by
the normalization of triples. Sections 3 and 4 give a contradiction.

### The second threshold

Take $(l,s,q,H)=(16,2,50,227700)$ in both orientations on the
same 50 entries. For a sum above the second threshold, the two
irreducible vanishing factors must be associates. Otherwise
eliminate $Z$ from the two factors by their homogeneous resultant.
It is nonzero by coprimality and has coefficient height at most
$18H<d$ in $X$, yet vanishes on $Y=R(X)$. This is impossible.
Thus the common factor has bidegree at most $(2,2)$. Either
degree one would force a fractional linear transformation as above
with at least three identical matches, again impossible.

For the remaining bidegree $(2,2)$, each entry exceeding $H+6D$
gives an identical target pair on this correspondence. There are
at least 17 such entries, by the selected sum. No source or
destination can appear more than twice, since an entire projective
fibre would be a factor. Thus there are at least nine distinct
sources. Any other form of the same bidegree passing through
these pairs is proportional to this one. Otherwise the resultant
in the source coordinates would have degree at most eight and at
least nine distinct roots. The kernel of the target equations
therefore has dimension one, so eight independent rows recover
the correspondence with height at most $8\cdot4D=32D$.
Now **every** entry exceeding $38D=9614$ gives an identical
match, which proves the maximum degree claim.

If there are two such destinations for a source, insert its target
in the first slot. The resulting quadratic is a nonzero multiple
of the product of the two target factors in the second slot.
Writing each factor with coprime polynomial coefficients makes
their product primitive. Hence the multiple is polynomial of
degree at most $34D$. Except at its zeros, all $w$ retained source
sites must map to one of the two targets. A given target can be
hit outside its own block at most $d+D-w$ times, by cross
multiplication and the $w$ known sites. We obtain the lower bound
$w-34D-2(d+D-w)\ge m-9869$. The same reasoning works backwards
for columns. This proves the second threshold.

The quadratic case has a natural model. For $u=X^{h/2}$ the value
$u+c/u$ does not determine which sheet $u$ is in use. Rotation
can split each complete fibre between two other fibres. This
explains why the degree-two conclusion is of interest even though
padding these particular fibres is already excluded by the block
theorem.

## 6. Why substantial intersections are close to half a block

Assume the second threshold in Section 5, so that the correspondence
has bidegree $(2,2)$ and height $e\le32D$. There is a stronger
conclusion, including for rows with just one substantial entry.
With at most **one** exceptional entry in the entire matrix,
$$
 w_{ij}\le9614
 \quad\text{or}\quad
 0.451m<w_{ij}<0.546m .
$$
If an exceptional entry occurs, it is at least $m-9362$.

Fix an entry above 9614. Its pair of rational targets is on the
correspondence over $K(X)$. Use independent changes of coordinates
of height at most $D$ taking the targets to $y=z=0$. For each,
use as numerator the determinant with the target and as denominator
a constant form nonvanishing on the corresponding map on the grid
and at the generic target. Such a choice is possible over the
infinite field $K$. The transformed equation $F(X,y,z)$ has
coefficient degrees at most $E=36D$ after clearing denominators,
and $F(X,0,0)=0$ identically. At grid points $y,z$ evaluated on
the maps are regular. They vanish on the respective supports.
The height of each transformed map is at most $d+D$.

We will construct auxiliary polynomials $G(X,y,z)$ of bidegrees
bounded by $(a,1)$ and coefficient degrees bounded by $L$. They
cannot vanish identically after evaluation on the maps whenever
$$
 2C+e<d,\qquad C=L+(a+1)D .
$$
Indeed changing back to the original coordinates gives height at
most $C$. Its degree in the second variable is too low for the
irreducible correspondence to divide it. Their resultant in that
variable has height at most $2C+e$, and cannot vanish on the first
map. Consequently the total multiplicity of zeros on the grid
is at most $(a+1)d+C$, by clearing the nonvanishing denominators
at the grid sites.

### Coverage of the other target

Take $a=9$, $k=19$, $L=\binom{k+1}{2}E$. Seek a nonzero $G$ with
$$
 z^kG=FQ\pmod {y^k}.
$$
In $Q$ let the coefficient of $y^i$ for $0\le i<k$ use the powers
$z^{k-1-i},\ldots,z^{k-1}$, each with coefficient degree in $X$ at
most $L-E$. Since $F(X,0,0)=0$, the coefficient of $y^i$ in the
congruence uses only $z^{k-i},\ldots,z^{k+1}$. Thus there are at
most $(\binom{k+1}{2}+k)(L+1)$ scalar equations on
$20(L+1)+\binom{k+1}{2}(L-E+1)$ unknowns. There is one more
unknown than equations. A solution with $G=0$ has $Q=0$ since
$F(X,0,z)$ is not the zero polynomial, by irreducibility.

At every retained source site where $z$ is nonzero, the evaluated
$G$ now has a zero of multiplicity at least $k$. This follows from
the exact polynomial congruence and regularity there. The number
of zeros of $z$ outside the destination block is at most $d+D-w$.
We have $2C+e<d$ and obtain
$$
 w_{ij}\ge w-(d+D-w)-(10d+C)/19>0.451m .
$$
This part uses no smoothness.

### The upper bound and the exceptional pair

At a smooth target pair take $a=10$, $k=21$, $L=\binom k2 E$.
Now seek
$$
 G=FQ\pmod{(y,z)^k}
$$
with $Q$ of total degree at most $k-2$ in $y,z$, and coefficient
degrees at most $L-E$. The difference between the number of
unknowns and the number of equations is at least
$(22-k)(L+1)-\binom k2 E=1$. A solution with $G=0$ has $Q=0$
because the lowest total degree of $F$ in $y,z$ is one at a
smooth point. Thus a nonzero $G$ exists, and again $2C+e<d$.
Each simultaneous retained hit contributes at least $k$ to its
zero count, giving
$$
 w_{ij}\le 2D+(11d+C)/21<0.546m .
$$

At a singular pair the last injectivity argument need not hold.
Instead the specialized quadratic on the destination has a double
root at the corresponding target. Using the argument for two
destinations in Section 5 with this one repeated destination gives
$w_{ij}\ge w-34D-(d+D-w)\ge m-9362$.

There cannot be two singular rational target pairs. They cannot
share a coordinate because their restricted quadratic would have
two distinct double roots. Send the two pairs to $(0,0)$ and
$(\infty,\infty)$ in the two projective lines. Singularity at both
leaves only the terms of total degree exactly two in the affine
chart. The transformed pair of actual maps is a nontrivial finite
zero over $K(X)$, since the original maps have degree above the
target heights. A binary quadratic with such a zero factors over
$K(X)$, contrary to irreducibility. This accounts for the single
possible exception.

## Verification

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/ListMovingRotations.lean)
checks the induction on iterates, the packing contradiction, the
orbit cardinality bound and the dyadic period calculation. The
geometric and field arguments are written. The [arithmetic replay](../../../scripts/probes/probe_list_block_pencils.py)
also checks the collision, packing and orbit and interpolation bounds with exact
integers and fractions.
