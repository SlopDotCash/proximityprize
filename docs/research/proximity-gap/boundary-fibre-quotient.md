# The boundary parameter is cyclic or dihedral

Let $n=2^{30}$, $h=2^{22}$ and work in characteristic zero or
$p>100n^2$, over algebraically closed constants. Write $\mu_n$ for
the grid after scaling. Suppose a rational function $t$ of degree $h$
has at least 152 distinct complete simple fibres in $\mu_n$.

**Theorem.** Up to a fractional linear change of target, the function is
$$
           x^h\qquad\text{or}\qquad
           x^{h/2}+\lambda x^{-h/2},\quad\lambda\in\mu_{512}.
$$
This removes the residual quadratic case of the
[Schwarzian test](schwarzian-fibres.md). The theorem applies in
particular at the top remaining height of the half-rate BLS list
predecessor with combined affine dimension 134. The subproblem at
this height is now on a subset of a 256-point cyclic grid or a
255- or 256-point trace grid. No assumption about the received word
or its interpolant enters the classification.

## 1. A small Stepanov estimate

On a smooth projective curve of genus zero or one let $X,Y$ be
nonconstant functions of degree at most $d$. Assume that at some
point $Y$ vanishes and $X$ takes a finite nonzero value, with $X$
unramified there. For fixed nonzero constants $\alpha,\beta$ we
count points with
$$
                        X^N=\alpha,\qquad Y^N=\beta .
$$
Here are three bounds, with the parameters used in the proof.

| $d$ | $N$ | $I$ | $J$ | $K$ | $L$ | Variables | Conditions at most | Degree at most | Points at most |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1|512|102|4|8|29|4590|4582|6245|215|
|1|1024|146|6|12|53|13286|13250|18577|350|
|2|1024|113|8|14|40|15255|15240|45280|1132|

Take an auxiliary linear combination of
$$
          X^i(X^N)^j(Y^N)^k,\qquad 0\le i<I,\quad
                  0\le j\le J,\quad 0\le k\le K .
$$
These functions are independent. From a hypothetical relation remove
the least common power of $Y^N$. At the specified zero of $Y$ the
remaining $k=0$ polynomial in $X$ would have order at least $N$.
Its at most $I(J+1)\le N$ distinct exponents are distinct modulo the
characteristic when positive. Successive Euler derivatives at the
nonzero value of $X$ give an invertible Vandermonde matrix. The
unramified condition ensures this tests the correct order.

Choose a regular vector field $\partial$ nonzero at all the points
being counted. On a projective line conjugate a translation field
to avoid these finitely many points. In genus one a nonzero regular
differential has no zeros, so use its dual. For each pair $j,k$ let
$A_{jk}$ be the polynomial of degree below $I$ in $X$. In the
$l$-th derivative of the auxiliary function the coefficient of
$X^{Nj}Y^{Nk}$ is obtained from $A_{jk}$ by applying
$$
              \partial + Nj\,\partial X/X+Nk\,\partial Y/Y
$$
$l$ times. Its poles are bounded by $(I-1)(X)_\infty+lS$, where
$S$ is the reduced union of zeros and poles of $X,Y$. Indeed a
regular derivation raises any pole order by at most one and the
logarithmic derivatives have at most simple poles on $S$.
We have $\deg S\le4d$.

For $0\le l<L$ impose the identity that the sum of those coefficients
weighted by $\alpha^j\beta^k$ is zero. Functions with a pole allowance
of degree $D$ span at most $D+1$ dimensions, by evaluation at $D+1$
ordinary points. Thus at most
$$
 L(d(I-1)+1)+2dL(L-1)< I(J+1)(K+1)
$$
conditions suffice in each row. Take a nonzero solution. The resulting
function has a zero of order at least $L$ at every counted point
because $\partial$ is nonzero there and $L$ is below the characteristic
when positive. Its pole degree is at most $d(I-1+N(J+K))$, giving
the table.

In particular a fractional linear transformation carrying more than
215 points between two cosets of order 512, or more than 350 between
two cosets of order 1024, is a scaling or a scaled reciprocal. Indeed
unless it is of those forms, either it or its reciprocal has a zero
at a finite nonzero argument. Apply the first or second row to the
argument and this new target.

## 2. Interchanging two traces

For $N=1024$ let $S$ be the set of interior trace values $X+1/X$
for $X^N=\epsilon$ with $\epsilon=1$ or $-1$. Interior means that
the two preimages are distinct. Suppose a nonidentity involution $M$
of the projective line exchanges at least 142 disjoint pairs in $S$.
We claim that it lifts to a scaling or scaled reciprocal on the
$X$-line preserving $X^N=\epsilon$.

Consider the correspondence
$$
                       Y+1/Y=M(X+1/X).                        \tag{2}
$$
If it is reducible, the quadratic in $Y$ over $k(X)$ has a rational
root $Y(X)$, necessarily of degree one by composition. For each
of at least $2\cdot142$ trace arguments both $X$-values give
$Y^N=\epsilon$ because both target lifts do. The degree-one estimate
in Section 1 applies and gives the claim. As the lifts preserve the
trace coset at one point, a scaling or scaled reciprocal of this kind
preserves it everywhere.

Suppose instead the correspondence is irreducible. Its normalization
has genus at most one: it is a double cover of the $X$-line ramified
only over the at most four preimages of $2,-2$ under $M(X+1/X)$.
This follows by adjoining the square root of $M(X+1/X)^2-4$,
whose poles have even order. Both coordinate functions have degree two.
Every one of the $2\cdot142$ arguments gives four distinct points
on the smooth part since neither trace is a branch value. We get at
least **1136** points.

If $M$ has finite pole, a zero of $Y$ lies above a finite nonzero
$X$ with $X+1/X$ equal to that pole. Such a point is unramified over
$X$: the equation near $Y=0$ reads $Y/(1+Y^2)=1/M(X+1/X)$
and the left derivative is one. This works also at a double zero
of the right side. The third row in the table gives at most 1132
points, a contradiction.

For affine $M$ write $M(s)=b-s$, since the involution is nontrivial.
The case $b=0$ admits the lift $Y=-X$. For $b\ne0$ use the functions
$$
                  V=Y/X,\qquad W=XY,\qquad
                  (X+Y)(XY+1)=bXY.                           \tag{3}
$$
There are four boundary points, for the four combinations of $0$
and $\infty$ of $X,Y$. At each, the two local coordinates (using
reciprocals as needed) have simple zeros. This follows from the
linear part of $X+Y+X^{-1}+Y^{-1}=b$ after clearing the two
local denominators. Consequently $V,W$ have degree two each.
At $(0,0)$ the function $W$ vanishes, $V=-1$ and
$(V+1)(W+1)=bY$ shows that $V$ is unramified. All 1136 or more
points satisfy $V^N=W^N=1$. Again the third row is impossible.
The count is on the original normalization, so no injectivity of
the new pair is needed. This proves the claim.

## 3. Remove the residual quadratic

Let $H$ be the group of rotations and reflections of $\mu_n$
preserving $t$. By [the fourth-order argument](schwarzian-fibres.md)
the quotient degree $h/|H|$ is one or two. Indeed $n/h=256$ and
$7\cdot152>4\cdot256+32$, and this quotient is a power of two.

The rotations form $\mu_m$ for some $m\mid n$. If there are no
reflections the quotient map is $X=x^m$. If there is a reflection
$x\mapsto\gamma/x$, it is
$$
                  x^m+\gamma^m/x^m .
$$
In both cases the displayed invariant map has degree $|H|$ and
generates the fixed field by the degree formula. Thus $t$ is a
rational function of that map of degree $h/|H|$.

If the latter degree is two, the nontrivial automorphism of the
separable quadratic extension defines a projective involution on
the quotient. Each full simple fibre gives a disjoint exchanged pair
of quotient points. All their lifts to the original grid are present.

* In the rotation case $m=2^{21}$ and the quotient grid is $\mu_{512}$.
  More than 215 points are carried between grid points, so the
  involution is a scaling or scaled reciprocal preserving this grid.
* In the reflection case $m=2^{20}$. Choose $\eta^2=\gamma^m$ and take
  $X=x^m/\eta$. After scaling the quotient by $\eta^{-1}$ it reads
  $X+1/X$, with $X^{1024}=\epsilon=\eta^{-1024}\in\{1,-1\}$.
  Simplicity makes the exchanged pairs interior trace points.
  Section 2 lifts the involution to a scaling or scaled reciprocal
  preserving this coset.

In either case pass back to $x^m$. The lifted transformation there is
$y\mapsto c y$ or $c/y$ with $c\in\mu_{n/m}$. An $m$-th root of
$c$ lies in $\mu_n$, so this action lifts to a rotation or reflection
on the original grid. It preserves $t$ but acts nontrivially on the
$H$-quotient, contradicting the definition of $H$. Thus $h=|H|$.
The two displayed maps in the theorem follow. In the reflection
case $\lambda=\gamma^{h/2}\in\mu_{512}$. In a normalized trace
coordinate the image of complete simple fibres has size 255 or
256, according as the trace coset of order 512 contains the two
fixed points of inversion or neither.

## Verification and scope

[BoundaryFibreQuotient.lean](../../../ArkLib/Research/ProximityGap/Frontier/BoundaryFibreQuotient.lean)
checks the three integer certificates, the contradiction with the
lifted counts and the affine identities. The curve estimates and
application to maps are written. [The verifier](../../../scripts/probes/probe_boundary_fibre_quotient.py)
replays the estimates and tests both trace cosets over the prime
998244353. Its affine count uses every sum of two distinct interior
traces. It also tests six finite poles, including the branch values.
The finite-field controls are separate from the uniform proof.

~~~sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/BoundaryFibreQuotient.lean
python3 -B scripts/probes/probe_boundary_fibre_quotient.py
~~~

The classification leaves the actual list counts on these two types
of quotient grids, the smaller heights and the larger dimension sums
open.
