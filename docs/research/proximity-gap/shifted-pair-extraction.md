# A six-column test recovers the puncture of an over-budget pair

At the first prime $p=2^{30}(2^{128}+192)+1$, take $n=4h=2^{30}$,
$k=2h$, $e=h+1$ and $B=n$. For **any given pair** of received words
on an injective grid, at any common positive finite width, more than $n$
bad scalars force all of the following.

* The [shifted space](shifted-pair-rank.md) has dimension
  $D(s)=k+2s+3$ for $1\le s\le h-2$. The last dimension is
  **1,073,741,823**, of codimension exactly one. At $s=h-1$ the
  space is full.
* Six columns modulo $C_{k+2}$ have **exactly one relation** up to scale.
  Its common linear factor identifies the puncture. The remaining two
  affine polynomials recover the direction of the four heads.
* The supplied pair can be tested for exceeding budget by one punctured
  scalar interpolation of value degree four and a count of distinct
  finite labels. No enumeration of the field or of puncture choices is
  required.

Here $C_d$ consists of polynomials of degree below $d$ evaluated on the
specified grid. The result restricts the possible received pairs. The
existence of a failing pair on the production subgroup remains open.

**Evidence.** The new reduction is written [P]. The
[Lean module](../../../ArkLib/Research/ProximityGap/Frontier/ShiftedPairRank.lean)
proves the kernel, quadratic relation and rank for the normalized scalar
support data [L]. The projection, extraction and decision procedure below
are outside that Lean statement. The [probe](../../../scripts/probes/shifted-pair-extraction.py)
checks recovery on small grids [C]. The shifted space is motivated by
[Frigo and shelat, §3](https://opencryptology.org/2026/2481.pdf).

## 1. The form forced by the four heads

For a scalar pair $(u,v)$ use the
[four-head cover](../../../ArkLib/Research/ProximityGap/Frontier/HalfSuccessorFourHeadCover.lean),
the [counting argument](half-rate-successor-multiplicity.md#counting-the-heads)
and the [punctured list reduction](first-prime-punctured-four-list.md).
For a choice of one bad decoding polynomial for each bad label, the four
heads cover the chosen polynomials. Each head consists of an intercept
and slope in $C_k$. Every head has at least $h-5$ labels. Outside one
uncovered site $a$, the received pair has the form
$$
   (A,B)+(S,T)y,\qquad
   \text{heads }(A,B)+(S,T)D_i,\quad 0\le i<4 .
$$
Here $S,T$ are coprime with maximum degree one and are consequently
linearly independent. The $D_i$ have degree at most $k-2$. Their error
sets $E_i$ against $y$ on the ordinary sites have size $h+1$ each, with
pairwise intersections of size at most one. At most one pair is
disjoint, by the three overlap patterns in the punctured list reduction.
Each $E_i$ contains at least $h-2$ sites in no other error set. Call
these sites private to $i$.

At $a$ the received pair must lie off the affine line of the heads.
Indeed any bad label carried by a head must agree somewhere outside
its joint core. At an ordinary site such a label solves $S(x)+zT(x)=0$,
so there is at most one across all heads. If the hole value were also on
the line, the same count would apply there and the budget would hold.

### Why all components have the same direction

For width greater than one, select $n+1$ distinct bad labels and one
vector decoding polynomial $f_z$ per label. Project every component
tuple to a scalar by the same linear functional. Choose it so that

1. every selected full agreement set is unchanged,
2. every selected witness stays nonjoint, and
3. any three selected polynomials affine in their label after projection
   were affine in their label before projection.

Such a functional exists over the stated prime. An unwanted new match
kills a nonzero vector. For nonjointness, interpolate the slope word on
$k$ matching sites. Its failure on one more site supplies a nonzero
vector, since a slope decoder would also give an intercept decoder.
For a nonaffine triple take a nonzero coefficient vector in its affine
interpolation discrepancy. These exclusions cost at most
$n(n+1)+(n+1)+(n+1)^3<p$ proper hyperplanes.

Complete the projection to a family over **all** its bad labels, keeping
the prescribed decoders. The scalar bound is $n+3$, so at most two
labels were added. Each scalar head still has at least $h-7$ selected
labels. Any two of them determine its vector head and the triple
condition puts every other selected label on that head. A site belongs
to its vector core exactly when it belongs to its projected core, since
agreement for two labels determines both entries and the selected full
agreement sets were preserved.

Fix a component of the vector heads, either an intercept or a slope,
and write its four polynomials as $K_i$. Whenever $E_i,E_j$ meet,
the two heads share $2h-2$ ordinary core sites. Thus $D_i-D_j$ has
exactly these roots and degree $2h-2$. The difference $K_i-K_j$ vanishes
there too, hence equals $L_{ij}(D_i-D_j)$ for some affine $L_{ij}$,
allowing zero. On a triangle of such edges, at private sites of $i$,
both $K_j=K_l$ and $D_j=D_l\ne D_i$. Thus $L_{ij}=L_{il}$ on more
than one site and therefore identically. The complete graph with at
most one edge removed is covered by triangles connected along edges.
All these affine factors coincide, and subtraction also gives the
missing edge.

For component row $j$ denote its intercept and slope factors by $S_j,T_j$.
At least $n-3$ selected labels need a fresh ordinary hit, since at most
four use the hole. These give distinct sites, each satisfying both
$S+zT=0$ and $S_j+zT_j=0$ there. Consequently $S_jT-ST_j$ is a
quadratic or lower polynomial with more than two roots. Coprimality
and the degree bound give $(S_j,T_j)=c_j(S,T)$ with $c_j$ constant.
The vector $c$ is nonzero since the projection recovers $(S,T)$.

Subtract a vector head and perform a constant invertible change of the
two received words sending $(S,T)$ to $(X,1)$. The new rows on ordinary
sites are
$$
  (u_j(x),v_j(x))=c_j(xw(x),w(x)),\qquad w=y-D_0.
$$
The support of $w$ is $E_0$ and at least one component satisfies
$u_j(a)\ne a v_j(a)$. The off-line component and a nonzero component
of $c$ may differ. Here and below $a$ denotes the evaluation coordinate
of the puncture.

## 2. Computing the rank and its unique quadratic relation

The operations just used preserve the shifted space. Shifts of the
subtracted $C_k$ rows lie in $C_{k+s}$. For $s\ge1$, subtracting
$xv_j$ from $u_j$ gives a nonzero multiple of the hole indicator
for some $j$. Modulo that indicator the shifted rows generate
$w,xw,\ldots,x^{s+1}w$, extended by zero at the hole. These have rank
$s+2$ for $s\le h-1$ by the $h+1$ nonzero values of $w$.
At $s\le h-2$ their sum with the hole indicator meets $C_{k+s}$
trivially, since it vanishes on the $3h-2\ge k+s$ ordinary zeros.
This proves the claimed dimension. At $s=h-1$ these shifts span the
whole error support. The code interpolates freely on its ordinary
complement, giving full rank.

For the scalar normalized pair, the Lean theorem **ker_shifted** gives
the entire kernel of $(r,P,Q)\mapsto r+Pu+Qv$ with
$\deg r<m=k+s$ and $\deg P,\deg Q\le s$ under the stated zero,
support and hole conditions. The kernel consists of
$$
     (0,(X-a)b,-X(X-a)b),\qquad \deg b<s-1.
$$
**rank_shifted** uses rank-nullity. **half_successor** instantiates
the last rank, and **quadratic_relation** identifies the multipliers
of any nonzero relation at $s=2$.

For a directly computable test on the original input, stack the six
columns
$$
  u,\ xu,\ x^2u,\ v,\ xv,\ x^2v
$$
modulo $C_{k+2}$ separately in each component. For example, subtract
the interpolant through any $k+2$ fixed sites and keep the remaining
coordinates. Use common multipliers $P,Q$ across the rows. In normalized
coordinates any row's code polynomial $Pu_j+Qv_j$ vanishes at the
$3h-2$ ordinary zeros and hence vanishes identically. A row with
$c_j\ne0$ forces $XP+Q=0$ on $h+1$ sites and therefore identically.
An off-line row then gives $P(a)=0$. The remaining degree allowance
is exactly one scalar. Undoing the basis change, the original relation
is proportional to
$$
       (P,Q)=(X-a)(T,-S).
$$
Thus rank five, a linear gcd on the grid, and independent affine
quotients are necessary. They determine $a$ and $(S,T)$ up to common
scaling without knowing any witness. All these ranks are in the
supplied field. Inferring a rank from a generic or small-characteristic
calculation would require separate specialization control, as illustrated
by [Kudo and Yokoyama, Theorem 3.1](https://opencryptology.org/2026/3151.pdf#page=9).
No Gröbner specialization claim is needed here.

## 3. Testing a supplied pair

Reject means that the pair has at most $n$ bad scalars. First reject
if the necessary six-column tests fail. Let $M$ be the invertible
constant matrix with $M(X,1)^{\mathsf t}=(S,T)^{\mathsf t}$. On applying
$M^{-1}$ to the original pair, interpolate $U_j-XV_j$ off the hole.
Require a polynomial of degree at most $k$ in every row. Write it as
$A_j-XB_j$ with both degrees below $k$, using the leading term for $B_j$.
Subtract $(A_j,B_j)$ also at the hole. Check the off-line condition in
at least one row. On ordinary sites the resulting pair is $(XY_j,Y_j)$.
Any two subtraction choices differ by $(XR_j,R_j)$ with $\deg R_j<k-1$
because their defining identities coincide on more than $k$ sites.

Modulo the punctured $C_{k-1}$, require the $Y_j$ to have rank one.
This follows from the common vector $c$ above and the fact that $w$
has $3h-2$ zeros but is nonzero. Pick any nonzero class with representative
$Y$. Compute $Y_j=b_jY+R_j$ with $\deg R_j<k-1$. It suffices to find
the four scalar polynomials $D_i$ of degree below $k-1$ agreeing with
$Y$ on at least $3h-2$ ordinary sites. Their vector versions are
$b_jD_i+R_j$. In fact any two candidate errors have intersection size
at most one, since distinct candidates differ on at least $2h+1$
sites. Five candidates would have total error-set union at least
$5(h+1)-10$ if all sets were full. For smaller sets use the four-set
profile on each four-subfamily, which forces every size to be $h+1$.
Thus five candidates are impossible at $h>4$.

### Recover all four without a field search

Find any nonzero $Q(X,Z)$ of $Z$-degree at most four and weighted degree
strictly below $3(3h-2)$ for weights $(1,2h-2)$, vanishing to order
three at every $(x,Y(x))$. There are $25h-10$ coefficients and at most
$6(4h-1)=24h-6$ Hasse constraints. Every candidate makes $Q(X,D_i)$
zero by root count with multiplicities. If there are four, the polynomial
has $Z$-degree four and dividing by its leading coefficient in $Z$ gives
the monic product of the four linear factors $Z-D_i$. Reject if either
test fails, including a nonpolynomial quotient.

With $d$ factors remaining, scan for an ordinary site where the monic
specialization equals $(Z-Y(x))^{d-1}(Z-t)$ with $t\ne Y(x)$. Compute
$t$ from the next-to-leading coefficient and check the equality. A
private site of a remaining head always works. At this simple root,
lift the Taylor expansion in $X-x$ through order $2h-2$. Each new
coefficient is the negative current residual coefficient divided by
$(t-Y(x))^{d-1}$. This uniquely determines the entire polynomial.
Check the error count and divide the factor out exactly. Reject if any
step fails. Repeat until four distinct factors have been verified.

### Count in the original scalar coordinate

Convert the vector heads back by adding the code translations and
applying $M$. At every site outside each head's joint core, let $(r,t)$
be the two vector discrepancies in the original basis. Record the finite
label $z$ if $r+zt=0$, using a nonzero component of $t$ and testing all
components. If $t=0$ there is no label. Deduplicate across sites and
heads. Each recorded label is bad since the joint core has $3h-2\ge k$
sites and the fresh site contradicts the unique core representatives.

Conversely, if there are more than $n$ bad labels, choose any one of
them among the $n+1$ selected in §1. The common quadratic relation fixes
the same hole and basis up to scale. The scalar list of four is unique,
and code translations and rescaling merely relabel its members. The
chosen witness therefore belongs to a recovered head. This proves that
the union decides whether the supplied pair exceeds budget, and gives
the exact count in the failing case. It gives no exact count guarantee
in a safe case. This is a polynomial-time reduction. A dense interpolation
matrix at production length would still be impractical.

A constant invertible basis change acts projectively on challenges.
A finite label can move to infinity. This is why the final count uses
the original coordinates. A position-dependent change does not preserve
this argument, since a single scalar can then correspond to different
labels at different sites. Compare the experiment in
[Chiesa et al., §6](https://opencryptology.org/2026/2863.pdf#page=29).

## 4. Checks and a limit of the small model

Run `python3 scripts/probes/shifted-pair-extraction.py`. The script
uses [the earlier probe](../../../scripts/probes/probe_shifted_pair_rank.py)
for independent row reduction and exhaustive interpolation on every
$k$-set. It implements scalar recovery on a fixed quartet and a stacked
six-column test. It is a reproducible check of the formulas, with
assertions for these fixtures.

On $\mu_{32}$ at $97,193,257,1153,65537,2013265921$, both named primes
and the BLS scalar prime, the normalized-support scalar dimensions for
$s=1,\ldots,7$ were $21,23,25,27,29,31,32$. At width two the sole
off-line row had no ordinary support and the ordinary row was on-line
at the hole. The stacked test recovered the same hole and direction.
The sweep assumes no quartet on those grids.

A different test uses 20 sites in $\mathbb F_{29}$ with $k=10$ and
$e=6$. The four explicit six-site locators in the script have the same
coefficients above degree one and their union has 19 sites. Add the
hole $3$. Write $W$ for the vanisher of the union and $L_i$ for the
locators. Then $Y=-W/L_0$ differs from each $D_i=Y+W/L_i$ precisely on
its six roots. The degree bound $\deg D_i\le8$ follows by cancellation.
Use $(XY,Y)$ off the hole and $(0,4)$ at it.

| Applied matrix before adding codewords | Labels on heads | All bad labels | Extra label |
|---|---:|---:|---:|
| Identity | 21 | 22 | 3 |
| $((1,3),(2,1))$ | 20 | 21 | 0 |

The ranks in both cases are $15,17,19,20$ at shifts one through four.
Before mixing or adding codewords, the extra label $3$ has a degree-nine
decoder with ascending coefficients $(5,18,27,15,10,20,17,20,28,14)$.
It matches at 14 sites and the slope word on them interpolates to
degree 13. The extra label survives as zero after the displayed mixing.
Thus the production four-head cover is essential. In particular, using
only the recovered heads for the second small pair would give the wrong
answer to the question of exceeding 20.
