# The first failure of isolating missing sites

The [fiber argument](mca-fiber-defects.md) treats missing
sites as independent directions of a degree-$d$ polynomial
space. This works automatically up to $d$ sites. At $d+1$
the first dependence appears. Whether it can actually occur
depends on a different object, a relation on the quotient
grid with **two more degrees of message dimension**.

The same integer, 241, controls the two sides of the
threshold. On one side it is the most labels ever needed
in a minimal detecting relation. On the other it is the
number of rows just past a square interpolation problem
for a pair of polynomials of degree below 120.

## 1. Statement

Use the BLS scalar field, $d=2^{22}$, $k=128d$, $n=256d$.
Use the notation $T_i,S_i,I_i,H,B,h,b$ of
[fiber defects](mca-fiber-defects.md#1-a-common-coordinate-space-for-all-the-fibers).
The physical grid consists of 256 complete unramified fibers
of a rational map $\phi=P/Q$ of degree $d$. Every nominal
mask contains at least 133 fibers. Assume distinct challenges,
full masks, double coverage, $b\le d-2$, and a unique
compatible received pair modulo global pairs and scaling.
The last two structural conditions of double coverage and
uniqueness follow at the [excess maximum](mca-excess-rigidity.md).

**Theorem.** If every $|T_i\setminus S_i|\le17403$, then
$$
                         1\le h\le1+49b .
$$
If 17,404 losses are permitted per label, this implication
fails under the listed conditions, even on the actual BLS
power grid with every label genuine at both target scores.
The example has only 241 labels and is not claimed to
maximize total excess. In particular this is a sharp local
threshold for the stated implication. It is not a determination
of the unrestricted MCA threshold.

## 2. Keep the entire physical polynomial

Let $\mathcal Y$ be the quotient grid, $Y$ its coordinate,
$|I_i|=133+z_i$, $E_i=Z_{\mathcal Y\setminus I_i}$ and
$\lambda_i=(1,t_i)$. Let $K_j$ be the kernel and $W_j$ the
image of
$$
              (a_i)\longmapsto \sum_i a_i E_i\lambda_i,
                  \qquad \deg a_i\le 3+z_i+j .
$$
These are the spaces of [locator duality](mca-locator-duality.md#1-an-exact-duality-on-arbitrary-masks)
in dimension 130. Write $f_i$ for the original physical
messages and define a polynomial-valued map on $K_1$,
$$
               \mathcal T(a)=Q^{127}\sum_i a_i(\phi)E_i(\phi) f_i .
$$
Its degree is below $255d$ since $\deg(a_i E_i)\le127$.
The locator relation lets us subtract the received fold
at each grid site. Thus the output can only be nonzero
at physical holes of the labels in the support. A nonzero
output needs at least $d+1$ such sites.

Assume the bound 17,403 and suppose some output is nonzero.
Restrict to an inclusion-minimal detecting support of $m$
labels. Then $m\ge242$ since
$241\cdot17403=4194123<d$. Work over the algebraic closure.
Set $w_j=\dim W_j$, $c_j=w_j-w_{j-1}$ and
$r=\operatorname{rank}\mathcal T$ on this support.
The image of $K_j$ evaluated at any fixed projective
point, homogenizing to the indicated caps, has dimension
$m-c_j$. Its kernel of evaluation consists of multiples of
the corresponding linear form by $K_{j-1}$. This applies
also at the generic point. In particular $c_1\ge2$ by
the two locator equations with distinct challenges.

Project $K_1$ onto any $m-c_1$ generic pivot coordinates.
The projection is injective on polynomial tuples. By
minimality $\mathcal T$ factors through each **entire**
polynomial coordinate. Its kernel therefore loses at least
$r$ dimensions on each pivot and the full space has only
$r$ further dimensions. Thus
$$
        256\ge w_1\ge5c_1+(m-c_1-1)r .
$$
For $r\ge2$ this is impossible. We have
$\mathcal T(a)=\Psi(a)F$ for a fixed nonzero polynomial $F$.
For $v\in K_0$ both $v$ and $Yv$ belong to $K_1$ and
$\mathcal T(Yv)=\phi\mathcal T(v)$. Since $\phi$ is nonconstant,
$$
                       \Psi(K_0+YK_0)=0 .
$$
By perfect pairing $c_0\ge c_1+1$ and there exist compatible
quotient rows with interpolants $g_i$ of degree at most 129
such that
$$
             \Psi(a)Z_{\mathcal Y}=\sum_i a_i E_i g_i .           \tag{1}
$$
These quotient rows need not have full or genuine masks.

## 3. How a repeated point would fill a fiber

Apply the [indispensable-coordinate argument](mca-minimal-certificates.md#2-the-price-of-an-indispensable-coordinate).
Write $\Psi(a)=\ell_i(a_i)$, extending the functional
on each projected coordinate. Its two contractions by
linear forms vanish on the corresponding $K_0$ coordinate.
They impose one or two independent conditions. One condition
means $\ell_i$ is a multiple of evaluation at a projective
point, since a dependence kills all multiples of a linear
form. Call such a label marked. With $u$ unmarked
coordinates among any $m-c_0$ generic pivots of $K_0$,
dimension counting gives
$$
                   256-c_1\ge w_0\ge m+3c_0+u.
$$
Indeed each nonpivot has ambient dimension at least four.
Consequently $c_1=2$ and there are at least 236 marked
labels.

There are at most 132 different marked points. Choose a
triple on which the determinant with rows $1,t_i,g_i$
is nonzero, possible by (1). Every marked point for a
label outside that triple is a root of the determinant,
of homogeneous degree 129. Here are the details, including
specializations at grid values.

At any point $y$ the image of $K_1$ has codimension two.
Away from the grid use the two evaluated locator equations.
At grid points with at least two beneficiaries the same
equations are independent, supported precisely on the
beneficiaries. At a point with none, divide both equations
by $Y-y$ before evaluation. With just one beneficiary $i$,
retain the first equation and divide the second minus
$t_i$ times the first by $Y-y$. In each case the two
equations characterize the image by dimension.

At a finite grid point $\Psi$ on this image is given by
the row
$$
            \left(\frac{E_j(g_j-U-t_j V)}{Z_{\mathcal Y}}(y)\right)_j
$$
with polynomial representatives $U,V$ of the quotient rows
and division before evaluation. Off the grid use instead
$(E_j g_j/Z_{\mathcal Y})_j$, with homogeneous top
coefficients at infinity. On the triple take constants
$d_j$ annihilating the first two rows, so that $\sum d_jg_j$
is the determinant. The tuple $d_j Z_{I_j}$, zero elsewhere,
satisfies the two specialized equations even though its
degrees are higher. On it the displayed functional gives
the determinant by cancellation. At a marked point outside
the triple it gives zero by the marked coordinate. This
proves the root claim.

The issue is how many marks can coincide. Two marks at the
same point would give a combination of the two equations
supported on precisely those two coordinates. Where all
columns are present such a combination has at least $m-1$
nonzero entries. In the one-beneficiary case it has either
one or at least $m-1$. With at least two beneficiaries it
must be supported on them and has at most one zero among
them. Two beneficiaries alone are impossible since both
coordinate values then vanish on all relations. Thus a
repeated point is a quotient grid value $y$ with exactly
three nominal beneficiaries on this support, and all marks
there belong to them.

**Return to the physical polynomial.** For a nominal
nonbeneficiary $j$ at that point, the coordinate unit vector
at $j$ is in the image of $K_1(y)$. Lift it to a relation
$a$. The marked coordinate implies $\Psi(a)=0$, so
$\mathcal T(a)=0$ identically. For any $x$ over $y$ subtract
the two *constant* physical row values at $x$ using the
locator equations. Every $a_i E_i$ vanishes at $y$. Divide
the resulting identity by $\phi-y$ and evaluate at $x$.
All nonbeneficiaries other than $j$ have double zeros. If
the three beneficiaries hit at $x$, their terms vanish as
well. The surviving coefficient of the discrepancy of $j$
is $Q(x)^{127} E'_j(y)\ne0$. Thus $j$ also hits.

A repeated point therefore forces at least
$d-3\cdot17403$ extra sites. Two different such fibers
would already exceed $b\le d-2$. So there are at most
$132+2=134$ marked labels, contradicting 236.
This proves $\mathcal T=0$. No step has assumed that the
global hole set fits inside a basis.

## 4. Separating the holes without a size hypothesis

The vanishing just proved realizes each physical hole by
itself. Fix a hole $a$ over $y_a$ and prescribe discrepancies
on the quotient masks. All entries are zero except at $y_a$,
where for $i$ with $y_a\in I_i$ use the physical discrepancy
at $a$ divided by $Q(a)^{127}u_a(a)$. Here
$u_a(X)=(P(X)Q(a)-P(a)Q(X))/(X-a)$.

To verify consistency, the parity checks for degree below
128 on $I_i$ have entries $a_i(y)E_i(y)/Z'_{\mathcal Y}(y)$
with $\deg a_i\le |I_i|-129$. These annihilate the code by
interpolation and span all checks by dimension. A combination
also annihilates arbitrary folded received rows precisely when
$\sum_i a_i E_i\lambda_i=0$, since this polynomial pair has
degree at most 127. These combinations are exactly $K_1$.
Their tests on the prescribed discrepancies are zero by
$\mathcal T=0$ evaluated at $a$. By finite-dimensional duality
the prescription has a solution.

Lift its quotient rows and messages with $Q^{127}u_a$.
The only nominal discrepancies are the original ones at $a$.
All lifts together sum to the original family modulo global
pairs, since their difference from it is nominally compatible
and $V_{128}=0$ by [the two multipliers](mca-fiber-defects.md#3-uniqueness-limits-the-total-number-of-holes).
For this last step use any basis of the $d$-dimensional
coordinate space on the nominally compatible difference.

Even if the $u_a$ are dependent, **the lifted pairs are
independent modulo global pairs**. A global combination would
have each combined message equal to its fold on at least
$133d-17403\ge k$ retained nominal hits, hence identically.
Testing the discrepancy at each hole separately makes every
coefficient zero.

We may now vary these lifts independently. The
[extra-site rank bounds](mca-fiber-defects.md#the-extra-sites-see-a-small-quotient-space)
use exactly this independence, so give $1\le h\le1+49b$
including the refined subtraction for noncommon extras.
This proves the upper theorem.

## 5. The first dependence is realizable

Now take $\phi=X^d$ on the BLS subgroup. Partition the
quotient grid $\mu_{256}$ into $C,U,V$ with sizes $8,124,124$.
Use 241 different quotient values $y_i\in U\cup V$. Write
$D_i$ for the fiber over $y_i$ in this construction. Choose
$H_i\subset D_i$ with sizes
$$
                    17404^{\times182},\qquad 17403^{\times59}.
$$
Thus $|H|=d+1$ for $H=\bigcup H_i$. We will adjust the
choices by one exchange.

Receive zero on the fibers of $C\cup U$ and
$Z_C(X^d)(p(X),q(X))$ on those of $V$, with both degrees
below $120d$. Use the following requests.

* For $y_i\in V$ the zero message has core $C\cup U$.
* For $y_i\in U$ the message $Z_C(X^d)(p+t_iq)$ has core
  $C\cup V$.

A core here denotes all sites in its 132 fibers. In both
cases request the additional hits $D_i\setminus H_i$.
The nominal mask is the core together with $D_i$.
All degree bounds hold since $8d+120d=k$.

Write $p,q$ in powers $1,Y,\ldots,Y^{119}$ of $Y=X^d$,
with coefficients in $E=K[X]_{<d}$. In quotient coordinates
the pair is a column $D$ of 240 entries in $E$. Form
$$
           M_i=(1,t_i)\otimes(1,y_i,\ldots,y_i^{119}).
$$
For generic challenges every 240 rows of $M$ are independent.
Take $t_i=y_i^{120}$ to see the Vandermonde determinants.
Let $c_i$ be the signed maximal minors, so $c^\top M=0$.

Define
$$
       u_a(X)=\frac{X^d-a^d}{X-a},\qquad
       V_i(X)=\sum_{a\in H_i}\frac{u_a(X)}{Z_H'(a)} .
$$
The $d+1$ vectors $u_a$ in $E$ have a unique dependence
up to scale, with coefficients $1/Z'_H(a)$. The coefficients
of $u_a$ are powers of $a$ through degree $d-1$ in reverse
order, so this is precisely the leading-coefficient identity
for interpolation on $d+1$ nodes. In particular $\sum_i V_i=0$.

Choose $D$ by
$$
                              M_iD=V_i/c_i .                     \tag{2}
$$
There is a unique solution since the only compatibility
condition is the left kernel relation. On $D_i$ the right
side is supported exactly on $H_i$. Every designated hole
is a genuine miss.

Conversely, any compatible received pair has two polynomial
explanations on the cores by solving the folds of two labels
in each class. Subtract the first globally. The second
vanishes on all the sites over $C$, so it is of the displayed
form. On $D_i$ the right hand side $M_iD$ must be supported
on $H_i$. As an element of $E$ it lies in the span of the
$u_a$ for $a\in H_i$. The relation $\sum_i c_i M_iD=0$
and the unique dependence force all these right hand sides
to be the same constant multiple of those in (2). The
compatible pair modulo global pairs therefore has dimension
one. The next two steps ensure no additional hits at all.

## 6. One exchange removes all common zeros

To prevent a point $x$ from making the generic solution
degenerate we want some $V_i(x)\ne0$. The barycentric weights
change in a useful way when just one interpolation node moves.

Start with arbitrary hole sets of the given sizes. For four
of the smaller groups, numbered 1 through 4, write
$$
                   R_j(X)=\sum_{a\in H_j}
                                \frac1{Z'_H(a)(X-a)} .
$$
This has genuine simple poles at exactly the indicated
sites and numerator degree at most 17,402. In a fifth
small group's fiber choose a fresh point $z$ with none of
the four $R_j(z)$ zero. There is room since
$17403+4\cdot17402<d$.

Remove a hole $w$ from a large group and insert $z$.
This interchanges the sizes of two groups. For each of the
four unchanged groups the new partial fraction is
$$
         \widetilde R_j(X)=
             \frac{(X-w)R_j(X)-(z-w)R_j(z)}{X-z}.               \tag{3}
$$
Indeed each summand's weight has been multiplied by
$(a-w)/(a-z)$, giving (3) by subtraction.

A common zero $x$ of the new $V_i$ cannot be any new hole
because exactly one divided difference from its own group
is nonzero there. At least one of the two pairs $(1,2)$,
$(3,4)$ avoids the fiber of $x$. For this pair $(j,l)$
both new partial fractions vanish at $x$. In (3) we must
have $x\ne w$ since $(z-w)R_j(z)\ne0$. Eliminating $w$
gives
$$
                  R_j(x)R_l(z)-R_l(x)R_j(z)=0 .
$$
This rational function is nonzero by disjointness of the
pole sets, and its numerator has degree at most 34,805.
The candidates for $x$ are now **independent of the
deletion**. Each candidate with $x\ne z$ can rule out at
most one $w$ by (3). If $R_j(x)=R_j(z)$ the equation
would force $x=z$, which is excluded.

There are at most $2\cdot34805=69610$ forbidden deletions
and $182\cdot17404=3167528$ choices. Make a good exchange
and use these sets in (2). This gives a deterministic
existence argument on the physical field.

## 7. Choosing the challenges over the base field

For each physical point $x$ put $y=x^d$. Require $q(x)\ne0$
and $p(x)+t_lq(x)\ne0$ for every $l$ with $y_l\ne y$.
The latter condition is stronger than necessary and convenient
on points in either core. We verify that each test is a
nonzero polynomial condition after clearing denominators.

Scale the right sides in (2) by $\prod_j c_j$ **before**
specializing. Thus the new right side at $j$ is
$V_j\prod_{r\ne j}c_r$. Fix $i$ with $V_i(x)\ne0$. Take
$t_j=-y_j^{119}$ for $j\ne i$ and choose $t_i$ distinct
from these and from $-y_i^{119},-y^{119}$.
The other 240 rows have rank 239, with every 239 independent,
since their columns span the powers through degree 238.
Their one-dimensional kernel is the pair $(Y^{119},1)$.
The exceptional row restores rank 240. Exactly $c_i$ vanishes.

Now solve the scaled system using 240 rows including $i$.
At this specialization its determinant is nonzero. Evaluate
the $E$ coefficients at $x$. The right side is supported
only at $i$, with nonzero value. Thus the resulting pair of
polynomials in $Y$ is a nonzero multiple of $(Y^{119},1)$.
At $Y=y$ it passes both types of tests, because raising to
power 119 permutes $\mu_{256}$. This proves nonvanishing of
the corresponding Cramer numerators. The specialization is
a witness for each individual polynomial test. It need not
satisfy the other tests.

Each cofactor has total degree at most 120 in the challenges.
A scaled right side has degree at most $240\cdot120$, and
a Cramer numerator including the fold has degree at most
$240\cdot120+120+1=28921$. There are at most $242n$ tests.
Even including every cofactor and every pairwise challenge
difference the total degree is below $2^{53}$, smaller than
the field size. A nonzero product polynomial of this degree
cannot vanish on the whole field grid, by univariate root
counting in succession. Choose such a simultaneous assignment.

There are now precisely the prescribed hits, with no extras.
Each core determines its own joint explanation uniquely.
On the retained crossings the other row pair differs since
$q(x)\ne0$ and $Z_C(y_i)\ne0$. Hence all labels are genuine.
Both classes have at least 117 labels, giving double coverage.
The scores are at least $133d-17404=557825028$. Thus
$$
                 h=4194305,\qquad b=0,
$$
which proves sharpness.

The quotient test of Section 2 is nonzero on this example.
Otherwise Section 4 would give $h=1$. Every proper subfamily
has at most $d$ holes and so its test vanishes. The physical
image on all labels has rank one since every output has
degree below $255d$ and vanishes at $255d-1$ fixed points.
By contrast, the **evaluation image of the relation space**
at any projective point can have large dimension. A
one-dimensional obstruction does not license treating that
image as a line.

## 8. Verification boundary

The [exact replay](../../../scripts/probes/probe_mca_hole_threshold.py)
uses the subgroup of order 512 in the same BLS field with
$d=32$, sixteen fibers, $k=256$, two common fibers and
thirteen challenges. It computes the exchanged weights and
solves the matrix equations. It checks every physical
agreement, double coverage, nonjointness and the unique
Vandermonde dependence for the allowed discrepancies.
The resulting scores are 317 and 318, with 33 holes and
no extra sites. It also checks the production integers.
The production construction uses polynomial avoidance and
does not require a table of a billion evaluations.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaHoleThreshold.lean)
checks the scalar pivot loss, the shift implication for a
rank-one image, the numerical support contradiction given
the dimension and incidence estimates, the derivative test,
the exchange and elimination identities, uniqueness of the
bad deletion for a fixed candidate and the field budget.
The dimension estimates, geometric arguments, separation of
holes and generic construction are written proofs.
