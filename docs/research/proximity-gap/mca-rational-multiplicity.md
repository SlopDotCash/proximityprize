# When one rational branch forces many equations

A generic projection of the messages keeps a record of all their
values, because the coefficients of the projection can be varied
independently. A rank constraint on that record produces a second,
quite different interpolation problem. Its responses are rational
functions of two parameters and the winning sites are **errors** of
the original problem.

There is a trap in counting the rational solutions. An equation
can have no rational root over its generic parameter, yet acquire
one at some specializations. A discriminant only detects changes
in multiplicities of the roots. An ordinary test for a rational
root of degree at most $D$ gives a polynomial of degree on the
order of $D^2$ in the parameters. Squaring that for a plane
intersection is too expensive.

The way out is to ask for more than the rational function needs.
Use a matrix large enough for degree $2D$. A root of degree at most
$D$ then supplies $D+1$ independent relations, because every shift
of the denominator up to degree $D$ still fits. One high-order zero
of the determinant pays for one such root. The parameter plane
lets us recover this saving **twice**, including on repeated
components. That brings the effective degree down to order $D$.
This combines the [projected agreement test](mca-derivative-budget.md)
with rational interpolation and a deliberately oversized Padé
determinant. The individual ingredients are classical. I have no
priority claim for their combination.

## Claim and scope

Fix the BLS scalar prime, an arbitrary injective grid $G$ of size
$n=2^{30}$, $k=n/2$, $A=553650580$, $J=A-k=16779668$, $e=n-A$.
Assume
$$
                 M=154095187621958656428822154526901524486
$$
distinct challenges $t_i$ have genuine bad witnesses for a pair
$(u_0,u_1)$, with messages $f_i$ of degree below $k$ and masks
$S_i$ of size at least $A$. Use independent variables $V_x$ for
$x\in G$, the field $K=\mathbb F_p(V_x:x\in G)$, and put
$$
 \lambda_i=\sum_x V_x f_i(x),\quad C=K[X]_{<k},\quad
 C_i=Z_{G\setminus S_i}K[X]_{<|S_i|-k}.
$$
The monic polynomial $Z_E$ has simple roots at exactly $E$. In
the notation of [joint moments](mca-joint-moments.md), define
$$
  W=\left\{\sum_i \lambda_i P_i:P_i\in C_i,\
                     \sum_iP_i=\sum_it_iP_i=0\right\}\subseteq C .
$$
Then the written bound is
$$
                  \boxed{\dim_K W\ge 2J+100001=33659337.}         \tag{1}
$$
The result imposes no extremality or rigidity assumptions. It does
require a **generic** projection. The space can have dimension as
large as $k$ by the ambient bound. This is a necessary condition on
an example, with no matching upper bound established here.

## 1. Counting with multiplicity in the parameter plane

Write $z_i=(t_i,\lambda_i)$ and $N(B)=nB+35B^2$. For every nonzero
$H(T,Z)$ over $K$ of total degree $B<p$ and integer $q\ge1$,
$$
       q^2\,\#\{i:\operatorname{mult}_{z_i} H\ge q\}
                       \le nq B+35 B^2 .                         \tag{2}
$$
For clarity we derive the estimate. On an irreducible factor $P$
of degree $b$ involving $Z$, discard the points with $P_Z=0$,
at most $b(b-1)$ by Bézout since $b<p$. At a remaining point
differentiation in $V_x$ shows that agreement at $x$ is equivalent to
vanishing of
$$
       \partial_{V_x}P+(u_0(x)+T u_1(x))P_Z .
$$
At the $h$ sites where this vanishes on the whole component every
remaining label hits. At each other site there are at most $b^2$
such hits. If $h<k$, this gives at most
$(n-h)b^2/(A-h)<32 b^2$ labels. If $h\ge k$, interpolate both
rows on any $k$ such sites. All remaining messages lie on one
affine line $U+t_i W_0$. Every genuine label on that line needs
a hit where the received pair differs from $(U,W_0)$, and each
site provides one at most. This gives at most $n$ labels.
A factor involving only $T$ contains at most $b$ labels.

Let $\mu_i$ be the multiplicity of $P$ at $z_i$. A nonzero polar
in $T,Z$ has degree at most $b-1$ and multiplicity at least
$\mu_i-1$ at these points. Hence
$\sum_i\mu_i(\mu_i-1)\le b(b-1)$. This uses the local Bézout
lower bound by the product of the two orders. All the coprime
pairs here remain coprime after scalar extension, as is seen by
taking contents and the univariate gcd. Thus
$\sum_i\mu_i^2\le n+35b^2$, using $m^2\le 1+2m(m-1)$ for $m>0$.
For two distinct factors the sum of the products of their
multiplicities is at most the product of their degrees.

Clip each factor exponent at $q$. Every point of order at least
$q$ still has order at least $q$. Square the sum of the clipped
contributions and sum over the points. The mixed terms cost at most
the mixed terms of $B^2$. For a factor with clipped exponent $a$
the diagonal charge is at most $nqa b+35(ab)^2$. Summing proves
(2). In particular a degree-$B$ polynomial catches at most $N(B)$
points, and order $q$ costs at most $N(\lceil B/q\rceil)$.

## 2. From the projected rank to rational functions

Suppose $c=\dim W\le 2J+D$ where $D=100000$. Write $\pi:C\to C/W$.
The map $(\sum P_i,\sum t_iP_i)\mapsto\pi(\sum\lambda_iP_i)$ is
well defined by the definition of $W$. Extend it linearly to $C^2$
and denote its two blocks by $B_0,B_1$. The pencil
$$
                       L(T,Z)=B_0+TB_1-Z\pi
$$
is surjective generically, since $\pi$ is, and its kernel at $z_i$
contains $C_i$. Exclude the zeros of one full-rank minor, of
degree at most $k$.

Trim each witness to $A$ hits, preserving genuineness. Indeed keep
$k$ sites determining the two interpolants plus one site witnessing
their failure. Call the complementary monic locator $R_i^0$.
All $J$ shifts $X^jR_i^0$, $0\le j<J$, still belong to $C_i$.
Over $K(T,Z)$ take the common kernel on polynomials $P$ of degree
at most $e$ given by
$$
                   L(T,Z)(X^jP)=0\quad(0\le j<J).
$$
Outside the zero set of one maximal nonzero minor of degree at
most $e+1$ this kernel specializes exactly, by row reduction.
It is nonzero since it contains $R_i^0$ at each retained point
and (2) leaves such points.

Remove the common grid roots of this kernel, dividing all
polynomials by their common grid product. Every retained locator
contains those factors. Write $s$ for the remaining degree bound
and $u=A+s$ for the remaining grid size. Necessarily
$$
                           s>J+400000.                           \tag{3}
$$
Otherwise on this smaller grid the agreement fraction $A/u$
exceeds $\sqrt{(k-1)/u}$ by at least $1/10000$. This follows by
squaring after subtracting $u/10000$ from $A$ and checking the
largest $u$. The [arbitrary-grid Johnson bound](../../../ArkLib/Research/ProximityGap/Frontier/CarbonMCAGenConjectureResolution.lean)
`johnson_regime_mca_poly_bound` with this slack allows at most
$342u^2\,10000^3/k$ such labels. For this step only the shifted
kernel minor needs to be excluded. The retained trimmed masks are
genuine on the restricted grid, since none uses a removed site.

Recompute the shifted kernel after inserting the removed factors,
using $s+1$ unknown coefficients. A new basis minor suffices, and
clearing it gives basis polynomials of parameter degree at most $s$
by Cramer's rule. For each retained grid site exclude the zeros of
one nonzero basis evaluation there. There are at most $n+3$
minor and evaluation exclusions in all, each of degree at most $n$.
Every remaining specialized space contains the stripped locator
$R_i$ and has no common grid root. It therefore has no common root
anywhere, including infinity, since $R_i$ is monic of degree $s$
and splits on the grid. Choose two combinations $P,Q$ of the basis
with coefficients in the infinite field $K$ that have degree $s$
and are coprime at every retained point. These are finitely many
nonempty open conditions. At any one point choose a degree-$s$
member first, then a degree-$s$ member avoiding all its roots.
The same properties follow generically.

At $z_i$ the $J$ shifts of each of $P,Q,R_i$ together span at most
$c$ dimensions. Multiplying back by the common product embeds their
span into the kernel of $L(z_i)$. Take a reduced polynomial basis
of the relations on these three forms, with degrees $\alpha\le\beta$.
The basis has two rows by freeness over a PID. Eliminate dependent
leading rows by shifted row operations until leading rows are
independent. Their cross product is a constant multiple of
$(P,Q,R_i)$, since the relation module splits off by coprimality
and a row pairing to 1 completes the basis. Thus $\alpha+\beta=s$.
Counting multiples of each row of degree below $J$ gives shift rank
$$
                  J+\min(J,\alpha)+\min(J,\beta).
$$
By (3) and $D<J$, this forces $\alpha\le D$. A short relation has
the form $aP+bQ=hR_i$ with $h\ne0$, by coprimality of $P,Q$.
After cancelling the gcd from $a,b$ the pair has degree at most $D$
and satisfies
$$
                 [a(x):b(x)]=[Q(x):-P(x)]                       \tag{4}
$$
on at least $s-D$ of the $s$ errors of the stripped locator.
Here $P,Q$ on the right are evaluated at $z_i$.

## 3. Keep both parameters in the interpolant

Let $\ell=\lceil2u/s\rceil-1$, $H=25u$, and $w=s-(\ell+1)D$.
Find a nonzero $\Phi(X,T,Z;U,V)$ homogeneous of degree $\ell$
in the two projective coordinates, of $X$-degree below $w$ and
total parameter degree at most $H$, with
$$
                 \Phi(x,T,Z;Q(x),-P(x))=0
$$
as a polynomial identity at every retained grid site. There are
$(\ell+1)w\binom{H+2}2$ unknowns and at most
$u\binom{H+\ell s+2}2$ constraints. Indeed $\ell+1\le68$,
$\ell s\le 2u$ and
$$
      (\ell+1)w/u\ge 2(1-68D/J)>(27/25)^2 .
$$
Also $\ell H\le 50(A+s)^2/s\le 50(A+J)^2/J<970000000000$.
By (4), $\Phi(X,z_i;a,b)$ vanishes identically, since its degree
is below $s-D$. Here $a,b$ denote the reduced pair at the label.

Factor over $K$ in the polynomial ring in all variables. A factor
independent of $U,V$ can vanish identically at a label only when a
chosen nonzero $X$-coefficient vanishes. For each distinct
positive-degree irreducible factor $F$ write $b_F$ for its projective
degree and $h_F$ for its total parameter degree. Use one constant
projective coordinate change so that none has a root identically
at infinity and all the finitely many rational candidates are finite.
In this affine chart write $Y$ for the root variable. Drop the
labels annihilating a chosen nonzero $X$-coefficient of each leading
coefficient or of each resultant $\operatorname{Res}_Y(F,F_Y)$.
The latter is nonzero since $b_F<p$ and $F$ is primitive and
irreducible. The total degree of the exclusions, including the
content, is at most $H+2\ell H$.

There are two possibilities for each $F$.

### A bounded rational root exists generically

Work over the algebraic closure of $K(T,Z)$ with $X$ still
indeterminate. Suppose there is a rational root of degree at most
$m=2D$, measured by the maximum of the degrees of its coprime
numerator and denominator. All $b_F$ roots are such functions and
are conjugate under automorphisms of the constant extension. Indeed
the orbit polynomial divides $F$ and has coefficients in
$K(T,Z)(X)$, by separability. More explicitly, its coefficients
are invariant rational functions of $X$ with coefficients in the
purely inseparable closure of $K(T,Z)$. They are also separable over
$K(T,Z)(X)$ since the roots are. This removes the purely inseparable
ambiguity.

In the original projective coordinates let $E_F$ be the sites where
the generic root agrees with $[Q:-P]$. All conjugates have the same
set. Its size is at most $s+m$ by cross multiplication and $s>m$.
At a site $x\notin E_F$ the polynomial $F(x,T,Z;Q(x),-P(x))$
is nonzero. Indeed over the enlarged constants $F$ is the product
of the primitive linear factors times a scalar independent of $X$.
Content in $X$ cannot appear under constant field extension by the
univariate gcd identity. Here and below the test in homogeneous
coordinates is made in the original chart.

At each site remove the zeros of these nonzero tests for all such
factors. The sum of the degrees at one site is at most
$H+\ell s\le27n$. By (4), every remaining label using $F$ has
at most $D$ of its stripped errors outside $E_F$. Thus every three
such labels share at least $u-(s+m)-3D\ge k$ hits. Interpolating
on these sites shows that the three messages are on one affine
message line. Two messages at distinct challenges determine that
line, so all labels assigned to $F$ are on it. As before, there are
at most $n$ genuine labels there.

### Rational roots appear only after specialization

Suppose $F$ has no generic geometric rational root of degree at most
$m$. Abbreviate $b=b_F$, $h=h_F$. On a branch $y$ write $y^{[r]}$
for its Hasse derivative in $X$, and use the matrix
$$
                  B_{ij}=y^{[m+1+i-j]},\qquad 0\le i,j\le m .
$$
Its determinant is nonzero generically. It is the Wronskian with
divided derivatives of
$$
             1,X,\ldots,X^m,\qquad y,Xy,\ldots,X^my .
$$
In fact replace the powers by $(X-X_0)^j$ before taking jets at
$X_0$ and expand along the first block, then take $X_0$ generic.

Here is a check in positive characteristic. At an ordinary finite
point of the branch with $F_Y\ne0$, the functions are independent
over the enlarged constants by the assumption on rational roots.
Every nonzero $a(X)+b_0(X)y$ in their span has order at most
$\deg_X F+mb<p$. Indeed the resultant with $a+b_0Y$ is nonzero
and has at most this degree, and at a point with nonvanishing
leading coefficient and separant its order counts this branch
among others. Row reduction gives distinct leading orders below
$p$. The leading Wronskian coefficient is the determinant of
binomial coefficients in these orders, nonzero by Vandermonde.
This proves the asserted nonvanishing.

Write $y^{[r]}=A_r(X,T,Z,y)/F_Y^{2r-1}$. For the orders used
here ordinary derivatives divided by $r!$ suffice. Starting with
$A_1=-F_X$, the next numerator is obtained by applying
$F_Y\partial_X-F_X\partial_Y$ to $A_r$ and multiplying by $F_Y$,
then subtracting $(2r-1)A_r$ times the same operator applied to
$F_Y$, and dividing by $r+1$. Its parameter and $Y$ degrees are
therefore bounded respectively by $(2r-1)h$ and $(2r-1)b$
for the numerator at order $r$.

Replace every entry by its numerator and call the new determinant
$\Delta(X,T,Z,Y)$. This scales row $i$ by $F_Y^{1+2i}$ and
column $j$ by $F_Y^{2m-2j}$. The total exponent is
$L=(m+1)(2m+1)$. Consequently
$$
               R_F=\operatorname{Res}_Y(F,\Delta)\ne0,\qquad
               \deg_{T,Z}R_F\le 2Lbh .
$$

At a retained specialization with a rational root of degree at most
$D$, the specialized matrix $B$ has nullity at least
$q=m-D+1$. In fact if $y=a/b_0$ at that label, take the coefficient
vectors in $U$ of
$$
                  U^j b_0(X+U),\qquad 0\le j\le m-D.
$$
They are independent over $K(X)$. Multiplication by $y(X+U)$ gives
polynomials of degree at most $m$, so orders $m+1$ through $2m+1$
all vanish. This proves the kernel assertion by convolution.

To keep the order under elimination, complete the parameter ring
at the label over an algebraic closure of $K(X)$. The leading
coefficient and separant tests ensure that all roots lift separately
by [Hensel's lemma](https://stacks.math.columbia.edu/tag/04GM).
The numerator matrix on the lifted branch has the same residue
nullity as $B$ since the row and column scalings are units. Extend
$q$ independent residue relations to a basis and lift the basis.
The determinant is in the $q$-th power of the maximal ideal by
expansion in those columns. The product formula for the resultant
then gives the same order for $R_F$, since every other factor is
regular. Equating coefficients in $X$ shows that **each**
$X$-coefficient of $R_F$ vanishes to order at least $q$ at the
label.

## 4. The final count

Take the product of one nonzero coefficient per factor in the
second case. It has degree at most
$$
 B_* = 2(m+1)(2m+1)\cdot970000000000,\qquad
 \lceil B_*/q\rceil=1551996120058199419 .
$$
Every surviving label in this case gives order at least $100001$.
All the plane polynomials used have degree below $p$. The total
population by (2) is at most
$$
 (n+3)N(n)+N(2000000000000)+nN(27n)
       +67n+N(\lceil B_*/q\rceil)<M .
$$
This contradiction proves (1). The [integer replay](../../../scripts/probes/probe_mca_rational_multiplicity.py)
checks the margins. The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/McaRationalMultiplicity.lean)
checks the determinant over an ideal, clipping of exponents, the
quadratic count from the single and pair bounds, and division by
the detection order. The reduction from MCA, the interpolation,
the local intersection estimates and the rational branch analysis
are written proofs.
