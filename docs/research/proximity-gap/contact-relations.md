# At the next error, almost every site must use the fifth coefficient

Use the domain, budget and width assumptions of the
[two-order estimate](cross-order-lists.md). Consider one error beyond
each safe count in that note. If a list exceeds budget at that error
count, **more than $10^{36}$ words** each solve a regular exceptional
fourth-order equation $G$ with the properties below. The factor may
depend on the word. The site counts are over the entire grid, including
sites where the word misses.

| Rate | Errors | Required common power | Sites of contact below five, at most | Sites whose leading form omits $U_4$, at most |
|---|---:|---:|---:|---:|
| 1/2 | 348,314,200 | 47 | 511 | 4,848 |
| 1/4 | 595,175,584 | 66 | 717 | 6,573 |
| 1/8 | 757,723,818 | 92 | 1,072 | 10,646 |
| 1/16 | 863,968,927 | 92 | 1,640 | 18,833 |

Here the indicated power of $G$ divides **every** member of the
order-four interpolation kernel. Contact is the local order in the
Taylor chart defined below. This is a written necessary condition,
with an [integer verifier](../../../scripts/probes/fourth_order_lists/contact_relations.py).
The existence of such an equation would not by itself imply failure.

## The search for the extra equation

The [two-order proof](cross-order-lists.md) uses a third-order equation
to cut each remaining fourth-order factor. We can search separately for
this equation on each factor. At a hit the factor itself may imply a
polynomial relation among the next four Taylor coefficients. On that
factor, some local tests charged in the third-order rank bound are then
unnecessary. We count an explicit independent family of tests that
can be dropped. This is enough even when the relations hold on only a
small fraction of the grid.

There is a real obstruction to this method. If the first nonzero
relation uses the fifth coefficient, its projection onto the first
four may be dense. For example a polynomial of positive degree in
the fifth variable admits a root over the algebraic closure whenever
its leading coefficient is nonzero on the first four. The rank saving
below uses only relations independent of that fifth variable.

## The leading form

Take a primitive representative $G$ over $F[X]$ of an irreducible
exceptional factor, of total jet degree $d$ and derivative weight $w_G$.
At a site $x$ with received value $y$, make the substitution
$$
 X=x+T,\quad Y_0=y+TU_0,\quad Y_i=U_{i-1}+TU_i\ (1\le i\le4).
$$
Let $T^g H(U_0,\ldots,U_4)$ be the first nonzero term. Upon lifting
the actual Hasse jets of a polynomial $f$ hitting the site,
$U_i(0)=f^{[i+1]}(x)$ for $0\le i\le4$. Indeed $U_i$ is the
$i$th Hasse derivative at $x+T$ of the polynomial
$(f(X)-y)/(X-x)$, by the product rule. Thus $H$ vanishes on these
five values if $f$ solves $G$ identically.

With $U_i$ of weight $i+1$, the weight of $H$ is at most $w_G+g$.
Every increase of slot weight spent one power of $T$. As in the
[replacement argument](polynomial-flow-lists.md#replacing-a-factor),
the equivalent backward substitution
$$
 Y_0=y+TY_1-T^2Y_2+T^3Y_3-T^4Y_4+T^5U_4
$$
shows that $g<5$ implies independence of $U_4$. Also $g\le5d$.
In fact expand $G$ in $Y_0-y$ with coefficients in $F[X,Y_1,\ldots,Y_4]$.
By primitivity some coefficient of index $j\le d$ survives at $X=x$.
In the backward chart the coefficient of $U_4^j$ at $T^{5j}$
is exactly that specialization. Higher indices require an additional
positive power of $T$. The two descriptions have the same order
because the free-coordinate change has polynomial inverse.

Consequently a site in the penultimate column of the table gives a
nonzero relation in $U_0,\ldots,U_3$ of weight at most
$w=\lfloor W_4/l\rfloor+4$. A site in the last column gives one of
weight at most $w=\lfloor W_4/l\rfloor+5\lfloor v_4/l\rfloor$.
Here $W_4,v_4$ are the full order-four support bounds. A constant
nonzero relation is allowed when no solution under consideration
can hit the site.

## Lifting multiples into the local image

Use the order-three support $m,W,v,c,B$ from the two-order proof
(its $m_3,W_3,v_3,c,B'$). Denote the new required agreement by $a$,
one less than in that proof. Replace the strict cutoff by $ma$.
Every width is at least $m$, as $(k-1)v+m\le ma$.
Translate $X,Y_0$ to the site and its symbol. Use the chart through
$Y_3$, with output polynomials in $T,U_0,\ldots,U_3$ modulo $T^m$.

At a site with relation $H$ of weight at most $w$, it suffices to
impose that this output belong to the ideal $(T,H)^m$ modulo $T^m$.
At an actual hit both $T$ and the lifted $H$ have order at least one.
This gives order $m$ after substitution. The codimension of this
condition equals the original image dimension less the dimension of
its intersection with that ideal. We lower-bound this last dimension.

For $0\le j\le3$ the linear expression
$$
                  T^{j+1}U_j
$$
lifts exactly to the input by iterating $TU_j=Y_j-U_{j-1}$,
starting with $TU_0=Y_0-y$. It uses at most $j$ units of derivative
weight, one jet, one last exponent if $j=3$ and none otherwise,
and $0,2,5,8$ units respectively of tilted weight. Thus
$T^w H$ lifts exactly with total degree at most $w$, derivative
weight at most $\lfloor3w/4\rfloor$, last exponent at most
$\lfloor w/4\rfloor$ and tilted weight at most $2w$.
Pad each term to the stated power of $T$.

For an integer $i\ge1$ lift $i$ copies of this expression. We seek
outputs with initial term
$$
                   T^{m-i} H^i U_0^a U_1^y U_2^z U_3^d,           \tag{1}
$$
where in this display and the box calculation only, $a,y,z,d$ denote
nonnegative exponents. In addition to the exact lifts, we can get
$U_j+O(T)$ at zero cost in powers of $T$ by using $Y_{j+1}$ for
$j<3$. Call this a short lift. For the four exponents in (1) the
remaining allowances for the power of $T$, derivative weight, degree,
last exponent and tilted weight are respectively
$$
  (M,W',v',c',B')=(m-(w+1)i,\ W-\lfloor3w/4\rfloor i,\
                   v-wi,\ c-\lfloor w/4\rfloor i,\ B-2wi).
$$
Choose any lifts within these allowances and pad to the required
power of $T$. Each input term has $X$-degree at most $m-i<m$
since every exact lift uses at most its assigned power of $T$ in
the input as well. The whole output contains $T^{m-i}H^i$, so
belongs to the specified ideal. Different exponents give independent
leading coefficients by injectivity of multiplication by $H^i$.
Different indices $i$ are separated by order in $T$.
These are actual vectors in the image, so their count can be
subtracted even when the original rank estimate is not sharp.

## The integer boxes

Partition the positive exponents $d,z,y$ into disjoint boxes of fixed
integer side lengths, omitting partial boxes. At an upper corner
$(d,z,y)$ start with exact lifts. Put
$$
 U=W'-y-2z-3d,\qquad R=B'-2y-5z-8d.
$$
Require $d\le c'$ and $U,R\ge0$. Change $p$ copies of $U_2$,
$q$ of $U_1$ and $u$ of $U_0$ to short lifts with
$$
 p=\min(z,c'-d,U,\lfloor R/3\rfloor),\quad
 q=\min(y,U-p,\lfloor R/3\rfloor-p),\quad
 u=\min(U-p-q,\lfloor(R-3p-3q)/2\rfloor).
$$
The remaining allowance in $T$ is $t=M-4d-3(z-p)-2(y-q)$.
If $t\ge0$, all exponents $0\le a\le\min(v'-y-z-d,u+t)$ work
by using up to $u$ short lifts and the rest exact. Any smaller corner
works by omitting copies. The verifier multiplies by the box volume,
using 42 subdivisions before integer rounding. It divides the range
of $i$ into 32 intervals and uses the upper endpoint for all members
of its interval. All five allowances only decrease with $i$.

## From rank to sites

For a fixed $G$, let $s$ count sites supplying relations with a chosen
weight limit. Let $r$ be the preceding independent count per site.
Let $R_3,S_3,Z_3$ be the original per-site rank allowance, source
dimension and number of jet monomials, and $L_3$ the previous cutoff.
The new source dimension is $S_3-Z_3(L_3-ma)$. If
$$
                  sr>n R_3-S_3+Z_3(L_3-ma),
$$
there is a nonzero third-order equation on every listed solution of
$G$. All hits supply order $m$, so root counting applies. The
[two-order count](cross-order-lists.md#the-last-proper-intersection)
then covers the regular solutions of this $G$. We need no mixed
derivatives of the new third-order equation.

The verifier uses both weight limits and divides the right-hand
side by $r$, rounding down. This gives the last two columns of the
table. Count a factor by the two-order bound if it violates **either**
column. The other parameters of the order-four proof still satisfy
the cutoff, and the combined charge at $a$ leaves more than $10^{36}$
words on the remaining factors. They must therefore satisfy both
conditions. The rank calculation gives no bound for their regular
solutions when the leading forms depend on $U_4$ almost everywhere.

### Verification boundary

[ContactBox.lean](../../../ArkLib/Research/ProximityGap/Frontier/ContactBox.lean)
proves the three short-lift allocations satisfy the five support
constraints, proves that the same test suffices throughout the box,
and bounds the support cost of an exact relation lift. The eight
arithmetic checks compute the last admissible number of sites for
the supplied gain and dimension counts. The sums of box volumes,
polynomial lifting and independence argument, and passage to the
list bound are separate written or computational steps.
