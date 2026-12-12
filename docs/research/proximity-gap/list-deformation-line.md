# Compatible deformations lie on a rational line

Use $n=2^{30}$ distinct sites $\Omega$ over a field $F$ of
characteristic $p\ge P_{\rm BLS}$ and $B=\lfloor p/2^{128}\rfloor$.
Put $k=n/q$ and $D_0=k-1$. Take $t=A-1-s$ in the following table.

| Rate | Reference agreements $A$ | Extra degree $s$ | Required hits $t$ |
|---:|---:|---:|---:|
| 1/2 | 723237755 | 18599000 | 704638754 |
| 1/4 | 474165000 | 11554000 | 462610999 |
| 1/8 | 310688799 | 5539000 | 305149798 |
| 1/16 | 204298300 | 1100000 | 203198299 |

Suppose more than $B$ distinct polynomials $f_i$ of degree at most
$D_0$ agree with one received word on marked sets $S_i$ of at
least $t$ sites each. A compatible deformation consists of
polynomials $h_i$ of degree at most $D=D_0+s$ and a second word
whose values agree with $h_i$ on $S_i$. Then
$$
              h_i=A_1(X) f_i+C(X)\qquad\text{for all }i
$$
for common $A_1,C\in F(X)$. This applies to any finite list and
also to packed interleaved messages over a transcendental extension.
Starting with $A-1$ hits per message, one may independently delete
up to $s$ marks on each row and still obtain this conclusion for
every compatible tuple. The reference counts serve only to state
the ranges.

This is a structural result. It does not bound the number of rows
in the remaining line case or extend the unrestricted safety thresholds.
See [the smooth-grid example](mca-smooth-line.md) for a related
one-direction phenomenon at smaller surplus and degree at most $k$.

## Reduction to a plane curve

Consider the distinct points $(f_i,h_i)$ in the plane over $F(X)$.
Assume they are noncollinear. Retain exactly $t$ marks per row for
the population proof. Give $X,U,V$ weights $1,D_0,D$, respectively,
and write
$$
 S(L)=\sum_{i,j\ge0}(L-iD_0-jD)_+ .
$$
This is the dimension of the polynomials of strict weighted degree
below the integer $L$. At each site take the point in three-space
given by its coordinate and the two received symbols. Ordinary
multiplicity $m_0$ costs at most $\binom{m_0+2}3$ per site.
The following checks use $a=\lfloor(m_0t-1)/D_0\rfloor$.

| $q$ | $m_0$ | $a$ | $S(m_0t)-n\binom{m_0+2}3$ |
|---:|---:|---:|---:|
| 2 | 6 | 7 | 315799672 |
| 4 | 5 | 8 | 695521735 |
| 8 | 4 | 9 | 596494627 |
| 16 | 3 | 9 | 473415785 |

Thus a nonzero polynomial exists. Substitution of each trajectory
gives degree below $m_0t$ and at least $m_0t$ zeros counted with
multiplicity, hence an identity. Take primitive irreducible factors
$G\in F[X,U,V]$ of positive plane degree over $F(X)$, ignoring
content in $X$. Their plane degrees sum to at most $a$.

## Nonlinear components

Write $j\ge2$ for a factor's plane degree and $\Delta$ for its
weighted degree. We have $jD_0\le\Delta<m_0t$ by additivity.
An irreducible factor independent of $V$ cannot have one of these
points, since then it has a root in $F(X)$ as a polynomial in $U$.
Otherwise $G_V\ne0$ since $j\le a<p$. Points of $G=G_V=0$
cost at most $j(j-1)$ by Bézout. Coprimality over $F(X)$ persists
over an algebraic closure. Indeed clear denominators in univariate
Bézout identities over each of the two coordinate function fields.
This produces nonzero elements of the ideal depending only on $U$
and only on $V$, precluding a common geometric component.

Use $M=10^6$, $L=Mt$ and $\eta=t-D$. We seek a second polynomial
of weighted degree below $L$, coprime to $G$, vanishing on the
remaining points. This costs at most $j\lfloor(L-1)/D_0\rfloor$
points. At a received triple write $g_x$ for the ordinary multiplicity
of $G$, zero off its zero set.

### Conics

For $j=2$ use the symmetric matrix of the homogenization in $U,V$.
If its determinant vanishes, all rational points are singular.
Indeed a nonsingular rational point of a degenerate conic has a
rational tangent equal to one of its geometric lines, contradicting
irreducibility over $F(X)$. Singular points were already charged.

Otherwise the determinant is a nonzero polynomial in $X$ of degree
at most $3\Delta-2D_0-2D$, by the weights of the rows and columns
corresponding to $U,V$. Primitivity gives $g_x\le2$ since
specialization at $x$ leaves a nonzero plane polynomial. At a double
point translate the two ordinates by their received values. The
determinant is unchanged, the constant term is divisible by $(X-x)^2$
and the linear coefficients by $X-x$. Every determinant term is
therefore divisible by $(X-x)^2$. It follows that
$$
             \sum_x g_x\le n+(3\Delta-2D_0-2D)/2 .
$$

At each site require the auxiliary to be a multiple of $G$ modulo
the $M$th power of the maximal ideal. The local cost is
$\binom{M+2}3-\binom{M-g_x+2}3\le g_x\binom{M+1}2$,
because multiplication adds orders. The auxiliary then vanishes
along every listed trajectory of $G$ by specialization at the marks.
Global multiples have dimension $S(L-\Delta)$ by primitivity.
The source quotient satisfies
$$
 S(L)-S(L-\Delta)\ge \frac{\Delta(L-\Delta)^2}{2D_0D}.
$$
Indeed each pair with $iD_0+jD<L-\Delta$ contributes $\Delta$,
and their number dominates the area of that triangle by rounding
coordinates down. The required strict inequality is
$$
 2\Delta(L-\Delta)^2>D_0D(2n+3\Delta-2D_0-2D)M(M+1).
$$
The difference is concave on $[2D_0,m_0t]$ since $3m_0t<2L$.
Both endpoints pass. This yields the desired coprime polynomial.

### Plane degree at least three

For the remaining trajectories $G_V$ specializes to a nonzero
polynomial of degree at most $\Delta-D$. At each marked point it
has order at least $g_x-1$. Consequently
$\sum_{x\in S_i}g_x\le\Delta+\eta$ on the retained marks.

Apply [quotient cancellation](telescoping-quotient.md#the-chain-of-spaces)
at strict cutoff $L_i=L-i(\Delta+\eta)$ and local ordinary orders
$m_{ix}=(M-ig_x)_+$. Let $R_i=\sum_x\binom{m_{ix}+2}3$. At each
site multiplication by $G$ injects the local truncation for the
next step into the current one, since ordinary orders add and
the next order is $(m_{ix}-g_x)_+$. Requiring the image to lie
in these multiples costs at most $R_i-R_{i+1}$. Every resulting
polynomial vanishes on each remaining trajectory because the sum
of the current local orders on its hits is at least $L_i$.

If all resulting equations are global multiples of $G$, then
$S(L_i)\le R_i-R_{i+1}+S(L_{i+1}+\eta)$. Sum to an empty
global source and drop the final local credit. Each width change
costs at most $\eta$, so
$$
 S(L)-n\binom{M+2}3
 \le\eta\,\#\{(u,v,i):u,v\ge0,\ i\ge1,\
             D_0u+Dv+i(3D_0+\eta)<L+\eta\}.
$$
Here $3D_0$ allows the highest degree part to involve only $U$.
The source dominates $L^3/(6D_0D)$ by rounding down in three
coordinates. For the count on the right use disjoint unit boxes
extending up in $u,v$ and down in $i$. These fit in the positive
simplex with cutoff $L+\eta+2D$. The verifier contradicts the
displayed inequality by checking
$$
 \left(L^3-6D_0D n\binom{M+2}3\right)(3D_0+\eta)
            >\eta(L+\eta+2D)^3 .
$$
Thus one step gives the coprime polynomial. Summing both nonlinear
cases including derivative exceptions costs at most
$a(\lfloor(L-1)/D_0\rfloor+a)$.

## A line with an outside point

A line containing at most one row can be charged trivially.
Otherwise write its rows relative to one of them as
$$
             (f_i,h_i)=(f_*,h_*)+(A_2,C_2)P_i ,
$$
with coprime polynomials $A_2,C_2$ and $A_2\ne0$. Bézout's identity
makes the $P_i$ polynomials. Put
$u=\max(\deg A_2,\deg C_2-s)$, ignoring a zero component.
The distinct $P_i$ have degree at most $D_0-u$.

Let $\gamma$ sites have no retained mark from the line. On the
other $n'=n-\gamma$ sites all marked rows on the line prescribe a
common value for $P_i$ since the direction never vanishes in both
coordinates. A row $j$ off the line exists by noncollinearity.
The polynomial
$$
 A_2(h_j-h_*)-C_2(f_j-f_*)
$$
is nonzero, has degree at most $D+u$ and vanishes on every marked
site of $j$ covered by the line. Therefore
$\gamma+u\ge t-D=\eta$ and $n'\le n-\eta+u$.

Use an order-three auxiliary in Hasse jets, with local order $m$,
derivative weight at most $w$ and total jet degree at most $v$.
Write $Z,P_1$ for the monomial count and sum of total degrees,
and $R$ for the rank bound from
[order-three column orders](third-moment-orders.md#local-column-orders).
For a monomial of degree $b$ allow coefficient powers $X^i$ with
$i+(D_0-u)b<mt$. This gives at least $mtZ-(D_0-u)P_1$ coefficients.
The local rank bound allows all coefficient powers. Its forward
order conditions imply vanishing after substitution by summing
the orders on the $t$ hits. The surplus is at least
$$
      mtZ-D_0P_1-(n-\eta)R+u(P_1-R).
$$
Every row has $P_1\ge R$. The last column uses $u=0$.

| $q$ | $(m,w,v)$ | $Z$ | $P_1$ | $R$ | Surplus |
|---:|---:|---:|---:|---:|---:|
| 2 | 24,10,31 | 1831 | 32508 | 14083 | 491284539565 |
| 4 | 32,23,55 | 23316 | 760581 | 151524 | 5966601579813 |
| 8 | 48,44,109 | 266688 | 17150018 | 1720134 | 41911879931164 |
| 16 | 57,65,168 | 1240976 | 122246267 | 6570924 | 1081520359035 |

For the resulting nonzero equation use
[the direct jet list bound](../../../ArkLib/Data/CodingTheory/ReedSolomon/ListDecodability/DirectJetList.lean),
specifically `exists_chain_directJetAgreementSolutions_finite_and_ncard_le`
and `directJetStageCharge_sum_le_commonOrderSum`.
The code dimension is $D_0-u+1\le t\le n'$,
the common parameter is $D_0+1>3$, and $p>\max(D_0,v)$. Each
[incidence factor](../../../ArkLib/ToMathlib/Combinatorics/Enumerative/IncidenceProduct.lean)
is at most
$$
 \frac{n'-D_0+u}{t-D_0+u}
 \le\frac{n-t+s+2u}{t-D_0+u}
 \le\frac{n-t+s}{t-D_0},
$$
where $n-t+s\ge2(t-D_0)$ in all four rows. Hence the charge per
line is at most
$$
 J=\left\lceil
 \left(\frac{n-t+s}{t-D_0}\right)^3
 \sum_{i=1}^v i(1+2(D_0+1)(i-1))^3\right\rceil .
$$

The [integer replay](../../../scripts/probes/list_deformation_line.py)
checks the following bounds $aJ+a(\lfloor(L-1)/D_0\rfloor+a)$
on a noncollinear configuration.

| $q$ | Population at most |
|---:|---:|
| 2 | 587159254820283838139206824553598249 |
| 4 | 4014772845061486094554890145477261608 |
| 8 | 49187842823477783002397812078096103058 |
| 16 | 151892315237645836220999313313691472009 |

All are below $\lfloor P_{\rm BLS}/2^{128}\rfloor$. This contradicts
the assumed list size and proves collinearity. The first coordinates
are distinct, so the line is the graph of a rational affine map.
The proof uses the written interpolation arguments and exact checks
above together with the scalar incidence theorem.

## The syndrome intersection

Return to the full marks. Put $J_i=\Omega\setminus S_i$,
$C_0=\bigcap_i J_i$, $H=\gcd_{i>1}(f_i-f_1)$ and
$P_i=(f_i-f_1)/H$, including $P_1=0$.
For $E\subseteq\Omega$ write $Z_E=\prod_{x\in E}(X-x)$.
Let $T$ consist of sites with unequal $P_i$ values among marked rows.
Then $Z_T\mid H$. Put $Q_i=Z_TP_i$ and
$\rho=\max_i\deg Q_i\le D_0$.

Fix $D_0\le d\le D$. Subtracting the first row from each compatible
tuple of degree at most $d$ gives a tuple $R P_i$ by collinearity.
The gcd of the $P_i$ is one, so $R$ is polynomial. The marked
equalities hold precisely when $Z_T\mid R$. Thus all difference
tuples are $(U Q_i)_i$ with $\deg U\le d-\rho$.

Use the syndrome map of length $l=n-d-1$ with columns
$v_l(x)=(1,x,\ldots,x^{l-1})/Z_\Omega'(x)$. Its kernel consists
of evaluations of degree-at-most-$d$ polynomials by Lagrange
interpolation and the Vandermonde rank. Then
$$
 X_d=\bigcap_i\operatorname{span}\{v_l(x):x\in J_i\},\qquad
                   \dim X_d=|C_0|+d-\rho+1 .
$$
Indeed a word has syndrome in $X_d$ precisely when it can differ
from some degree-at-most-$d$ polynomial only on $J_i$, separately
for each $i$. The polynomial is unique since $|S_i|>d$.
Subtract the common first polynomial. The remaining word is
$U(x)y_x^*$ on covered sites, where $y_x^*$ is the common marked
value of the $Q_i$, and arbitrary on $C_0$. This parametrization
is injective on syndromes because zero syndrome forces the same
polynomial on every row, hence zero after normalization.

Equivalently, under the coefficient pairing the annihilator is
$$
\begin{aligned}
 X_d^\perp
 &=\sum_i Z_{J_i} F[X]_{<l-|J_i|}\\
 &=\left\{P\in F[X]_{<l}: Z_{C_0}\mid P,\
 \sum_{x\in\Omega}\frac{y_x^*x^jP(x)}{Z_\Omega'(x)}=0
                  \quad(0\le j\le d-\rho)\right\},
\end{aligned}
$$
taking $y^*=0$ on common misses. The dimension increases by one
per degree throughout the indicated interval. A single direction
and its polynomial multiples can account for this entire increase.
