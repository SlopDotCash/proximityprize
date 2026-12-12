# Count the prolonged derivative in the same degree budget

For every prime $p\ge P_{\rm BLS}$, any injective grid of length
$n=2^{30}$ and every positive width, the written argument below gives
the following bounds on first failure at MCA tolerance $2^{-128}$.

| Rate | Required agreement | First failure at least | Gain over [separate degree caps](mca-fixed-scalar-tangents.md) |
|---|---:|---:|---:|
| 1/2 | 732,837,766 | **340,904,059** | 23,308 |
| 1/4 | 489,145,075 | **584,596,750** | 18,086 |
| 1/8 | 327,019,032 | **746,722,793** | 6,727 |
| 1/16 | 219,655,421 | **854,086,404** | 3,069 |

The [integer verifier](../../../scripts/probes/probe_mca_toric_graph.py)
checks 16 interpolation surpluses and four exact budget inequalities.
The geometric proof has no Lean verification yet. These are lower
bounds on the first failure, with no matching failure at the next step.

## Why include the new derivative in the original grading?

The [prolonged graph](mca-prolonged-jets.md) uses an extra variable
$R$ to stand for the third derivative. The graph equation is linear
in $R$. Counting it in a separate projective line gives the same
allowance to the coefficient of $R$ and to the constant part. But the
coefficient of $R$ is a partial derivative in $U_2$. It has lost one
jet factor and two units of derivative index. Every subsequent Taylor
equation inherits these savings. For example, a term containing $R$
cannot also use all the allowed powers of $U_2$.

A first refinement is to keep the smaller supports of the two graph
equations in a product compactification. We can go further by
charging every occurrence of $R$ against the original scalar, message
and index limits. The new ingredient in this calculation is the
simultaneous use of these gradings for the graph and all three Taylor
cuts. The toric volume formula is standard. I make no general priority
claim about weighted prolongation or mixed volumes.

## 1. Interpolation and factor selection

Use the [contact rank and support caps](mca-prolonged-jets.md#1-interpolation-with-one-more-exponent-constraint)
on the four profiles per rate in the verifier, then the
[strict-factor allocation](mca-fixed-scalar-tangents.md#1-selecting-a-factor-with-strict-degree-slack).
For each bad scalar choose one witnessing polynomial $P$ and take
$K=\mathbb F_p(X)$ as in those arguments. Write $(H,v,W,l)$ for the
coordinatewise minima of the scalar height, total jet degree, jet
index and exponent of $U_2$. In the regular order-two case let $G$
be the squarefree product of the common order-two factors. It is a
divisor of every interpolant over $K$. Weight degrees of nonzero
polynomials add on products. In particular the scalar degree **plus**
total jet degree is bounded by $H$ on every monomial of $G$. This
combined cap is present already in the interpolation source.

Use five exponent coordinates $(c,b_0,b_1,b_2,b_3)$ corresponding to
$(Z,U_0,U_1,U_2,R)$. Define $D(h,v,w,a,b)$ in the nonnegative orthant by
$$
 \begin{aligned}
        t&=b_0+b_1+b_2+b_3, & c+t&\le h, &t&\le v,\\
        b_1+2b_2+3b_3&\le w, & b_2+2b_3&\le a, &b_3&\le b.
 \end{aligned}
$$
We use three polytopes
$$
 Q_0=D(H,v,W,l,0),\quad Q_1=D(H,v,W+1,l+1,1),\quad
 L=D(H-1,v-1,W-1,l,1).
$$
The graph equations have supports in $Q_0,Q_1$ respectively. In fact
they are $G=0$ and $D_0G=0$ with
$$
 D_0=\partial_X+U_1\partial_{U_0}+U_2\partial_{U_1}
                 +R\partial_{U_2}.
$$
This derivation increases the two weighted jet indices by at most one
each and preserves the two total degree caps.

## 2. Support of the Taylor equations

Put $S=G_{U_2}$, $J=D_0^2G$, $T=S D_0-J\partial_R$. Work on the
open set $S\ne0$. Along a polynomial witness the fourth derivative
is $-J/S$, so successive derivatives of order $3+i$ have the form
$M_i/S^i$, where
$$
                M_0=R,\qquad M_{i+1}=T M_i-iM_iD_0 S.
$$
For each term the change in the five upper bounds, in the order
$(c+t,t,b_1+2b_2+3b_3,b_2+2b_3,b_3)$, is at most
$(H-1,v-1,W-1,l,1)$. For $S D_0$ and multiplication by $D_0 S$
use the loss $(1,1,2,1,0)$ in differentiating $G$ in $U_2$.
For $J\partial_R$ use the growth $(0,0,2,2,2)$ for $J$ relative to
$G$ and the loss $(1,1,3,2,1)$ in differentiating in $R$.
The initial monomial $R$ belongs to $L$, so $M_i$ has support in
$(i+1)L$. In particular the Taylor cuts of orders $k,k+1,k+2$
are all sections of $kL$.

## 3. A compactification that retains zero coordinates

For $h>v>w>2a$ and $a>2b>0$ the polytopes have a common normal fan.
Indeed choose consecutively
$$
 0\le z=b_3\le b,\quad 0\le u=b_2\le a-2z,\quad
 0\le y=b_1\le w-3z-2u,\quad
 0\le b_0\le v-z-u-y,\quad 0\le c\le h-t.
$$
Each upper endpoint is strictly positive on the preceding ranges.
Every vertex chooses a lower or upper endpoint at each step, giving
integral vertices depending linearly on the bounds, with fixed active
facet normals. Minkowski sums add the bounds. At $b=0$ use continuity
or collapse the first interval. The support function remains linear
on each cone of the same fan, although its own fan may be coarser.
The explicit profiles put $L,Q_1$ in the strict chamber and $Q_0$
on this face.

Use the projective toric variety for the fan of $L$. We use the
same letters for the globally generated Cartier divisor classes.
The cone at the origin gives the affine chart $\mathbb A^5$, since
its inward edge directions are the coordinate axes. Thus zero jet
values and the scalar zero remain in the count. The monomials of
$L$ include constants and all individual variables. The corresponding
projective map embeds this affine chart. By the projection formula,
degrees there, computed on closures, are the intersection degrees
against powers of $L$.

For clarity, every lattice point in $mL$ is a sum of $m$ lattice
points in $L$ for each positive integer $m$. Distribute its coordinates
among the copies in the interval order above. At each step the remaining
capacities are nonnegative integers. Their sum is the upper endpoint
for the dilated bounds since the formulas are linear in those bounds
and in the preceding coordinates. Any integer up to that sum can be
distributed greedily. This proves that the Taylor sections in $kL$
can also be cut by degree-$k$ forms in the projective coordinates.

Retain the components of $G=0$ meeting $S\ne0$. The divisor of its
section of $Q_0$ contains their closures with at least unit multiplicity.
The second equation cuts properly on each retained component, since
it is linear in the free variable $R$ with coefficient $S$. Its
divisor contains the graph closure. Other components can be dropped
at each step because the remaining classes are globally generated,
so their intersections with effective cycles have nonnegative degree.
It follows that the total graph degree is at most
$$
                      C=L^3 Q_0 Q_1 .
$$
This estimate is for arbitrary received words, without a generic
choice of coefficients.

Apply the [rank and curve argument](mca-fixed-scalar-tangents.md#4-if-the-last-equation-vanishes-along-a-curve)
on the regular graph. The first two Taylor cuts are proper at the
selected points. The last either cuts properly or the curve carries
a single affine family of messages. In the latter case its degree
is at least $H-1$ if the scalar varies, by cutting with $H-1$
distinct scalar factors as one section of $L$. The verifier checks
$k(H-1)\ge n-A+1$ for the affine-family count. A constant scalar
gives at most one selected point. The regular contribution is at
most $Ck^3$.

## 4. Exact evaluation

The [toric intersection formula of Burgos Gil, Philippon and Sombra](https://www.numdam.org/item/AST_2014__360__R1_0.pdf#page=98)
identifies mixed intersections with normalized mixed volumes. In the
slice $b_3=0$, direct integration of the scalar interval and then
the $b_0,b_1,b_2$ intervals gives the four-dimensional normalized volume
$$
 F(h,v,w,a)=12 a(w-a)\big[h(2v-w)-v^2\big]+w^4-(w-a)^4-a^4 .
$$
For example the scalar cap removes $12$ times the integral of
$v^2-(y+u)^2$ over $0\le u\le a,\ 0\le y\le w-2u$ from the
volume with an independent scalar interval. The five-dimensional
normalized volume is therefore
$$
    V(h,v,w,a,b)=5\int_0^b F(h-z,v-z,w-3z,a-2z)\,dz.
$$
The integrand is quartic, so the closed five-point Newton–Cotes
formula evaluates the integral exactly. Polarize this homogeneous
polynomial of degree five to obtain
$$
 C=\frac1{120}\sum_{i=0}^3\sum_{j,r=0}^1
 (-1)^{5-i-j-r}\binom3i V(iL+jQ_0+rQ_1).
$$
Here the argument of $V$ denotes the five bounds of the sum.

Finally add the unchanged lower-dimensional costs from the
[graph proof](mca-prolonged-jets.md#3-the-last-component-and-the-final-count).
For $\theta=kn/A$, the verifier checks
$$
 Ck^3+4H+(v+4)D_-(2\theta)^2+H_1+(v+1)D_+(2\theta)^2
          \le \lfloor P_{\rm BLS}/2^{128}\rfloor .
$$
All comparisons are on exact rational numbers. The fixed-scalar
rank argument still supplies the proper cuts. Mixed volume alone
would not justify them.
