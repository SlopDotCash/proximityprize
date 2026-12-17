# Two perturbations of the Taylor base locus

At the final half-rate factor with $(d,w,q)=(15,8,1)$ we can
use the ordinary two-cap Taylor count regardless of the graded
degree. The [ungraded base-point construction](taylor-base-points.md)
gives 2,860 simple points at degree fifteen. Two additional terms
raise the lower bound to **3,035**. This removes the separate
Graded linear deletion at that cell in the
[cubic variation calculation](cubic-variation.md).

## The endpoint

Use the notation $(x,u,v,z,t)=(Y_0,Y_1,Y_2,Y_3,Y_4)$ of
[Taylor base points](taylor-base-points.md#a-deformation-with-many-base-points).
Take $p_S,p_H,p_R,p_B$ monic of degrees $13,11,9,12$ respectively
with simple, mutually disjoint, nonzero roots. Take $\lambda,\epsilon,
\delta$ algebraically independent over the algebraically closed field
of definition. Passing to this larger field retains all original
targets. Use
$$
\begin{aligned}
 S_*&=p_S(x)(t-1)+\delta v^2, &
 H_*&=p_H(x)(v^4-t^2+\epsilon z^2),\\
 R_*&=p_R(x)(u^5-1), &
 B_*&=p_B(x)(z^3-t^2),\\
 C_*&=x^{14}+u^5+v^2+vz+\lambda .
\end{aligned}
$$
The two additional terms have respective (total, derivative weight)
pairs $(2,4)$ and $(13,6)$, within $(14,4)$ and $(15,8)$.
The ordinary two-cap argument allows the second endpoint to have
higher last-slot degree than the original equation. Only the fixed
Taylor numerator presentations and caps are used in the deformation.

At $\epsilon=\delta=0$ keep the simple points of the original
calculation for which neither $p_H$ nor $p_B$ vanishes. They number
$$
 60\cdot14+70\cdot13+60\cdot9=2290.
$$
The three classes have respectively no zero multiplier, $p_S=0$,
and $p_R=0$. Lift them first in $\epsilon$ with $\delta=0$, then
in $\delta$. As in the original proof, a simple point lifts by the
invertible Jacobian and remains simple. The lift is algebraic over
the rational parameter field since it is a smooth point of local
dimension zero. Nonzero multipliers remain nonzero.

## The $p_B$ fibres

Set $\delta=0$ and fix a root $x$ of $p_B$. The other three
multipliers are nonzero. Then $t=1$ and $u^5=1$. Put
$c=x^{14}+1+\lambda$. The equation $C_*=0$ implies $v\ne0$
and determines $z=-(v^2+c)/v$. The remaining equation is
$$
 V^3-V+\epsilon(V+c)^2=0,\qquad V=v^2 .
$$
At $\epsilon=0$ this cubic has three simple roots, so it stays
separable. Its constant term is now nonzero, giving six distinct
nonzero values of $v$. None has $z^3=1$, since this would fix
$z$ and then $v$ algebraically over the field without $\lambda$
by $v^4=1-\epsilon z^2$, contradicting $C_*=0$.
Thus $B_*$ cuts $x$ transversely. With $x$ fixed, the equations
for $t,u,z$ are simple in those variables, and the reduced equation
has simple roots in $v$. This gives $12\cdot5\cdot6=360$ further
simple points. Lift these in $\delta$ as well. All these points have
$p_H\ne0$.

## The $p_H$ fibres

Now fix a root $x$ of $p_H$ at the full endpoint. Again $u^5=1$.
Use the same formula for $c$. Put $\alpha=\delta/p_S(x)$.
Then $t=1-\alpha v^2$, $v\ne0$, $z=-(v^2+c)/v$, and $z^3=t^2$
becomes
$$
 v^3(1-\alpha v^2)^2+(v^2+c)^3=0 .
$$
Homogenize to degree seven. At $\alpha=0$ the binary form has a
simple point at infinity and six simple finite roots. Indeed the
finite equation factors into the three quadratics
$v^2+\zeta v+c$ with $\zeta^3=1$, which are separable and share
no root because $c$ is transcendental. Thus the binary discriminant
is nonzero. At the generic parameter the leading coefficient
$\alpha^2$ and the constant term $c^3$ are both nonzero, giving
seven simple nonzero roots.

No such point has $v^4-t^2+\epsilon z^2=0$. Otherwise
$(t^2-v^4)^3=\epsilon^3t^4$ with $t=1-\alpha v^2$, a nonzero
equation in $v$ independent of $\lambda$ (its constant term after
subtraction is $1-\epsilon^3$). Hence $v,t,z$ would all be algebraic
over the field without $\lambda$, contradicting $C_*=0$.
The equation $H_*$ therefore fixes $x$ transversely. The same
elimination argument gives an invertible Jacobian at all
$11\cdot5\cdot7=385$ points.

## Cost of the isolated solutions

The three collections are disjoint. The first two were distinct
before lifting in $\delta$, and $p_H$ is nonzero on both collections
after lifting. We have at least $2290+360+385=3035$ simple points.
Use this endpoint in the
[simultaneous interpolation of local jets](taylor-base-points.md#simultaneous-interpolation-of-local-jets).
No extra degree constraint is imposed. At $(15,8)$ the two-cap
coefficient is $T(15,8)=164875/72$. Hence the isolated count is
at most
$$
 \frac{164875}{72} k^4-\frac{3035}{6}(k-3)^4 .
$$
At $k=2^{29}$ this rounds up to
$148216999375529504273188456318288195117$.
All other isolated cells can keep their existing estimates. For
this cell use the same low-contact Light test and the isolated
estimate above at high contact, for every graded degree.

## Half-rate consequence

For every prime at least the BLS scalar prime, every injective grid of
$n=2^{30}$ sites and every positive interleaving width, put $k=2^{29}$
and $D=k-1$. At most $\lfloor p/2^{128}\rfloor$ words can agree with
a common centre on at least **723,317,999** sites each. This gives
**350,423,825 safe errors** and first failure at least **350,423,826**.
The increase over [cubic variation](cubic-variation.md#half-rate-application)
is **23,384** errors. This is a written proof with exact arithmetic checks.

Use the [half-rate calculation](half-cuts.md) at $A=723317999$ with
the existing Primary and Light supports. Replace the other supports
as follows. The Graded linear support is no longer needed.

| Support | $m$ | $W$ | $v$ | $c$ | Cap on $3t+2x$ |
|---|---:|---:|---:|---:|---:|
| Middle | 16000 | 11584 | 21568 | 1520 | 75536 |
| Linear | 64000 | 46336 | 86272 | 8544 | 302144 |
| Quadratic | 450000 | 322767 | 606600 | 41400 | 2121750 |

The primary cutoff $1679364630854$ has surplus $2728178936106717441546$.
Use the [earlier deletion tests](half-cuts.md#which-factors-are-removed)
with $\gamma=A-D+4=186447092$, subject to the following changes.

* At last degree one and weights four through nine the degree caps
  for retained factors are now $39,39,39,23,15,9$. Middle already
  handles degrees at least 40. For the remaining cases use Linear at
  $(24,7,1),(16,8,1),(10,9,1),(3,10,1)$ by monotonicity. Each
  additional retained cell at weights four through seven has
  $T(d,w)(k+4)^4$ below the new isolated cost, checked directly over
  the full added range. Keep Light for low contact and the earlier
  estimates for the other high-contact cells.
* At weight eight and last degree two use
  [the cubic discriminant estimate](cubic-discriminant.md).
  Keep Middle for the frequency argument and for small excess
  $e\le e_*=296705812$. For the remaining tests use Quadratic at
  $(12,8,2)$ with graded lower bound 40 and pairs (contact allowance,
  degree excess) equal to $(185447092,296705812)$ and
  $(186447092,536870911)$. The latter covers degree at least thirteen
  with graded degree at least 40 because the excess is $D$. Lower
  graded degree forces the ordinate degree of the leading coefficient
  to be at most nine. There is one exceptional reserve per deletion
  since the product chooses the branch.

Use the same [differential cut charges](half-cuts.md#charges) with
aggregate caps $(39,11)$ for Linear and $(93,8)$ for Quadratic.
The new isolated cost dominates all other retained cells.
Including the exceptional reserve, the rounded total is
$153966628851156253812205295707393920897$, leaving
$128558770802402616616858819507603588$ below the BLS budget.
The [integer verifier](../../../scripts/probes/fourth_order_lists/perturbed_half.py)
checks the discriminant certificate, the primary support, all 14
auxiliary comparisons, the isolated counts and the total.
At $A-1$ the final Quadratic comparison has negative margin for
these supports. This only limits the displayed certificate.
The exact first failure remains unknown.
