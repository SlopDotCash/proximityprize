# Discrete curvature and a rational tilt for graded orders

The [weighted half-rate comparison](weighted-curvature.md) uses a
bound on the increase in total rank when one chooses integer
orders adapted to the tight words. The same hypotheses give a
smaller rank debit
$$
 Pn\left(9l^2V_0/14+l/20+15/8\right)
$$
in place of $Pn(9l^2V_0/14+l/10)$. The alternative is stronger
when $l>75/2$. It preserves the common hit cutoff. Both bounds
follow from the same discrete sum, and there is a choice of
integer orders using a ratio of energies without any square root.

## Spaced bends

For a finite set of points $x_i\ge0$ separated pairwise by at
least $h>0$, and $u\ge0$, put $B(u)=\sum_i(u-x_i)_+$.
For $a\ge1/2$ and $v\ge0$ suppose
$$
 2t\le t^2+2(at+v) \qquad(t\ge0).
$$
Then
$$
 B(u)\le u^2/(2h)+au+hv .
$$
For $u\le h$ only one term can be positive, so apply the
hypothesis at $t=u/h$. Otherwise remove the smallest point,
bounding its contribution by $u$. Subtract $h$ from all remaining
points and apply induction at $u-h$. The difference between the
target and the bound so obtained is $h(a-1/2)\ge0$. The two
choices $(a,v)=(1,0),(1/2,1/8)$ follow respectively from
$t^2\ge0$ and $(t-1/2)^2\ge0$.

For $R(m)=\sum_i(m-\lambda_i)_+$ subtract the linear
approximation using the left slope $\#\{i:\lambda_i<m\}$.
At shift $z\ge0$ the remainder is $B(z)$ on the points
$\lambda_i-m$ with $\lambda_i\ge m$. For $z\le0$ use
$B(-z)$ on $m-\lambda_i$ with $\lambda_i<m$.

Fix a positive tuple $(i,j,a_3,r)$ in the
[triangular test](triangular-contact.md#formula). Set
$x=i+j+a_3+r$, $G=C-5x$, $c'=c-r$ and $H=\lfloor(G-3b)/2\rfloor$.
The ungraded maximum promotion $\delta_0(b)$ increases weakly in
$b$, since the test changes only by relaxing the bound on $u$.
The grade further requires $u\le H$, equivalent to
$\delta\le 3H+\min(H,c')$. The accepted promotions form an
initial segment since $u$ increases by at most one per step and
the other tests are monotone. Thus
$$
 \lambda(b)=\min\{b+\delta_0(b),\ b+3H+\min(H,c')\}.
$$
Take the first branch at ties. Its values are spaced by at least
one. For the second branch, increasing $b$ by two lowers $H$ by
three and hence the order by at least seven. Split by parity and
apply the bound at spacings $1,7,7$. Summing over the $P$ tuples
gives for every real shift
$$
 R(m+z)\le R(m)+zR'_-(m)+P(9z^2/14+3a|z|+15v).
$$

## Simultaneous orders

Use a nonempty family of sets of $A$ marked hits on $n$ sites.
Write $s=A/n$. Assume the site marginals of every distribution
have second moment at least $n(V_0+s^2)$ where
$0<V_0\le1/1000$. Let $p$ be the
[minimum-norm marginal vector](graded-hit-orders.md#choosing-one-order-at-each-site).
Then $E=\sum_x(p_x-s)^2\ge nV_0$ and on each marked set
$J$ one has $\sum_{x\in J}(p_x-s)\ge E$.

Take $l>0$, $ls\le m$ and set
$$
 L=l n V_0/E,\qquad z_x=L(p_x-s),\qquad m_x=\lfloor m+z_x\rfloor .
$$
Since $0<L\le l$, these orders are nonnegative. On each $J$
their sum is at least $(m-1)A+LE=(m-1)A+lnV_0$. The shifts
sum to zero and $\sum_x z_x^2=L^2E\le nl^2V_0$.
The inequality $60l|z|\le l^2+900z^2$ gives
$\sum_x|z_x|\le nl/30$. Monotonicity and the discrete bound now
give
$$
 \sum_x R(m_x)\le nR(m)+Pn(9l^2V_0/14+3al/30+15v).
$$

For $l=\operatorname{round}(7Z/(9P))$ the improvement after
division by $mZ$ is at least
$$
 \frac{7n(l/20-15/8)}{9m(l+1/2)} .
$$
At $n=2^{30}$ and $(m,l)=(320000,254856),(96000,76698)$
this exceeds 130 and 434 respectively. These are increases in
the weighted comparison margins. The [signed schedule](signed-half.md)
also requires the ordinary and signed comparisons, so this alone
does not raise the overall safety floor.

## Lean scope

* [GradedCurvature](../../../ArkLib/Research/ProximityGap/Frontier/GradedCurvature.lean)
  proves the spacing and one-tuple bend bound.
* [GradedRank](../../../ArkLib/Research/ProximityGap/Frontier/GradedRank.lean)
  sums over arbitrary tuple supports and sites.
* [GradedPromotion](../../../ArkLib/Research/ProximityGap/Frontier/GradedPromotion.lean)
  identifies the order function with the exact triangular test.
* [GradedWeighted](../../../ArkLib/Research/ProximityGap/Frontier/GradedWeighted.lean)
  uses [MinimumNormHits](../../../ArkLib/Research/ProximityGap/Frontier/MinimumNormHits.lean)
  to supply common natural orders and bound their rank sum.
* [GradedMatrix](../../../ArkLib/Research/ProximityGap/Frontier/GradedMatrix.lean)
  connects the actual fourth-order local constraint matrix via
  [the triangular rank theorem](../../../ArkLib/Research/ProximityGap/Frontier/TriangularLocalRank.lean)
  for $3V\le C$, taking $X(t)=\lfloor(C-3t)/2\rfloor$.
* [GradedCovariance](../../../ArkLib/Research/ProximityGap/Frontier/GradedCovariance.lean)
  proves the distribution estimate for the four quadratic bands
  at $A=723145000$ from the mark estimates below.
* [GradedAdaptive](../../../ArkLib/Research/ProximityGap/Frontier/GradedAdaptive.lean)
  combines these steps on the Adaptive support. It supplies both
  the common cutoff and the sum of actual local matrix rank bounds
  for one choice of natural orders.

## A direct square for the quadratic bands

Use the [quadratic mark estimates](split-covariance-half.md#mark-estimates-through-ordinate-degree-fourteen)
at the signed agreement count, with $h$ the upper end of the
ordinate band. Write $s=A/n$, $E=t_0$ and $v=\sum_i v_i$. Use
$v$ in place of the total content degree in the mark budgets.
This is valid since those budgets sum the pointwise content term
$5v_i/4$ directly. In the lower hit bound this replacement only
weakens the estimate. The inputs are
$$
 0\le w_i\le \min(23,5h/8+5v_i/4),\quad v_i\ge0,\quad U\le h,
$$
$$
 \sum_i w_i\le 3nU/8 +\min(3E/2,4E/3+n/12)+5v/4,
 \qquad
 \sum_{i\in J} w_i\ge175298407+265691536U+E+v-T
$$
for every selected set $J$. Averaging and subtracting the upper
estimate times $s$ gives
$$
 \sum_i(p_i-s)w_i\ge
 H+(1-5s/4)v,\quad
 H=175298407+265691536h+n/2-T-s(3nh/8+3n/4).
$$
Indeed use multipliers $6-8s,9s-6$ on the two budget inequalities,
so the coefficient of $E$ cancels. The remaining coefficient of
$U$ is negative. Put $b=5h/16$. The pointwise bound gives
$(w_i-b)^2\le b^2+115v_i/4$. Expand the nonnegative squares
$(p_i-s-t(w_i-b))^2$ and sum. Since $\sum_i(p_i-s)=0$, this gives
$$
 \sum_i(p_i-s)^2\ge
 2tH-nt^2b^2+\big(2t(1-5s/4)-115t^2/4\big)v .
$$
The coefficient of $v$ is nonnegative and the constant term is
strictly greater than $nV_0$ with the following rational witnesses.

| $h$ | $T$ | $10^5 V_0$ | $10^6 t$ |
|---:|---:|---:|---:|
| 11 | 17800000 | 61 | 7147 |
| 12 | 14000000 | 47 | 5610 |
| 13 | 11000000 | 38 | 4665 |
| 14 | 8000000 | 31 | 3917 |

The arithmetic of the production support counts, the derivation
of the mark inputs from the polynomial factorization, the global
quotient construction and population comparison remain separate.
