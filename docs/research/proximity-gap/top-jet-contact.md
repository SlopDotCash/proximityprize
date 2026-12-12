# A top-weight contact bound at every jet order

A single coefficient can limit the contact of the whole equation.
This is useful because a bivariate coefficient can be factored and
its zeros can be counted even when the entire differential equation
is difficult to analyze. The key is to look at each homogeneous
piece **after** translating by the received value. This retains
the information about that value in the coefficient of the zero
slot. Maximizing the jet degree first would lose that information.

## Statement

Take an equation $G(X,Y_0,\ldots,Y_s)$ over a field, of maximum
derivative weight $W$ (weight $i$ on $Y_i$) and last degree at
most $q$. Suppose $s\ge2$. At site $(a,y)$ write $g$ for the order
in $T$ after the substitution
$$
 X=a+T,\quad Y_0=y+TZ_0,\qquad Y_i=Z_{i-1}+TZ_i\quad(1\le i\le s).
$$
Choose **any** positive-slot monomial of weight $W$ with nonzero
coefficient $B(X,Y_0)$ in $G$. Let $r$ be its length, and define
$$
 h=\max\left(\left\lceil W/s\right\rceil,
             \left\lceil(W-q)/(s-1)\right\rceil\right),\qquad
 \nu_2(B)=\min_{[T^bU^j]B(a+T,y+U)\ne0}(2b+j).
$$
Then
$$
                          g\le r-h+\nu_2(B).                  \tag{1}
$$
Here $r\ge h$ by the two elementary weight bounds. For $s=1$
the same conclusion with $h=W$ follows from the interval rule
in the proof below.

## Why two units of contact cost one power of the site parameter

Fix a term in the minimum. After translation, group the input by
total jet degree $t$ and weight minus coefficient exponent $y'$.
Our term belongs to $t=r+j,\ y'=W-b$. Different groups have
disjoint outputs since the same two output indices are $t,y'-t$.

In this group use $H_i=T^iY_i$ for the translated variables and
$V_i=\sum_{j'=0}^i(-1)^{j'}H_{j'}$, with common factor $T^{-y'}$.
The group has $H$-weights at least $W-b$ and $V$-weights at least
$g+y'-t$ since $V_i$ substitutes to $(-1)^iT^{i+1}Z_i$.
Both weights are bounded above by $W$. Set
$$
 M=\max(0,g+y'-t),\qquad l=W-M.
$$
The nonzero group lies in the kernel of projection from the
$V$-band $[M,W]$ onto $H$-weights below $W-b$. By the
[weighted evaluation theorem and the two projections](all-order-taylor.md)
the compressed set must therefore have an index $e$ of weight
$p\ge W-b$. This also covers $W-b\le0$.

Write $D_i=\sum_{j'\ge i}e_{j'}$, so $p=\sum_iD_i$, and put
$z=W-p$. The compression tests in that theorem give
$\sum_i a_i\le z\le b$, $a_s=0$, $D_s=e_s\le\min(l,q)$ and
$$
 D_i\le l+(s-i-1)a_i+\min(a_i,q-e_s) \qquad (1\le i<s).
$$
Indeed the omitted suffix sum on the left is nonnegative.
Using $\min(a_i,q-e_s)\le a_i$ and summing gives
$W\le sl+(s-1)z+z\le s(l+b)$. For the second estimate use
$\min(a_1,q-e_s)\le q-e_s$ and bound all other coefficients of
$a_i$ by $s-2$. Adding $e_s$ back gives
$W\le (s-1)(l+b)+q$. When $s=1$ the interval rule simply gives
$p\le l$. In all cases $h\le l+b\le t+2b-g$, proving (1).

## Two applications and the formal boundary

* At $s=4$, $W=12$, $q=2$ one gets $g\le r-4+\nu_2(B)$.
  This works even when $B$ has repeated factors. For general
  $W,q$ and a primitive equation of total jet degree at most $d$
  one also has $g\le d+W$. Indeed some translated term has
  coefficient exponent zero, so its group has $y'\ge0$.
* Restrict to the top homogeneous part of total jet degree $t$,
  taking $W$ to mean the maximum weight within that part. It
  separately has order at least $g$. For a nonzero top-weight
  coefficient $B_0(X)$ of a full monomial, (1) becomes
  $g\le t-h+2\operatorname{ord}_a B_0$.
  Thus any $A$ sites with distinct abscissas have total contact
  at most $(t-h)A+2\deg B_0$. The [half-rate calculation](stronger-half.md)
  gives a second proof at $t=10$, $W\in\{8,9\}$ and $q=1$.

[TopJetContact.lean](../../../ArkLib/Research/ProximityGap/Frontier/TopJetContact.lean)
checks the two uses of the finite sum estimate via `band_bound`
given suffix inequalities. For order four it also checks the
individual promotion estimate and the divisibility of a coefficient
once the column divisibilities of the triangular basis are supplied.
The rank theorem and its connection to the polynomial substitutions
above are written inputs.

## Sharpness of the factor two in the coefficient estimate

At site $(0,0)$ take
$$
 G=Y_0^6Y_3Y_4(Y_0Y_1-XY_1^2+XY_0Y_2)+X^9.
$$
The parentheses become $T^3(Z_0Z_2-Z_1^2)$, so the contact is
exactly nine. The homogeneous part of degree ten has weight nine
and last degree one. The coefficient of $Y_0^6Y_1^2Y_3Y_4$
is $-X$, of order one. The bound gives $7+2=9$, while charging
only one unit for each zero would give eight.
