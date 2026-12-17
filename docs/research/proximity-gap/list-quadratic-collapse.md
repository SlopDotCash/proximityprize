# How much denominator can a quadratic transformation save?

## A scalar consequence on nineteen messages

Take an odd field $K$, an arbitrary set of $n$ distinct sites,
one word, and $m$ distinct scalar polynomials of degree below $k$.
Mark $t$ hits per polynomial, allowing extra hits. Write $T_i$
for the marked sets and translate by the first polynomial so
that $f_1=0$. Let $D=\max_i\deg f_i$ after translation.

One way to try to escape the [moving line](list-moving-plane.md)
is to create a second coordinate by a common quadratic operation.
We need to preserve the marked hits even where the denominator
vanishes. There is an exact criterion, and also an obstruction
which already works with **nineteen** messages. At $n=8k$ and
$t\ge 9k/4$ there is **no** common quadratic
$$
 g_i=a(X)f_i^2+b(X)f_i+c(X),\qquad 0\ne a\in K(X),\quad b,c\in K(X),
$$
giving polynomials of degree below $k$ agreeing with any second
word on their respective marked sets. This includes cancellations
at infinity.
No smoothness of the sites is needed.

For an unordered pair $e=ij$ put
$$
 R_e=\frac{f_i-f_j}{\prod_{x\in T_i\cap T_j}(X-x)},\qquad
 A_e=f_i+f_j .
$$
Use monic gcd and lcm and form
$$
 W=\gcd_{e,e'}\big(
        \operatorname{lcm}(R_e,R_{e'})(A_e-A_{e'})
               \big),\qquad h=\deg W .
$$
For $m\ge3$ some generator is nonzero by comparing pairs sharing
one index. The lcm matters here. Using a product would add the
orders whereas the compatibility of two congruences uses their
maximum after the marked roots are removed.

**Theorem.** For every $0\le\lambda\le1/3$ with
$m\lambda^2\ge1$,
$$
 \boxed{(m-1)(D-h/2)+t
 \ \ge\ m\big(2\lambda t-\lambda^2(n+h/2)\big).} \tag{1}
$$
In particular
$$
 n=8k,\quad t\ge9k/4,\quad m\ge19
 \quad\Longrightarrow\quad h\le2D-k . \tag{2}
$$
At the proposed eighth-rate level $t=17k/16$, $n=8k$,
$m\ge2^{126}$, the same bound gives $h<1.7461 k$ using
$\lambda=1/8$. This last estimate still permits a quadratic
transformation at the actual target.

## 1. Why this polynomial is the right one

Given any monic polynomial $H$, there exists a polynomial $A$
such that
$$
 g_i=(f_i^2-Af_i)/H
$$
are polynomials agreeing with a second word on all the marked
sets exactly when $H\mid W$. In this assertion there is no degree
restriction on $g_i$. Indeed the necessary and sufficient
conditions are
$$
 H\mid R_e(A_e-A)\quad\text{for every }e. \tag{3}
$$
The pairs with index 1 ensure polynomiality. The other pairs
express agreement after division, also at roots of $H$.
At a root of $H$ of order $w$, the required precision for $A$
on pair $e$ is $(w-\operatorname{ord} R_e)_+$. Two prescriptions
are consistent exactly when their difference vanishes to the
smaller of the two precisions. This is the lcm criterion in
the definition of $W$. The polynomial Chinese remainder theorem
combines the prescriptions with $\deg A<\deg H$, taking $A=0$
if $H=1$.

If $h>2D-k$ then $H=W$ works with every $\deg g_i<k$.
For a successful lift any three columns $(1,f_i,g_i)$ have
nonzero determinant by the Vandermonde formula divided by $H$.
The converse issue is subtler. A small denominator could still
work if there were cancellation in the top degree. Section 4
counts this cancellation at infinity.

## 2. A local pair inequality

Work over an algebraic closure. At a finite point $x$, let
$w=\operatorname{ord}_x W$ and let $\alpha$ be the fraction of
marked rows there, zero outside the grid. Write
$d_{ij}=\operatorname{ord}_x(f_i-f_j)$ and let $E$ denote the
average of $d_{ij}$ over ordered **distinct** pairs. We prove
$$
 (m-1)E\ge (m-1)w/2+
     m\big(2\lambda\alpha-\lambda^2(1+w/2)\big)-\alpha . \tag{4}
$$
Outside the grid the $-m\lambda^2$ constant can be omitted.

If $w=0$, pairs of marked rows give
$(m-1)E\ge m\alpha^2-\alpha$, which suffices by completing
the square. Outside the grid we just use nonnegativity.

Suppose $w>0$. Choose $A$ by (3) for $H=W$ and write
$z_i=f_i-A/2$, $c=\min_i\operatorname{ord}_x z_i$ with the
usual infinite order for zero. Equation (3) says
$$
 \operatorname{ord}_x(z_i^2-z_j^2)\ge
 w+\mathbf 1_{x\in T_i\cap T_j}. \tag{5}
$$
Thus any splitting into two signs costs pairwise coincidence.
Two classes of total size $a$ give at least $a^2/2-a$ ordered
pairs within classes.

**Case $2c<w$.** Every $z_i$ has order $c$ and the leading
coefficients equal one fixed value up to sign. Every pair has
$d_{ij}\ge c$. Within a sign the sum $z_i+z_j$ has order exactly
$c$, so $d_{ij}\ge w-c$ plus one for a pair of marked rows.
When $c=0$ all marked rows are in the same class by agreement,
giving
$$
 (m-1)E\ge(m/2-1)w+m\alpha^2-\alpha.
$$
This exceeds or equals (4) by $m\lambda^2\ge1$ and
$m(\alpha-\lambda)^2\ge0$. When $c\ge1$, use instead
$$
 (m-1)E\ge(m-1)c+(m/2-1)(w-2c)+m\alpha^2/2-\alpha .
$$
The surplus over (4) is
$$
 \tfrac m2(\alpha-2\lambda)^2+(c-1)
     +\tfrac12(w-2)(m\lambda^2-1)\ge0 .
$$

**Case $2c\ge w$ and $w$ even.** Every pair has order at least
$w/2$. Among the marked rows the coefficient at order $w/2$
takes at most two values by (5). Pairs with the same coefficient
gain one order. This gives exactly the preceding lower bound
with $c$ replaced by $w/2$, also sufficient.

**Case $2c\ge w$ and $w$ odd.** Every pair has order at least
$(w+1)/2$. The right side of (4) increases with $\alpha$ and,
after subtracting $(m-1)w/2$, is largest at $\alpha=1,w=1$.
The needed inequality follows from
$2\lambda-3\lambda^2/2\le1/2$ for $\lambda\le1/3$.

In every case outside the grid, where $\alpha=0$, the basic
two-class bound alone gives
$(m-1)E\ge(m-1)w/2-w/2$, sufficient even with the constant
omitted since $m\lambda^2\ge1$.

## 3. Summation and the cutoff

Sum (4) over the grid and the other roots of $W$. Each pair
contributes at most $D$ to the sum of its orders, and the sum
of the $\alpha$ is $t$. This proves (1).

Take $\lambda=1/4$. If $h>2D-k$, the left side of (1) minus
the right side decreases strictly as $h$ increases. It also
decreases with $t$ for $m\ge19$. Replace $h$ by $2D-k$ and $t$
by $9k/4$. Then use $D<k$ to get
$$
 (m-1)k/2+9k/4 > m(9k/8-8.5k/16)=19mk/32 .
$$
This requires $56>3m$, impossible. Thus (2) follows. It also
implies the weaker conclusion $2D\ge k$.

A finite point outside the union of the marked sets with at most two distinct predictions supplies
a root of $W$. Every pair either has equal predictions or has the
same sum as every other unequal pair. At a marked site this
still works if the marked predictions have a common first
derivative. A point with only one prediction always contributes,
by the difference of the pair sums. If this point is unmarked,
the lcm supplies another order. These statements are consequences
of the gcd formula, including for points outside the physical grid.

## 4. Arbitrary rational coefficients

Assume a quadratic transformation as in the introduction exists.
Translating all the $f_i$ by the same polynomial changes the lower
two coefficients only. Work at each point of the projective line
over the algebraic closure. At a finite point use $F_i=f_i$,
$G_i=g_i$ and coefficients $a_x=a$, $b_x=b$. At infinity, in
parameter $u=1/X$, use
$$
 F_i=u^D f_i(1/u),\quad G_i=u^{k-1}g_i(1/u),\quad
 a_\infty=u^{k-1-2D}a(1/u),\quad
 b_\infty=u^{k-1-D}b(1/u).
$$
In both charts the sections $F_i,G_i$ are regular. Define
$w_x=\max(0,-\operatorname{ord}_x a_x)$ and $h'=\sum_x w_x$.
Since a nonzero rational function has divisor of degree zero,
$$
 h'\ge-\sum_x \operatorname{ord}_x a_x=2D-k+1.
$$

For $w=w_x>0$, factoring $G_i-G_j$ gives
$$
 \operatorname{ord}_x(F_i-F_j)+
 \operatorname{ord}_x(F_i+F_j+b_x/a_x)
 \ge w+\mathbf 1_{x\in T_i\cap T_j}.
$$
If $b_x/a_x$ is regular, use $z_i=F_i+b_x/(2a_x)$ in (5).
If it has a pole, the second order is negative and every pair
has first order at least $w$ plus the marked indicator. The plain
bound for $w=0$ therefore gains at least $(m-1)w$, more than
enough for (4). Infinity lies outside the grid. Where $w=0$
there is no condition to check beyond the original agreements.

Now $\sum_x\operatorname{ord}_x(F_i-F_j)=D$ for every pair.
Summation gives (1) with $h'$ in place of $h$. The argument of
Section 3 gives $h'\le2D-k$ for $n=8k$, $t\ge9k/4$ and $m\ge19$.
This contradicts the projective lower bound.

## Checks

The [replay](../../../scripts/probes/probe_list_quadratic_collapse.py)
tests the lcm formula against 1500 direct congruence searches with
three Taylor coefficients over $\mathbb F_3$, checks 60380 local
class counts for nineteen rows and verifies the eighth-rate
comparison. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListQuadraticCollapse.lean)
addresses the pair inequalities and the final numerical
contradiction. The valuation arguments and the polynomial Chinese
remainder step are written proofs.
