# Missed sites for a weight-twelve cubic

Fix an injective grid of $n=2^{30}$ sites and one received word over
a field $F$ of characteristic $p>2^{254}$, allowing scalar packing.
Put $k=2^{28}$, $D=k-1$, $A=474000000$. Let
$H\in F[X,Y_0,\ldots,Y_4]$ be primitive over $F[X]$ and irreducible
in the jets over $F(X)$, of total jet degree $14\le d\le17$,
derivative weight twelve and $Y_4$-degree three. Count polynomials
$f$ of degree at most $D$ with at least $A$ agreements whose Hasse
jets solve $H$ identically with $H_{Y_4}$ nonzero along the trajectory.
The last column below bounds this regular population for one such
factor. This also applies throughout $474260000$ through $474300000$
by selecting only $A$ hits. Singular solutions and other factors
require separate accounting.

## Contact paid even on a miss

Write $\Delta$ for the weighted degree of $H$ with weights
$1,D,D-1,\ldots,D-4$ on $X,Y_0,\ldots,Y_4$. Let $g_a$ be the
$T$-order of the forward substitution at the mark $y_a$,
$$
 X=a+T,\qquad Y_0=y_a+TU_0,\qquad Y_i=U_{i-1}+TU_i\quad(1\le i\le4).
$$
The leading coefficient $B=[Y_4^3]H$ lies in $F[X,Y_0]$ since the
three last factors exhaust the derivative weight. Remove at most
$d-3$ words with $B(X,f)=0$ identically, by the root bound over
$F(X)$. For every remaining word,
$\deg_X B(X,f)\le\Delta-3D+12$.

Fix any selection $I_f$ of $A$ hits per remaining word and set
$S=\{a:g_a\ge15\}$. At a hit the
[cubic variation lemma](cubic-variation.md#a-general-coefficient-lemma)
gives
$$
 \operatorname{ord}_a B(X,f)\ge g_a-2-\mathbf1_{a\in S}.
$$
Indeed the only positive jet monomial of weight twelve and length
at most three is $Y_4^3$, so $K_3=B$. Moreover
[maximal-weight divisibility](filtered-incidence.md#high-contact-on-the-quadratic-product)
gives $(Y_0-y_a)^{g_a}\mid B(a,Y_0)$. Since $\deg_{Y_0}B\le14$,
every site in $S$ forces the whole fibre polynomial to vanish.
Charging one zero at each site of $S\setminus I_f$ in addition to
the hit orders yields
$$
 h_f:=\sum_{a\in I_f}g_a
 \le\Delta-3D+12+2A+|I_f\cap S|-|S\setminus I_f|.             \tag{1}
$$

Put $\gamma=A-D+4$ and $U=42000000$. Split off the words with
$h_f\ge\Delta+\gamma-U$. For any probability distribution on this
part, let $p_a=\Pr(a\in I_f)$ and $s=A/n$. Averaging (1) gives
$$
 2D-A-8-U\le\sum_{a\in S}(2p_a-1)
 \le10\sum_a(p_a-s)^2.
$$
The second inequality follows from
$10(x-s)^2-2x+1=10(x-s-1/10)^2+9/10-2s$ and $s\le9/20$.
For $Q=49/250$ the left hand side strictly exceeds
$10(nQ-A^2/n)$. Thus **every** such distribution satisfies
$\sum_a p_a^2/n>Q$, including the minimum-norm choice below.
The complement has $h_f<\Delta+\gamma-U$ on the fixed selections.

## Two proper equations

Use the [graded support](graded-hit-orders.md#the-injection)
with order, derivative weight, total jet degree, last degree and
grade caps
$$
 (m,W,v,c,C)=(2000,1936,3533,273,9640).
$$
For a jet monomial write $t$ for total degree, $x$ for the number
of positive slots counted with multiplicity, $r$ for last exponent
and $w'$ for weight. The grade is $t+4x$. The injection there gives
a bound $J=M+M_3=23826900336$ on each triangular order multiplicity.

On the high-contact part take $p$ of least squared norm in the
convex hull of selected indicators. With $V=\sum_a(p_a-s)^2/n$ and
$V_0=Q-s^2$, we have $V>V_0>0$. By first variation towards each
indicator, $\sum_{a\in I_f}(p_a-s)\ge nV$. Use the
[common orders](graded-hit-orders.md#choosing-one-order-at-each-site)
$$
 m_a=\lfloor m+L\sqrt{V_0/V}(p_a-s)\rfloor,\qquad L=2685.
$$
They are nonnegative since $Ls<m$. Their sum on each selection is
at least $B_*=(m-1)A+\lfloor nLV_0\rfloor=950768316669$.
The extra rank cost over uniform orders is bounded by
$P_*=Jn(1/8+L^2V_0/2)$ by the slope-jump estimate there.
On the complement use $m_a=m$, $B_*=mA=948000000000$, $P_*=0$.
Skip either part if empty.

Apply the [quotient comparison](graded-hit-orders.md#quotient-comparison-on-the-selected-sublist)
with $h_f\le\Delta+\eta$. For high contact use $\eta=\gamma$,
by differentiating the forward substitution in $U_4$, which gives
$T H_{Y_4}$ of order at least $g_a$ and a nonzero separant of
degree at most $\Delta-D+4$ after evaluation. For the complement
use $\eta=\gamma-U$. The cubic consumes three units of last degree
per quotient and its actual grade is at least $\max(d,15)$ by
$Y_4^3$. Thus the positive quotient widths cost at most $\eta$
times the number of monomials and integers $j\ge1$ satisfying
$$
\begin{aligned}
 t+dj&\le v,\quad w'+12j\le W,\quad r+3j\le c,\quad
 t+4x+\max(d,15)j\le C,\\
 \beta t+(\beta d+\alpha)j
 &\le\lfloor\beta(B_*+W+\eta-1)/D\rfloor.
\end{aligned}
$$
Here $\alpha/\beta$ is $3/4$ for high contact and $3/5$ otherwise,
both at most $\eta/D$ in their respective cases. The final cut
uses $\Delta+12\ge dD$. From $B_*Z-DP+U_w-nR(m)-P_*$ subtract
this quotient cost, where $Z,P,U_w$ count the support and sum its
degrees and weights, and $R(m)$ is the triangular rank bound.
The positive margins below force a proper auxiliary on each
nonempty part by telescoping the local ranks.

## Regular charges

Multiply the auxiliaries, preserving coprimality by irreducibility.
The [three-dimensional chart](differential-cuts.md#a-three-dimensional-component)
and [proper charge](graded-hit-orders.md#regular-charges-and-retained-factors)
with $T=13$ and $\max(d,T)=d$ give the combined bound
$$
 d-3+8(k+80)^3\frac{13^2}{24}
 \left[13(dW+12v)+(3d-325/12)12W\right].
$$
This uses additive caps $(2v,2W)$ and includes the removed roots.
The initial equations fit below level $k-2600$, $n/A<6$,
$n/(A-k)<10$, $k>10000$ and all charges are below $2^{254}<p$.
The [exact verifier](../../../scripts/probes/fourth_order_lists/leading_cubic_hit.py)
rounds the displayed margins down.

| $d$ | Uniform margin | High-contact margin | Regular population bound |
|---:|---:|---:|---:|
| 14 | 1793765276957857938224 | 3878543577215945283899 | 1362105585635154826946773205532683 |
| 15 | 4496628582898586900578 | 7275406761519809092224 | 1465473774495461606150928173973516 |
| 16 | 7200777016323374979853 | 10673924695537547171499 | 1568841963355768385355083142414349 |
| 17 | 9904925449748163059128 | 14072442629555285250774 | 1672210152216075164559238110855182 |
