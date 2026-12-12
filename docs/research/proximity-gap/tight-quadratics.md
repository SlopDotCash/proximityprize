# Tight quadratic populations at half rate

A quadratic equation in the fourth jet has a contact allowance from
its separant. If many words nearly exhaust that allowance, **every
distribution** on those words must concentrate its hits. Choosing the
least concentrated distribution then gives interpolation orders that
work for all the words at once.

## Conditional population bound

Use the [packed scalar setup](half-cuts.md) on any injective grid in
sponsor characteristic. Set
$$
 n=2^{30},\quad k=n/2,\quad D=k-1,\quad U=1250000,
 \qquad 723000000\le A\le723500000.
$$
Let $G(X,Y_0,\ldots,Y_4)$ have derivative weight eight, last degree
two and total jet degree $d\le13$. Write $\Delta$ for its degree with
weights $1,D,D-1,\ldots,D-4$, and put
$$
 B(X,Y_0)=[Y_4^2]G,\qquad m=\deg_{Y_0}B,\qquad
 e=\Delta+8-(m+2)D.
$$
At site $a$ of received value $y_a$, let $g_a$ be the order in $T$
under $X=a+T$, $Y_0=y_a+TZ_0$, $Y_i=Z_{i-1}+TZ_i$ for $i>0$.
Count distinct polynomials $f$ of degree at most $D$ solving $G$ on
their Hasse jets with $G_{Y_4}(X,j_4 f)\ne0$ as a polynomial.
Require some set $I_f$ of exactly $A$ hits satisfying
$$
 \sum_{a\in I_f}g_a\ge\Delta+A-D+4-U.                       \tag{1}
$$

| $m$ | Upper bound on $e$ | Root multiplicities of $B$ | Population at most |
|---:|---:|---|---:|
| 10 | $\lfloor0.96n\rfloor$ | Except $(2,2,2,2,2)$ and $(2,2,2,4)$ | 4,021 |
| 10 | $\lfloor0.96n\rfloor$ | All | 50,802,406,408,991,715 |
| 11 | $\lfloor0.38n\rfloor$ | All | 486,115,137,495,442,939,006,209,714,111 |

Multiplicities are over an algebraic closure of the rational function
field. For each fixed $G$, after charging the applicable row, every
remaining regular solution has contact **strictly below** the right
side of (1) for every such choice of hits. This written result gives a
local input to [the half-rate comparison](reduced-half.md). Its excess
$\Delta+8-12D$ equals $e$ for $m=10$ and $e+D$ for $m=11$.
The cutoffs $1030000000$ and $941100000-D=404229089$ respectively
fit the two rows. Since $dD\le\Delta+8$, $m=10$ and $e<D$ imply
$d=12$. We allow $d=13$ when $e\ge D$ and also for $m=11$.

## Charges for arbitrary distributions

Write $C_i$ for the sum of the coefficients of positive-slot monomials
of weight eight and length $i$. Use the [variation lemma](cubic-variation.md#a-general-coefficient-lemma)
with
$$
 K_2=B,\qquad K_3=B_Y+C_3,\qquad
 K_4=B^{[2]}+\partial_Y C_3+C_4,
$$
where $Y=Y_0$ and the bracket denotes a Hasse partial.
Choose the largest $2\le J\le m-7$ with $K_J\ne0$ and set
$H=\{a:g_a\ge8+J\}$. Both $K_J$ and $B$ specialize identically to
zero on $H$ by [the fixed-set argument](adaptive-order.md#a-fixed-set-of-sites).
In detail, every weight-eight coefficient there is divisible on the
fibre by $(Y-y_a)^{g_a}$ and $\deg_Y C_i\le13-i$.

* If $J=m-7$, then $g_a\ge m+1\ge11$, enough to kill $B,C_3,C_4$.
* For $m=10,J=2$, $B_Y=-C_3$ has degree at most nine and vanishes
  by divisibility, even if $d=13$. Thus $B$ is constant on that fibre
  and vanishes as well.
* For $m=11,J=3$, $C_3,C_4$ vanish there, so $K_4=0$ gives
  $B^{[2]}=0$ there. This makes $B$ at most linear, hence zero,
  and $K_3$ vanishes too.
* For $m=11,J=2$, $K_3=K_4=0$ give $C_4=B^{[2]}$ of degree at most
  nine. Divisibility again forces this partial and then $B$ to vanish.

Here characteristic exceeds thirteen. Discard at most 22 words with
$B(X,f)K_J(X,f)=0$, using the degrees $m$ and at most $13-J$ over
the function field. Fix one qualifying $I_f$ for each remaining word.
For any probability distribution on them, let $p_a$ be the probability
of $a\in I_f$. Then $\sum p_a=A$ and
$$
 \sum p_a g_a\ge (m+1)D+e+A-4-U.                           \tag{2}
$$

Write $h_a$ for the order at $a$ of the scalar content of $B$.
Suppress site indices in sums. The following three budgets hold.
$$
\begin{aligned}
 \sum [p\mathbf1_{g<10}+(1-p)h]&\le A-D+4+U,\\
 \sum [p\mathbf1_{g<8+J}+(1-p)\mathbf1_H]&\le (J-1)(A-D)+4+U,\\
 \sum p\mathbf1_{g<5}&\le U.                               \tag{3}
\end{aligned}
$$
Indeed for $j=2,J$ the evaluation of $K_j$ has degree at most
$\Delta-jD+8$ and hit order at least $g-j+\mathbf1_{g<8+j}$.
At misses charge $h$ for $B$ and one on $H$ for $K_J$. Summing
separately and using (1) gives the first two inequalities.
The [separant estimate](shared-contact.md#2-a-second-derivative-forces-a-larger-actual-degree)
gives hit order at least $g-1+\mathbf1_{g<5}$ in degree at most
$\Delta-D+4$, proving the last.

For the uniform distribution on $M$ words,
$\sum p^2\le D+(A-D)/M$ by counting ordered pairs of selected hits
at each site, since two distinct words agree at most $D$ times.
If $J=2$, the second inequality of (3) gives
$$
 D-4-U\le\sum_{a\in H}(2p_a-1)
 \le A-n/2+\sqrt{n\left[n/4-(1-1/M)(A-D)\right]} .
$$
The upper bound uses the signs $+1$ on $H$ and $-1$ off $H$ against
$p-1/2$ and Cauchy–Schwarz. Even maximizing the two terms separately
excludes $M\ge4000$.

## Discriminants on all fibres

For $J\ge3$, over the algebraic closure of the constants write
$$
 B=c(X)\prod_i F_i^{\lambda_i},\quad d_i=\deg_Y F_i,\quad
 \sum_i\lambda_i d_i=m,\qquad E_i=\deg_{(1,D)}F_i-d_iD.
$$
Group the primitive factors of each multiplicity together. These
$F_i$ are separable and pairwise coprime over the function field,
since their degrees are below characteristic and the distinct
irreducibles occur once per group. Weighted degree additivity gives
$E_i\ge0$ and $\sum h+\sum_i\lambda_i E_i\le e$.

On the translated support $T^u(Y-y_a)^t$ of $F_i$ put
$a_i=\min(u+t)$ and $a_i+b_i=\min(2u+t)$. Thus $0\le b_i\le a_i$
and $a_i+b_i\le d_i$ by primitivity. Set $x=\sum\lambda_i a_i$,
$y=\sum\lambda_i b_i$. The ordinary multiplicity of $B$ is $x+h$,
at least $g-1-\mathbf1_{g\ge10}$ by the variation lemma. The
[second valuation](top-jet-contact.md#statement) is $x+y+2h$,
at least $g$ since $Y_4^2$ has length two and minimum length two.
Consequently
$$
 g\le\min(x+h+1+\mathbf1_{x+h\ge8},x+y+2h),\qquad
 h=0\Longrightarrow g\le7+J.                               \tag{4}
$$
The last implication uses the fixed set and primitivity.

The [simultaneous pair bounds](cubic-discriminant.md#simultaneous-pair-bounds)
here apply to all sites. With $\delta=\mathbf1_{i=j}$ they read
$$
\begin{aligned}
 \sum p a_i&\le d_iD+E_i,\\
 \sum(a_i a_j+b_i b_j-\delta a_i)
 &\le d_i(d_j-\delta)D+(d_j-\delta)E_i+(d_i-\delta)E_j.    \tag{5}
\end{aligned}
$$
Each $F_i(X,f)$ is nonzero by the exclusion, giving the first line.
The second uses the resultant or diagonal discriminant, with the
indicated degree bound by homogeneity and ordinate weight.
Even at content zeros or leading coefficient zeros, each primitive
factor has nonzero specialization. In translated homogeneous ordinate
coordinates a common change $(Y,Z)\mapsto(Y,Z+\theta Y)$ therefore
makes all leading coefficients units for generic $\theta$. It preserves
both minima by triangularity in $Y$ and the binary resultants and
discriminants by determinant one.

For clarity, split these local forms in a valued algebraic closure,
with $T$ of valuation one. Let $N_i(t)$ count roots of valuation at
least $t$. The minima above are sums over roots of $\min(\nu,1)$ and
$\min(2\nu,1)$ by Gauss valuation. Thus the two half-interval integrals
of $N_i$ on $[0,1]$ are $(a_i+b_i)/2$ and $(a_i-b_i)/2$. Since the
functions decrease, averaging their product on each half gives at
least the product of averages. Hence $\int_0^1 N_iN_j\ge a_i a_j+b_i b_j$.
Differences of roots have valuation at least the minimum of the two
valuations. Removing self-pairs subtracts exactly $\delta a_i$ from
the integral, giving the local charge, zero on degree-one diagonals.

## Exact dual check

For $J\ge3$ the necessary lower bounds $\sum p^2>n\rho$ are

| Case | $\rho$ |
|---|---:|
| $m=10$ outside the two exceptional partitions | 0.50005 |
| $m=10$ in either exceptional partition | 0.497 |
| $m=11$ | 0.479 |

The [verifier](../../../scripts/probes/fourth_order_lists/tight_quadratics.py)
checks all 42 partitions of ten for $J=3$ and all 56 of eleven for
$J=3,4$. Here is the dual convention. Suppose $\sum p^2\le n\rho$.
At each site form a weighted sum $R_a$ of $1,p,p^2$, the last line
of (3), the second line of (5) for upper triangular pairs excluding
degree-one diagonals, the first two lines of (3), then the first
line of (5). Use their local left sides. Only the multiplier of $p$
may be signed. Set aside the separate excess multiplier $z\ge0$
and put $S=10^8$. Check
$$
 R_a+(S+z)h-Spg\ge0.
$$
For every feasible pair of integer minima in each group, this is a
quadratic in $p$. Check both endpoints and the vertex if interior.
Within either side of $g=8+J$ it suffices to take the largest $g$
allowed by (4), since decreasing $g$ can only raise the left side.
For $h\ge11$ the upper limit is $x+h+2$, already above the threshold.
Increasing $h$ and this limit by one adds at least
$S(1-p)+z\ge0$, and the lower side has fixed limit $7+J$.
Thus $0\le h\le11$ suffices.

In the sum of right sides for $R_a$, use $n,A,\lceil n\rho\rceil$
for the first three totals. Each $E_i$ has coefficient at most
$(S+z)\lambda_i$. Writing $R_0$ for the remaining terms gives
$$
 S\sum pg\le R_0+(S+z)e,\qquad
 S[(m+1)D+A-4-U]>R_0+z e_{\max},
$$
contradicting (2). The last inequality is checked at both endpoints
by affinity in $A$. Its minimum margin divided by $S$ rounds down
to 204,572. The first moment-table row excludes $M\ge4000$ by the
uniform pair estimate, giving $3999+22=4021$.

## Interpolation for the two remaining rows

Assume a nonempty remaining population, taking any finite subset if
needed. In the convex hull of its chosen hit vectors take a point $p$
of minimum Euclidean norm. Set $s=A/n$ and
$V=\sum(p_a-s)^2/n>\rho-s^2$. Differentiating squared norm along
each segment from $p$ to a hit vector gives
$\sum_{a\in I_f}p_a\ge\sum p_a^2$ for every word. Thus with the
nonnegative orders $m_a=\lfloor m_0+L(p_a-s)\rfloor$ we have
$$
 \sum_{a\in I_f}m_a\ge (m_0-1)A+LnV=:C.
$$

Use jets of order $r=1,2$, total degree at most $v$ and derivative
weight at most $W$. For $Y_0^bY_1^iY_2^j$ take $j=0$ at order one
and set $z=W-i-2j$. At a site write $Y=Y_0-y_a$. Local columns can
achieve at least the following forward orders:
$$
 \lambda=b+
 \begin{cases}
 \min(b,z)&r=1,\\
 \min(2b,2z,i+z)&r=2.
 \end{cases}
$$
Indeed $Y-TY_1$ has order two and $Y-TY_1+T^2Y_2$ order three.
At order two first promote $\min(b,i,z)$ pairs $YY_1$ to
$YY_1-TY_1^2+TYY_2$, of order three at cost one extra weight.
Spend remaining weight on individual $Y$ factors, giving the formula.
The columns reduce modulo $T$ to the translated monomials, so form
a basis over the truncated local ring. Allowing all local coefficient
series bounds the rank of contact conditions from above even with
global degree limits.

Let $N$ count pairs $(i,j)$, $Z$ count all jet monomials and $P$
sum their total degrees. Put $R(t)=\sum(t-\lambda)_+$, an upper
bound for local rank at integer order $t$. For each pair the orders
increase strictly with $b$, so the slope increases by at most $N$
at each integer. At $m_0+u$ the excess above the line of right slope
at $m_0$ is at most $N\sum_{l\ge0}(|u|-l)_+$, bounded by
$N(u^2+|u|+1)/2$ by summing the progression. Use monotonicity to
drop the floor. For $u=L(p_a-s)$ the linear terms cancel in the sum,
$\sum u^2=nL^2 V$ and $|u|\le L$.

Take all nonnegative $X$ powers of discounted degree strictly below
$C$ after including the jet monomial. There are at least $CZ-DP$
columns, since the derivative discount only helps. The resulting
dimension minus rank is at least
$$
 (m_0-1)AZ-DP-nR(m_0)+
 n\left[V(ZL-NL^2/2)-N(L+1)/2\right].
$$
The coefficient of $V$ is positive. Substituting $\rho-s^2$ gives
a concave lower bound in $A$, checked at both endpoints.

| $r$ | $\rho$ | $(m_0,W,v,L)$ | $(N,Z,P,R(m_0))$ | Surplus at least |
|---:|---:|---|---|---:|
| 1 | 0.497 | $(150,43,202,180)$ | $(44,7986,888888,383834)$ | 605,237,034,576 |
| 2 | 0.479 | $(250,107,336,282)$ | $(2970,841995,163243575,62036816)$ | 159,613,992,102,773 |

Thus a common nonzero equation exists. Its evaluation at each word
has degree below $C$ and total root order at least $C$ by forward
contact on the chosen hits, so vanishes identically.

[MinimumNormHits.lean](../../../ArkLib/Research/ProximityGap/Frontier/MinimumNormHits.lean)
proves existence of the minimizing distribution and the uniform
hit bound after rounding to integer orders, given the second moment
bound. The dual certificates and the interpolation counts above
are checked separately.

## Counting solutions of the auxiliary equation

At positive order $\ell$ specialize the lower slots along a solution.
If the resulting polynomial over the function field in the last slot
is zero, descend using **one fixed nonzero coefficient** as the next
equation. This also handles an absent last slot. Otherwise the root
multiplicity selects one of at most $v$ derivative stages. For
multiplicity $t$, the $(t-1)$st last partial vanishes with nonzero
separant, since characteristic exceeds $v$. At order zero a nonzero
bivariate equation has at most $v$ polynomial roots, including none
when independent of the ordinate.

For each regular stage take a transcendental Taylor centre and the
open chart of the initial $\ell+1$ Taylor coefficients satisfying
that stage with separant $S_0\ne0$. Its hypersurface has dimension
at most $\ell$ and degree at most $v$. In the
[ordinary recurrence](weighted-separant-lists.md#the-weighted-taylor-recurrence)
with unit weights the coefficient at index $\ell+h<k$ has denominator
$S_0^{2h-1}$ and numerator degree at most $1+(2h-1)(v-1)$ for $h>0$.
Indeed the linear multiplier is $\binom{\ell+h}{\ell}S_0$, nonzero
since characteristic exceeds $k$. Other terms use positive excess
indices below $h$ summing to at most $h$, hence denominator exponent
at most $2h-2$. Clearing gives degree at most $v+(2h-2)(v-1)$
as claimed. Clearing to exponent $2k$ makes every hit equation have
degree at most $B_*=1+2k(v-1)$.

The map to truncated polynomials retains the initial coordinates.
Thus at most $D$ site equalities hold identically on any
positive-dimensional irreducible component, since $D+1$ would fix
the polynomial. Each point supplies at least $A-D$ proper incidences
there. Cutting at all sites and using Bézout multiplies total degree
by at most $nB_*$, with dimension dropping by one on proper sections.
Induction from dimension zero therefore costs at most
$(nB_* /(A-D))^\ell$ per unit degree. Summing over stages and orders,
including the discarded words, gives
$$
 22+\left\lceil v+\sum_{\ell=1}^r v^2
 \left(\frac{nB_*}{A-D}\right)^\ell\right\rceil .
$$
The maximum at $A=723000000$ gives the last two population bounds.

Run the self-contained exact check from the repository root.

~~~sh
python3 -B scripts/probes/fourth_order_lists/tight_quadratics.py
~~~

It verifies the dual inequalities, interpolation arithmetic and
population ceilings. The algebraic reductions above remain written.
