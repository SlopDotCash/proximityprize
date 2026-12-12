# Order-three interpolation from concentrated hits at quarter rate

The [minimum-norm argument](tight-quadratics.md#interpolation-for-the-two-remaining-rows)
extends to an auxiliary in the first four jet coordinates. Its proper
intersection with a prior fourth-order equation lets us count the
population by [differential cuts](differential-cuts.md).

## Conditional result

Use the packed scalar setting with characteristic $p\ge 2^{254}$,
$n=2^{30}$ distinct sites, $k=2^{28}$, $D=k-1$ and
$474300000\le A\le474345000$. For each word in a nonempty finite
family of distinct degree-at-most-$D$ polynomials, fix a choice $I_f$
of exactly $A$ hits against one centre. For every probability distribution
on the family let $p_a=\Pr(a\in I_f)$. Suppose that
$$
                 \frac1n\sum_a p_a^2\ge Q                     \tag{1}
$$
holds for **every** distribution, with $Q$ from either row below.

Then a nonzero polynomial equation $P(X,Y_0,\ldots,Y_3)$ with the
indicated total jet degree and derivative weight caps $(v,W)$ vanishes
identically on the Hasse jets of every word. For the population columns
assume additionally that the words solve a common fourth-order equation
$G$ of total jet degree at most 23 and derivative weight at most 11.
Require that substituting $f$ and its first three jets into $G$ leaves
a **nonzero** polynomial over the function field in $Y_4$ at every
target. The regular column assumes further that $G_{Y_4}$ is nonzero
on each trajectory. The combined column allows multiple roots as well.

| $Q$ | $(v,W)$ | Regular population at most | Combined population at most |
|---:|---|---:|---:|
| 0.208 | $(436,189)$ | 93398945649078979808793163726848 | 93398947432259033879586039307298 |
| 0.200461 | $(45066,20067)$ | 9841461275540158211468872694366208 | 9841461463434114909751661823791435 |

In particular a population exceeding the relevant bound admits a
distribution with moment strictly below $Q$. The result concerns
one fixed $G$. It leaves the case of identically zero specialization
to a separate argument.

## Local column orders

Take all monomials $Y_0^b Y_1^i Y_2^j Y_3^\ell$ with
$x=i+j+\ell$, $t=b+x\le v$, $w=i+2j+3\ell\le W$.
Put $z=W-w$. The [triangular basis](triangular-contact.md#formula)
with fourth-slot cap zero gives column order at least
$$
 \lambda=b+\min\left(3b,3z,\left\lfloor3(i+2z)/4\right\rfloor,
                       i+j+z\right).                        \tag{2}
$$
Indeed with no further restriction on positive-slot length the
acceptance test for an extra order $\delta>0$ is
$$
 u=\lceil\delta/3\rceil\le b,\quad
 u+\max(0,\lceil(\delta-i-u)/2\rceil)\le z,\quad
 \delta\le i+j+z .
$$
The middle condition says $u\le z$ and $\delta+u\le i+2z$, giving
exactly (2). All basis polynomials omit $Y_4$. The forward substitution
at a site is $X=a+T$, $Y_0=y_a+TZ_0$ and $Y_h=Z_{h-1}+TZ_h$ for
$1\le h\le3$. Translating the ordinate preserves the enlarged jet
support with arbitrary coefficients. Modulo $T^m$ the local rank
of imposing forward order $m$ is bounded by
$$
                   R(m)=\sum (m-\lambda)_+ .
$$
Allowing all coefficient powers locally makes this valid for any
global cutoff.

## From the minimum norm to a common equation

Minimize Euclidean norm in the convex hull of the hit indicators,
and write $p$ for a minimizer. This is a vector of marginals, so
$\sum p_a=A$. Put $s=A/n$, $V=n^{-1}\sum(p_a-s)^2\ge Q-s^2$.
The right derivative of squared norm on the segment to each indicator
is nonnegative. Consequently $\sum_{I_f}p_a\ge\sum p_a^2$, or
$\sum_{I_f}(p_a-s)\ge nV$. For positive integers $m,L$ with
$m\ge Ls$ impose nonnegative orders
$$
 m_a=\lfloor m+L(p_a-s)\rfloor,\qquad
 \sum_{I_f}m_a\ge (m-1)A+LnV=:C.
$$

Write $N$ for the number of positive-slot triples, $Z$ for the
number of jet monomials and $P_1$ for the sum of their total degrees.
For each triple (2) increases strictly with $b$, so the slope of
the real extension of $R$ jumps by at most $N$ at any integer.
At $m+u$ the excess over the line through $R(m)$ of right slope
$R'_+(m)$ is at most $N\sum_{j\ge0}(|u|-j)_+$, bounded by
$N(u^2+|u|+1)/2$ by summing the progression. Take $u=L(p_a-s)$
and drop the floors by monotonicity. The linear terms cancel,
$\sum u^2=nL^2V$ and $|u|\le L$.

Allow $X^a$ on a monomial when $a+Dt-w<C$ for $a\ge0$.
This gives at least $CZ-DP_1$ columns since $w\ge0$. The excess
over the sum of local rank bounds is at least
$$
 (m-1)AZ-DP_1-nR(m)
   +n\left[V(ZL-NL^2/2)-N(L+1)/2\right].                   \tag{3}
$$
The coefficient of $V$ is positive in both profiles. On inserting
$Q-s^2$ the expression is concave in $A$, so its minimum is at
an endpoint.

| $Q$ | $(m,L)$ | $(N,Z,P_1,R(m))$ | Lower bound on (3) |
|---:|---|---|---:|
| 0.208 | $(240,350)$ | $(198128,69398688,18042749720,2937450242)$ | 225582257475189 |
| 0.200461 | $(25000,35870)$ | $(224580513615,8055595414321995,217384365932908454440,35376854928403616291)$ | 12011084111682808743848 |

Hence there is a common nonzero $P$ in the kernel. On each word
its evaluation has degree strictly below $C$, since jet $h$ has
degree at most $D-h$. At each hit substitute the jets of
$(f(X)-y_a)/(X-a)$ for the $Z_h$ by the Hasse product rule.
This gives total root order at least $C$, forcing the identity.

## Linear-time sums

Both profiles satisfy $v\ge m+W-1$. For each triple the number of
columns is $v+1-x$, their sum of degrees is
$\binom{v+1}2-\binom x2$, and all $0\le b<m$ are present.
For each budget from zero to $W$ accumulate the sums of $1,x,\binom x2$,
starting with the empty triple. Introduce each weight $h=1,2,3$
by scanning budgets upward and adding the entries from budget $h$
less with $x$ replaced by $x+1$. This partitions triples by whether
the new exponent is zero.

Starting from $N m(m+1)/2$ for the baseline orders $b$, subtract
one for each accepted $\delta$ with $b+\delta\le m$. At fixed
$\delta$ the available $b$ run from $\lceil\delta/3\rceil$ to
$m-\delta$, so stop at $\min(W,\lfloor3m/4\rfloor)$. Put
$q=W-\delta-3\ell$, $f_0=\lfloor2\delta/3\rfloor$.
The remaining three constraints of (2) are exactly
$$
 0\le j\le q,\qquad
 0\le i\le\min(q+f_0-2j,2q+f_0-4j).
$$
Thus there are $1+\min(q,\lfloor(2q+f_0)/4\rfloor)$ values of $j$,
with the first bound active through $\lfloor q/2\rfloor$.
Summing the two progressions gives a quadratic in $\ell$ on each
parity class on either side of $2q=f_0$. For each such run of length
$r$ use $r$ times the initial value plus $\binom r2$ times the first
forward difference and $\binom r3$ times the second difference.
This takes constant work per $\delta$.

## Proper intersection and population

Work over $K=F(X)$ with transcendental $X$. Strip the content of
$G$ as a polynomial in $Y_4$ over $K[Y_0,\ldots,Y_3]$, obtaining
$H$. The content is nonzero at every target by hypothesis, so this
preserves the roots and their multiplicities there. Every factor of
$H$ involves $Y_4$, hence $P$ and $H$ are coprime. With any targets
present both equations are nonconstant over $K$. Their intersection
in five jet coordinates is a complete intersection of dimension three.

Use the filtration with caps $(23,12)$ per level on total jet degree
and derivative weight. The [filtered intersection calculation](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product)
bounds the cycle degree including generic lengths, first using the
**actual** pairs $(i,j),(a,b)$ of $H,P$, by
$$
 \frac{12^2}{24}\left[12(ib+aj)+(3\cdot23-25\cdot12/12)jb\right]
 \ \le\ \Phi:=6\left[12(23W+11v)+44\cdot11W\right].
$$
The last enlargement uses nonnegative coefficients. In particular
the size of the auxiliary affects the intersection degree while the
original equation controls the recurrence.

On $H_{Y_4}\ne0$ apply the
[three-dimensional chart](differential-cuts.md#a-three-dimensional-component)
with predecessor $H_0=H$. The base caps dominate its degree and
weight plus one unit of weight. The extra independent coordinate
for the next Taylor coefficient multiplies the threefold degree by
four before the level-one graph cut. The hypotheses of the
[differential count](differential-cuts.md#the-count) hold. Indeed
$n/A\le6$, $n/(A-k)\le10$, $10^4<k<A$, $p>k+1300$ and
$$
 \max(1,\lceil v/23\rceil,\lceil W/12\rceil)\le k-2600,
 \qquad 4\Phi(k+80)^3<2^{254}\le p.
$$
The targets are $K$-points of actual polynomials over the constants,
with vanishing Taylor coefficient of index $k$ and retained initial
jets. Thus the regular charge is $4\Phi(k+80)^3$.

For multiple roots use [the open-chart decomposition](differential-cuts.md#applying-the-open-charts).
Restrict first to the open set where some coefficient in $Y_4$
is nonzero. Here $\deg_{Y_4}H\le2$ since $4\cdot3>11$.
On every component where $H_{Y_4}$ is generically nonzero, the
part missed by the regular chart is a proper level-one section
by that partial. Its degree is bounded by the original component
degree. The [lower-dimensional stratification](graded-primary.md#the-cost-of-solving-a-regular-equation)
charges at most $K_2=1+2B+(2B)^2$ per unit of that degree,
where $B=kn/A$. Remove all these components, including intersections,
since their targets are covered. On the remaining open intersection
$H_{Y_4}$ vanishes on the reduced support and $H_{Y_4Y_4}$ is
nonzero at every target by the nonzero specialization hypothesis.
Take predecessor $H_0=H_{Y_4}$ on this regular open. It vanishes
identically along the target trajectories since the jets are taken
at transcendental $X$. This uses the original complete intersection
on the open set and preserves its generic lengths. Its graph obeys
the same caps. The original component degrees are used once across
the two regular parts. The combined bound is therefore
$$
            4\Phi(k+80)^3+\lceil\Phi K_2\rceil
$$
with $A$ rounded down to $474300000$ in $B$.

The [exact verifier](../../../scripts/probes/fourth_order_lists/third_moment_orders.py)
checks both profiles, chart budgets and population arithmetic. It
also tests the linear-time counts against direct triangular acceptance
on small supports. The geometric argument and hypothesis (1) remain
outside the arithmetic check.

~~~sh
python3 -B scripts/probes/fourth_order_lists/third_moment_orders.py
~~~

## Application to a squarefree coefficient

Suppose $G$ has weight eleven, degree 23 and last degree two.
Use discounted degree $\Delta$, excess $e=\Delta+11-23D$ in
$[0,33000000]$ and forward contact $g_a$ as in
[the weighted comparison](weighted-quarter.md). Suppose
$B=[Y_3Y_4^2]G$ has ordinate degree twenty and its primitive
part $P$ is squarefree over the function field. The scalar content
has degree at most $e$. Denote its local orders by $h_a$.

Consider words satisfying the prior equation and specialization
conditions above with $A$ hits on which
$$
 \sum_{a\in I_f}g_a\ge\Delta+A-D+4-405000 .
$$
Their combined population is **below $10^{32}$**. To see this,
take any distribution on them and suppose $\sum p_a^2\le0.208n$.
Let $b_a=\nu_1(P)$ and $y'_a=\nu_2(P)-b_a$ in the
[two-scale estimate](mixed-half.md#the-two-scale-estimate).
Its proof uses only primitivity and separability, so applies to
the whole squarefree product. Thus
$$
 \sum_a (b_a(b_a-1)+(y'_a)^2)\le19(20D+2e).
$$
Since $Y_3Y_4^2$ is the unique monomial of length three and weight
eleven, [cubic variation](cubic-variation.md#a-general-coefficient-lemma)
gives $g_a\le3+b_a+h_a$. The [top-weight estimate](top-jet-contact.md)
gives $g_a\le b_a+y'_a+2h_a$. Use
[HitMomentDiscriminant.moment_bound](../../../ArkLib/Research/ProximityGap/Frontier/HitMomentDiscriminant.lean)
on $g_a-2h_a$ with $r=h=3$ and $\theta=3/10$. This Lean theorem
takes the moment, contact and discriminant estimates as inputs.
It combines the two inequalities and applies Cauchy–Schwarz to
$(b_a-1/2,y'_a)$. Since $\sum p_a h_a\le e$, this gives
$$
 22D+A-7-405000-e\le\sum p_a(g_a-2h_a)
 \le \frac{13}5 A+
 \sqrt{0.208n\cdot1.09\left(n/4+19(20D+2e)\right)} .
$$
After moving the linear term to the left, even at the largest
$A,e$ its square exceeds the radicand by
$2944828929071510945901/3125$. Thus (1) holds at $Q=0.208$
and the first row applies. The argument does not cover repeated
primitive factors.
