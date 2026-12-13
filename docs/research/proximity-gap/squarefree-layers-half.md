# Removing all minimal-weight active factors at half rate

At $A=722000000$ agreements one may delete **every active irreducible
factor of weight $4q$** for last degree $q=1,2,3$. The leading
coefficient may have arbitrary multiplicities. The additional
proper section has degree and weight caps $(94158,49822)$ per
factor. This includes the weight-twelve cubic at every possible
degree. We also remove weight-thirteen cubics of degree at least
28 having a top-weight term of positive-slot length four. These are
written restrictions with exact arithmetic checks. The unrestricted
list bound at this agreement count remains open.

Use the [active product setup](active-products.md) with one centre,
an injective grid of length $n=2^{30}$ over a prime field of size at
least $P_{\rm BLS}$, any positive interleaving width packed over $F$,
and message degree at most $D=2^{29}-1$. Keep the exclusions of
[leading misses](leading-misses.md). Take a primitive irreducible
factor $H$ over $F(X)$ with discounted degree $\Delta$, weight
$4q$ and total jet degree $d$. For each remaining regular trajectory
$f$ choose any $A$ hits $I_f$. With $g_a$ the free order of $H$,
the earlier results give
$$
 \begin{aligned}
 46500000q\le E_f&=\sum_{a\in I_f}g_a-\Delta\le\gamma=A-D+4,\\
 d_q\le d&\le56,\qquad (d_1,d_2,d_3)=(6,12,16).
 \end{aligned}
$$
Since the weight is minimal, $B=[Y_4^q]H$ belongs to $F[X,Y_0]$.
It has height $\deg_{(1,D)} B\le\Delta-q(D-4)$, and $B(X,f)\ne0$
by the last-partial exclusion.

## Truncating repeated factors

At each site set $T=X-a$ and $Z=Y_0-y_a$. Write $\nu_i$ for the
minimum of $iu+b$ on translated terms $T^uZ^b$. These orders add
on products. In the forward chart the coefficient of $U_4^q$ is
$T^qB(a+T,y_a+TU_0)$. The [top-weight bound](top-jet-contact.md#statement)
applies with length $q$, giving together
$$
 g_a\le\min(\nu_1(B)+q,\nu_2(B)).
$$

## Layer estimate for arbitrary length

More generally take a nonzero bivariate polynomial $B(X,Y_0)$ of
ordinate degree at most 56 and any known height bound
$\deg_{(1,D)} B\le H_B$. Assume $B(X,f)\ne0$ for every trajectory
used. For an integer $r\ge1$ suppose that at every site
$$
 g_a\le\min(\nu_1(B)+r,\nu_2(B)).
$$
The marked pairs $(f,I)$ may comprise any nonempty family of words
with sets of exactly $A$ hits. Write $E(f,I)=\sum_{a\in I}g_a-\Delta$.
We will bound its expectation for every distribution on these pairs,
allowing several markings of the same word. The application above
has $r=q$.

Over the algebraic closure of the constants separate the content
of $B$ in $X$, its primitive factors of ordinate degree one, and
its distinct primitive nonlinear factors $P_i$ of multiplicities
$r_i$. Define
$$
 F_j=\prod_{r_i\ge j}P_i,\qquad
 u_j=\deg_{Y_0}F_j,\quad b_j=\nu_1(F_j),\quad y_j=\nu_2(F_j)-b_j .
$$
Empty layers equal one. Primitivity gives $\nu_2(F_j)\le u_j$,
and $\nu_1\le\nu_2\le2\nu_1$ gives $0\le y_j\le\min(b_j,u_j-b_j)$.
Thus both orders coincide for primitive linear factors. Let $\ell$
be their total ordinary order including multiplicities and $v$ the
content order at the site. Then
$$
 g_a\le v+\ell+\sum_j b_j+\min\left(r,v+\sum_{j=1}^r y_j\right).
$$
Indeed if any omitted layer contributes a positive difference, some
factor in it has positive integer difference and occurs in each of
the first $r$ layers. This already saturates the minimum.

Take any distribution on the marked pairs and let
$p=p_a$ be the probability of marking site $a$. Put
$\beta=\min(p/4,1-p)$. Bound the minimum by $r$ with coefficient
$p-\beta$ and by its other argument with coefficient $\beta$.
Using $p+\beta\le1$ gives
$$
 p g_a\le v+p\ell+p\sum_{j>r}b_j+
 \sum_{j=1}^r\bigl[p b_j+\beta y_j+p-\beta\bigr].           \tag{1}
$$
Summed over sites, the first three terms cost at most the heights of
their corresponding factors. For the content this is ordinary root
counting. Every other factor evaluates nontrivially because $B(X,f)$
does, and its ordinary order is a lower bound at each selected hit.
Average those root counts over the marked pairs.

## A uniform estimate for each of the first $r$ layers

For one nonempty layer write $u=u_j$, $b=b_j$, $y=y_j$ and let
its height be $uD+e$, $e\ge0$. Here $2\le u\le56$. The layer
is squarefree over the function field and separable since its
irreducible factors have degree below the characteristic. The
[all-fibre discriminant bound](tight-quadratics.md#discriminants-on-all-fibres)
gives
$$
 C(b,y)=\frac{b(b-1)+y^2}{2(u-1)},\qquad
 \sum_a C(b_a,y_a)\le uD/2+e.
$$
Indeed the discriminant degree is at most
$u(u-1)D+2(u-1)e$. In the [local pair estimate](cubic-discriminant.md#simultaneous-pair-bounds)
the two half-interval integrals of the root counts are $(b+y)/2$
and $(b-y)/2$. Squaring by Cauchy on each half and removing the
diagonal $b$ gives the numerator above. This applies to each layer
separately, even when successive layers share factors. For an empty
layer take $u=b=y=e=C=0$.

Put $\alpha=A/n$, $V=\sum_a(p_a-\alpha)^2/n$, $V_*=0.0062$,
$K_u=\max(8,3u/5)$ and $h_u=3(u+1)/4$. Use exact decimal slopes

| $u$ | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8–56 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $s_u$ | 0 | .672 | .69 | .97 | .8965 | .8646 | .891 | .94 |

For all allowed integer states and $0\le p\le1$ the verifier checks
$$
 \begin{aligned}
 pb+\beta y+p-\beta
 &-s_u(C(b,y)-u/4)-u/2-h_u(p-\alpha)\\
 &-K_u(p-\alpha)^2+(K_u-8)V_* < 0.537-56/n .
 \end{aligned}                                               \tag{2}
$$
On each side of $4/5$ the maximum occurs at the stationary point
clipped to that interval. Of 33346 checks the largest value is
$14075759673/26214400000$ at $(u,b,y)=(6,4,1)$.

For $V\le V_*$ the summed quadratic contribution after the correction
is at most $8nV$. The linear deviation sums to zero, and the
discriminant contribution is at most $s_u(e-u/2)\le e$.
The reserve $56$ covers $un/2-uD=u$. Thus each bracket in (1)
costs at most its layer height plus $n(0.537+8V)$. Adding heights
and subtracting $\Delta$ proves for $V\le V_*$
$$
 \mathbb E E(f,I)\le H_B-\Delta+rn(0.537+8V).
$$
In particular if $H_B\le\Delta-rD+w$, the right side is at most
$r+w+rn(0.037+8V)$. For $r=q$ and $w=4q$ this gives
$5q+qn(0.037+8V)$.
Thus on any family with $E(f,I)/q\ge x$, **every**
distribution satisfies
$$
 V\ge V_x=\min\left(V_*,\,\frac{(x-5)/n-0.037}{8}\right).
$$

## Interpolation by excess interval

The active lower and upper bounds on excess hold for **every**
marking of a remaining word. Fix just one marking $I_f$ per word
before partitioning by $E_f/q$ at the endpoints below, assigning
ties once. All subsequent statements within an interval concern
these fixed markings. Another marking can lie in another interval.
For a nonempty interval beginning at $x$ use the
[minimum-norm hit vector](graded-hit-orders.md#choosing-one-order-at-each-site)
$p$. First variation gives $\sum_{a\in I_f}(p_a-\alpha)\ge nV$
for each word. Following [weighted curvature](weighted-curvature.md),
set
$$
 z_a=l\sqrt{V_x/V}(p_a-\alpha),\quad m_a=\lfloor m+z_a\rfloor,
 \qquad L=(m-1)A+\lfloor nlV_x\rfloor .
$$
The chosen scales have $lA<mn$, so all orders are nonnegative.
Every chosen hit set receives total order at least $L$. The shifts
sum to zero and their squares sum to $nl^2V_x$. Here the linear
error uses $\sum|z_a|\le nl\sqrt{V_x}<2nl/25$.

For a bounded interval ending at $y$ use
$(m,W,v,c,C)=(20000,14624,26896,2203,94275)$ and $l=15877$.
The caps are weight, total jet degree, last degree and grade
$3t+2s$ with $t$ total degree and $s$ positive-slot degree.
Let $Z,P,U$ be the monomial count and degree and weight sums,
$R$ the [triangular rank](triangular-contact.md#formula) at $m$,
and $P_+$ the count of positive-slot tuples including zero.
Here are the exact counts, including the tail support used below.

| Quantity | Bounded intervals | Upper tail |
|---|---:|---:|
| $Z$ | 1582863431775605161 | 62975692107264 |
| $P$ | 25724065124159289155884 | 507309354616255016 |
| $U$ | 18159686505017737836638 | 276244281572132112 |
| $R$ | 8382522134348271950154 | 171787888402806734 |
| $P_+$ | 77540463331761 | 5861577712 |

For the bounded intervals the slope estimate gives total rank at
most $nR$ plus the debit
$$
 P_+ n(9l^2V_x/14+6l/25).
$$

Use [telescoping quotients](telescoping-quotient.md#the-chain-of-spaces)
with discounted degree. At step $i$ subtract $i$ times the actual
grading vector of $H$ and use orders $(m_a-ig_a)_+$ and cutoff
$L-i(\Delta+qy)$. For every word assigned to the interval,
$$
 \sum_{a\in I_f}(m_a-ig_a)_+
 \ge L-i(\Delta+E_f)\ge L-i(\Delta+qy).
$$
This is the only marking needed at any step. A local image equal
to a multiple of $H$ modulo the site threshold specializes to zero
to that order on the trajectory. The displayed inequality therefore
forces global vanishing under the strict cutoff. No bound by $qy$
is required on the excess of an alternative marking.

Write $S_i$ for the global dimension, $R_i$ for the sum of exact
local image dimensions with unrestricted coefficient powers, and
$Z_i$ for the number of jet monomials after shifting the caps.
Local multiplication by $H$ injects the next image by additivity
of order. Global multiples cost at most $S_{i+1}+qyZ_{i+1}$ by
primitivity and additivity of discounted degree. If every candidate
is divisible by $H$ then
$S_i-R_i+R_{i+1}\le S_{i+1}+qyZ_{i+1}$. Summing until the support
is empty and using $S_0\ge LZ-DP+U$, a sufficient surplus is
$$
 LZ-DP+U-nR-\text{debit}-y\mathcal M_q>0 .
$$
Here $\mathcal M_q$ is $q$ times the sum of shifted counts over
positive steps with shifts $(d_q,4q,q,3d_q)$ in degree, weight,
last degree and grade. These lower bounds on shifts only enlarge
the counts. The resulting equation is outside the multiples of
$H$, hence proper by irreducibility.

| $q$ | Endpoints in millions | $\mathcal M_q$ | Surplus floors divided by $mZ$ |
|---:|---|---:|---|
| 1 | 46.5, 56, 71, 94 | 967613604556296534499 | 11710, 24582, 65818 |
| 2 | 46.5, 56, 71, 94 | 966822676388414816576 | 13109, 26356, 68167 |
| 3 | 46.5, 54, 66 | 985519759299149911383 | 42297, 40845 |

As a control, the weaker bound $d\ge5q$ allows the common mass
$996845075126586052351$ from shifts $(5,4,1,15)$, since the
counts decrease and $q$ times every $q$th count is covered by the
preceding block including that count. Endpoints 46.5, 54, 66, 85,
94 million give floors 22979, 17234, 14340, 673643.

Only $q=1$ can reach the upper tail from 94 million since
$E_f\le\gamma=185129093$. There $V_x=V_*$. Use
$(m,W,v,c)=(10000,5950,13470,0)$ without a grade cap and $l=10744$.
For each positive tuple the triangular order increases by at least
one per ordinate step, so an interval of length $t$ has at most
$1+t$ slope jumps per tuple. Integrating gives debit
$P_+n(l^2V_*/2+2l/25)$. With no quotient loss the normalized
floor is 111583. This equation omits the last slot and is proper.

## A weight-thirteen cubic

Suppose $w=13$, $q=3$, $d\ge28$ and a positive-slot monomial of
weight 13 and length four occurs with nonzero coefficient $B(X,Y_0)$.
Its height is at most $\Delta-4D+13$. In the forward chart take
the coefficient of the corresponding monomial in $U_1,\ldots,U_4$.
Any choice of $U_{j-1}$ from a positive slot would lower the weight,
so only this monomial can contribute. Its coefficient is
$T^4 B(a+T,y_a+TU_0)$, giving $g_a\le4+\nu_1(B)$.
The [top-weight bound](top-jet-contact.md#statement) has $h=4$,
so $g_a\le\nu_2(B)$ too. Set aside trajectories with $B(X,f)=0$
by including $B$ in the final proper section.

Row W of [active products](active-products.md) gives integral
excess lower bounds $166858038$ at $(28,13,3)$
and $185645538>\gamma$ at $(37,13,3)$. Thus $d\le36$ and the
absolute excess lies in $[166858038,\gamma]$ by monotonicity.
For absolute excess endpoints $x,y$ repeat the bounded comparisons
using $V_x=\min(V_*,((x-17)/(4n)-0.037)/8)$ from the layer estimate.
Use loss $y$ times the shifted mass $276841938646698651434$ for
shifts $(28,13,3,84)$. The four upper endpoints
$169900000,174200000,180300000,\gamma$ give normalized floors
$160,289,281,33715$. Multiplying the equations for nonempty intervals and $B$ gives
caps $(4\cdot26896+56,4\cdot14624)=(107640,58496)$. Each factor
is coprime to the cubic. In particular a surviving cubic in this
degree range has $[Y_4^3]H$ independent of $Y_1$.

## Additional population charge

For weight $4q$ multiply the equations on each factor, omitting empty intervals.
The pair is bounded by
$(3\cdot26896+13470,3\cdot14624+5950)=(94158,49822)$.
The product remains coprime to that factor. For the
[regular deletion charge](residual-deletions.md) sum the first
directions on the deleted subproduct and use these common second
caps. Its weight $j$ is four times its last degree, hence $4,8,12$
when nonempty. The [active degree bounds](active-products.md)
give corresponding degree caps $d_j=56,49,40$.
With the same level guards and no length discount, the separate
additional ceiling is
$$
 \max_j\left\lceil Q_3\,\phi(\max(d_j,j+1),j;94158,49822)\right\rceil
 =279378217040307599455960451615050411 .
$$
For the weight-thirteen cubic alone there can be only one such
factor since its last degree is three. Its additional ceiling is
$\lceil Q_3\phi(36,13;107640,58496)\rceil
=367395638999493255264295561281395219$.

For a joint calculation start with the
[mixed-contact ceiling](mixed-contact-defect.md#population-and-verification)
$6480995765648818804262219516799435850$. Apply these deletions and
the [residual schedule](residual-deletions.md#population-after-all-cuts)
to disjoint deleted factors, restarting on the remaining product.
All second pairs fit $(129200,70700)$. With the preliminary degree
bounds from [eliminant population](eliminant-population.md) over
weights 4 through 20, the shared additional ceiling is
$854248302679247313960229538420326400$. Use this once in place of
the individual ceilings. Subtracting both charges from
$1+\lfloor P_{\rm BLS}/2^{128}\rfloor$ leaves at least
$146759943553630590310599705471681762236$ regular messages in
any over-budget list.

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/squarefree_layers_half.py)
with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/squarefree_layers_half.py
