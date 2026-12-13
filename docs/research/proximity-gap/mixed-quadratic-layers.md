# Removing the weight-nine quadratic at 722,000,000 agreements

In the [active product](active-products.md) setting after
[leading misses](leading-misses.md), every remaining irreducible
factor of last degree two and derivative weight nine admits a proper
section. The largest independent charge across all degrees and both
coefficient cases is
$$
 341726320556025446173841759358156800 .
$$
This fits the joint population allowance below. The proof is written
with [exact checks](../../../scripts/probes/fourth_order_lists/mixed_quadratic_layers.py)
and leaves other weights separate.

Use an injective grid of length $n=2^{30}$ in prime characteristic
at least $P_{\rm BLS}$, one centre, any positive interleaving width
packed over $F$, $D=2^{29}-1$, $A=722000000$, and
$\gamma=A-D+4=185129093$. For the primitive factor $H$ over
$F(X)$ write $d$ for total jet degree, $\Delta$ for discounted
degree, and $g_a$ for free contact. By the earlier exclusions
$11\le d\le47$. Fix one set $I_f$ of $A$ hits on each remaining
regular trajectory. Then $E_f=\sum_{a\in I_f}g_a-\Delta$ is at
most $\gamma$ and at least the ceiling of the row W ratio at
$(d,9,2)$.

## Two coefficients

[Adjacent layers](adjacent-layers.md#covering-the-integer-excesses)
handles the case with a weight-nine positive-slot term of length
three. Suppose there is none. Write $H_e$ for the bivariate
coefficient in slots one through four indexed by $e$. Use
$$
 C=H_{(0,0,0,2)},\qquad
 B=H_{(1,2,0,1)}+2H_{(2,0,1,1)}+2H_{(0,3,1,0)} .
$$
For $P=C,B$ respectively set $(r,w')=(2,8),(4,9)$. The ordinate
degree is at most $d-r$ and the height in weights $(1,D)$ at most
$\Delta-rD+w'$. The last-partial exclusion gives $C(X,f)\ne0$.
Include any nonzero $B$ in the final section and restrict to words
with $B(X,f)\ne0$ for the interpolation. If $B=0$ use $C$ alone.

At a site put $T=X-a$, $Z=Y_0-y_a$, $g=g_a$. Write $\nu_i$ for
the minimum of $iu+j$ on translated terms $T^uZ^j$, infinite for
zero. The [adjacent identity](adjacent-defect.md#the-identity)
with brackets for the $(2,1)$ homogeneous parts gives
$$
 g\le\min(\nu_1(P)+r,\nu_2(P)+1),\qquad
 5T C_{[g-1]}+Z^2 B_{[g-1]}=0 .
$$
A site is defective when $\nu_2(C)=g-1$, equivalently
$\nu_2(B)=g-1$. At such sites the $T$ exponents on the $(2,1)$
initial form of $B$ lie between one and two since those of $C$
lie between zero and one by its ordinary order.

Call a defect exceptional **for $P$** if $\nu_1(P)=g-r$.
At a $B$-exceptional site every ordinary initial term of $B$ has
$T$ exponent at least four. Indeed a term with exponent $i\le3$
has ordinate exponent $j=g-4-i$. In the
[translated block](leading-misses.md#a-weight-layer-of-the-last-coefficient)
of degree $4+j$ and weight minus parameter exponent $9-i$, the
$V$-weights are at least $g+9-i-(4+j)=9$, hence exactly nine.
The $h$-weights are at least six and the weight-nine rows of length
below four vanish. Setting $h_0=V_0=1$ at fixed degree and dropping
the degree cap, those forced zero rows have rank 18 on all 18
columns. The verifier checks this rank and the identity with
rational pivots invertible in the stated characteristics.

## Discriminant gains on exceptional sites

Use the [squarefree layers](squarefree-layers-half.md#layer-estimate-for-arbitrary-length)
of each nonzero $P$ over the algebraic closure of the constants.
Let $v$ be the site order of the content, $F_i$ the product of
distinct primitive nonlinear factors occurring at least $i$ times,
$u_i$ its ordinate degree, $b_i=\nu_1(F_i)$ and
$y_i=\nu_2(F_i)-b_i$. These sequences are nonincreasing, with
$0\le y_i\le\min(b_i,u_i-b_i)$. Consecutive degrees cannot differ
by one since each removed factor has degree at least two.
Primitive linear factors have zero difference. Put
$Y=v+\sum_i y_i$. At a defect $g-\nu_1(P)=1+Y$.

At a $B$-exceptional site $Y=3$ and $v\le2$. Put
$j=1+\mathbf1_{v=0}$. Then $y_1\ge j$ and the first four layers
allow gains
$$
 (\epsilon_1,\ldots,\epsilon_4)=
 \begin{cases}
 (y_1,\ldots,y_4)&y_1=j,\\
 (j,0,0,0)&y_1>j .
 \end{cases}
$$
Use zero gains elsewhere, including all layers of $C$. For a layer
of degree $u\ge2$ and height $uD+e$ this means
$$
 Q=\frac{b(b-1)+y^2+\epsilon}{2(u-1)},\qquad
 \sum_a Q_a\le uD/2+e .
$$
Use zero cost on empty layers.

Here is the [discriminant argument](mixed-cubic-layers.md#a-stronger-discriminant-charge)
in this case. Make the primitive leading coefficients units by the
[simultaneous projective change](tight-quadratics.md#discriminants-on-all-fibres)
preserving both initial forms. Split over a valued algebraic closure
with $T$ of valuation one. For root valuations $t$ counted with
multiplicity, multiplying initial forms gives minimum and maximum
$T$ exponents on the $(2,1)$ face of $B$ equal to
$v+\sum_{t<1/2}t$ and $v+\sum_{t\le1/2}t$. The ordinary face has
minimum $v+\sum_{t<1}t$. The gap from at most two to at least four
forces a root in $(1/2,1)$, and when $v=0$ the first minimum also
forces a root in $(0,1/2)$. These roots come from nonlinear factors
and their valuations occur in the first layer.

In a layer, a group of $m$ roots of common valuation $0<t<1$
contributes $a=m\min(t,1-t)$ to $y$, a positive integer by the
Newton polygon endpoints. For the root count function $N(s)$ of
valuations at least $s$, the two half-interval means on $[0,1]$
are $b+y$ and $b-y$. In either open half a jump of size $m$ at $t$
contributes $a(m-2a)\ge a$ to the integral of squared deviation
from that half's mean, since $2a<m$. Indeed this is the variance
integral of the single step, and cross terms of nonincreasing steps
are nonnegative by integrating products of differences. Subtracting
the diagonal $b$ from $\int_0^1N(s)^2\,ds$ preserves the gains.
The ordered-pair estimate and discriminant degree
$u(u-1)D+2(u-1)e$ give the claimed inequality. In particular
$y_1\ge j$. Equality leaves no midpoint group in the first layer,
hence none in any nested layer. All their differences can then
be included as gains.

## Pricing the marked contact

For any distribution on the fixed marked trajectories let $p=p_a$
be the marking probability at the site, $\alpha=A/n$,
$\beta=\min(p/4,1-p)$, $V=\sum_a(p_a-\alpha)^2/n$. Suppose
$V\le V_*=0.0062$. Put $Y_r=v+\sum_{i\le r}y_i$.
If any later difference is positive then $Y_r\ge r$ by nesting.
At a nondefect the contribution $p(g-\nu_1(P))$ is at most
$rp+\beta(Y_r-r)$. At a defect $Y=Y_r\le r-1$.

* At a nonexceptional defect for $P$ we have $Y\le r-2$.
  Relative to the preceding bound we save at least
  $p-2\beta\ge2\beta$ since the actual contribution is $p(1+Y)$.
* At an exceptional defect for $P$, $Y=r-1$, so add $\beta$.
  The content costs $(p+\beta)v$ against its allowance $v$, giving
  a correction $\beta-v(1-p-\beta)$ in all.

Linear factors and later layers cost their heights by evaluation.
For a first layer of degree $u$ put $k_u=\max(8,3u/5)$ and use
the exact slopes below.

| $u$ | 0 | 2–3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11–45 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $s_u$ | 0 | $\alpha$ | .97 | .8965 | .8646 | .891 | .92 | .91 | .95 | .94 |

Take $\rho=1$, $h=3(u+1)/4$ except in degrees two and three.
For $C$ there take $h=u+3/8$. For $B$ take either $h=u+1/4$
or use $\rho=1/2,21/25$ in degrees two and three respectively
with $h=13/16+\rho(u-1/2)$. Use the same option across sites.

Maximize
$$
 F=p(1+\rho b)+\beta(y-1)-\rho s_u(Q-u/4)
 -(\rho u+1)/2-h(p-\alpha)-k_u(p-\alpha)^2 .
$$
Indeed $(1-\rho)pb$ costs at most $(1-\rho)$ times layer height
by evaluation. Also $\sum_a \rho s_u(Q_a-u/4)\le\rho e$ and
$n(\rho u+1)/2=\rho uD+D+1+\rho u$. The linear deviations sum
to zero. Adding heights and subtracting $\Delta$ leaves constant
at most $w'+r+\sum u_i\le56$ beyond the local maxima and variance.

Ordinary prices maximize over allowed integer $b,y$ with zero gain.
For exceptional prices use the prescribed $y,\epsilon$ and add
$[\beta-v(1-p-\beta)]/r$ to each layer price. Maximize over
$0\le p\le1$ separately in each layer by clipping the two concave
quadratic vertices on either side of $4/5$.

For $C$ add $(k_u-8)V_*$ per layer to the prices. This leaves
variance contribution at most $16V$ on average. Over all degree
pairs of sum at most 45 the maximum sum is
$968559673/13107200000<0.074$ ordinarily and
$24412537049/104857600000<0.233$ exceptionally. The exceptional
states are $v=1,y=(0,0)$ and $v=0,y=(1,0)$. Thus at any defect
$C$ has both bounds $0.074+\beta$ and $0.233$ after separating
the heights and deviations.

For $B$ at fixed degrees let $G$ sum the four ordinary maxima.
Let $J$ be the largest sum of exceptional maxima over profiles
$(v,y_1y_2y_3y_4)$ given by $(0,3000),(0,2100),(1,2000),(1,1100)$
and $(2,1000)$, omitting infeasible profiles. Put
$$
 \begin{aligned}
 \delta&=\max(0,G-J),\quad
 t=\min(2/3,\delta/(\delta+0.159)),\\
 c&=\max(0.074t+(1-t)G,\ 0.233t+(1-t)J),\\
 K&=16t+(1-t)\sum_i k_{u_i}.
 \end{aligned}
$$
If no exceptional profile is possible take $t=2/3$ and only the
first entry for $c$. Use proportion $t$ of the $C$ estimate and
$1-t$ of the $B$ estimate for the same distribution. At a defect
nonexceptional for $B$, its $2\beta$ saving pays for the extra
$\beta$ of $C$ since $t\le2(1-t)$. At a defect exceptional for $B$
use the second entry for $c$. Thus
$$
                  \mathbb E E_f\le56+n(c+KV).
$$
Use the lexicographically smaller $(c,K)$ of the two $B$ options
for each tuple. If $B=0$ take $(0.074,16)$ since there are no defects.

## Covering the absolute excess

There are 4706 nonincreasing four-tuples of $B$ layer degrees in
$\{0,2,3,\ldots\}$ with no successive drop of one and sum at most 43.
At degree $d$ retain only those of sum at most $d-4$. Start $x$
at the ceiling of row W at $(d,9,2)$. Put
$$
 V_x=\min\left(V_*,\min_{(c,K)}\frac{(x-56)/n-c}{K}\right)
$$
including the zero case. The verifier checks positivity, so every
distribution on the words with $E_f\ge x$ has $V\ge V_x$, including
when $V>V_*$.

Use [bounded interpolation](squarefree-layers-half.md#interpolation-by-excess-interval)
with scale $\ell=15877$, support
$(m,W,v,c_{\rm last},C_{\rm grade})=(20000,14624,26896,2203,94275)$
and counts $Z,P,U,R,P_+$. Write $\mathcal M$ for the sum of the
positively shifted counts with shifts $(d,9,2,3d)$. Set
$$
 \begin{aligned}
 S&=((m-1)A+\lfloor n\ell V_x\rfloor)Z-DP+U-nR
      -nP_+(9\ell^2V_x/14+6\ell/25),\\
 y&=\min(\gamma,\lceil S/\mathcal M\rceil-1-10000).
 \end{aligned}
$$
The last subtraction reserves surplus. Every step has $x\le y$
and $S>y\mathcal M$. For the subpopulation in $[x,y]$, the minimum
norm distribution gives the required hit sum for each fixed
marking. Telescoping with loss $\Delta+y$ per step on those same
markings gives a proper section. Continue at $x=y+1$ until
$\gamma$ is covered. Multiply the sections on nonempty intervals
and the nonzero $B$ when present. All are coprime to $H$.

| Degrees | Numbers of intervals in increasing degree order |
|---|---|
| 11–23 | 3, 3, 3, 3, 4, 4, 4, 6, 9, 9, 7, 9, 6 |
| 24–36 | 5, 6, 5, 4, 4, 3, 4, 4, 3, 3, 2, 2, 2 |
| 37–47 | One each |

For example, degree 24 starts at 124845736, with upper endpoints
132239801, 142336430, 155502674, 172537337 and 185129093. The
floors of $(S-y\mathcal M)/(mZ)$ are respectively 118, 118, 118,
117 and 98015. Across all 128 comparisons the smallest floor is
96 at degree 36.

## Independent charge and joint allowance

For $s$ intervals use caps $(26896s+56,14624s)$ and the
[regular charge](residual-deletions.md#population-after-all-cuts)
$\lceil Q_3\phi(d,9;26896s+56,14624s)\rceil$ at the actual degree.
Here $d\ge10$ and all caps fit below $D+1-2600$. The verifier
also replays the length-three alternative using its own degree
ranges and interval counts.

| Alternative | Maximizing degree | Caps there | Maximum charge |
|---|---:|---|---:|
| Mixed, all degrees | 22 | $(242120,131616)$ | 179240428062790232619100887698636800 |
| Mixed, degrees 24–47 | 25 | $(161432,87744)$ | 136242377221982631147329319195989334 |
| Length three | 21 | $(484184,263232)$ | 341726320556025446173841759358156800 |

The alternatives are disjoint and only one quadratic can occur in
an active product of last degree at most three. Some of these caps
exceed $(129200,70700)$, so charge the quadratic separately.
The active weight cap 17 leaves weight at most eight on all other
factors. For any other deletions with the common caps their
combined charge is bounded by
$$
 \max_{4\le j\le8}
 \lceil Q_3\phi(\max(d_j,j+1),j;129200,70700)\rceil
 =157400076630553395243767785005465600
$$
using the [active subproduct bounds](active-products.md#one-definition-and-three-tests).
Thus the joint charge is at most
$499126397186578841417609544363622400$, within the existing
$854248302679247313960229538420326400$ allowance. Charge this
allowance once. With the [mixed-contact baseline](mixed-contact-defect.md#population-and-verification)
an overflow still leaves at least
$146759943553630590310599705471681762236$ regular messages in
the residual census.

Run with assertions enabled. The verifier exposes the independent
maximum as `MAX_CHARGE` and returns it from `verify()`.

    python3 -B scripts/probes/fourth_order_lists/mixed_quadratic_layers.py
