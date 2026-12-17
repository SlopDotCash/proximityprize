# Removing the weight-thirteen cubic at 722,000,000 agreements

In the [active product](active-products.md) setting after
[leading misses](leading-misses.md), every irreducible factor of
last degree three and derivative weight thirteen can be deleted by
a proper section. This written calculation uses two coefficients
together. It bounds the **effect** of defective sites on the marked
excess without requiring an upper bound on their number.

Use any positive interleaving width, one centre, any injective grid
of size $n=2^{30}$ over a prime field of size at least $P_{\rm BLS}$,
$D=2^{29}-1$, $A=722000000$, $\gamma=A-D+4=185129093$.
Write $H$ for the primitive factor over the packed field $F(X)$,
$d$ for total jet degree and $\Delta$ for discounted degree.
Leading misses gives $d\ge15$ and row W at $(37,13,3)$ gives
$d\le36$. For each remaining regular trajectory $f$ choose a fixed
marking $I_f$ of $A$ hits. Its excess
$E_f=\sum_{a\in I_f}g_a-\Delta$ uses the free contact orders $g_a$.

If any term of weight thirteen has positive-slot length four,
[adjacent layers](adjacent-layers.md#covering-the-integer-excesses)
supplies the required section. Assume henceforth that no such term
occurs. Use the coefficients of [adjacent defect](adjacent-defect.md#the-identity)
with subscripts denoting exponents in slots one through four,
$$
 C=H_{(0,0,0,3)},\qquad
 B=H_{(1,2,0,2)}+2H_{(2,0,1,2)}+2H_{(0,3,1,1)} .
$$
These are bivariate in $X,Y_0$, with heights in weights $(1,D)$
at most $\Delta-3D+12$ and $\Delta-5D+13$. The last-partial
exclusion gives $C(X,f)\ne0$. If $B\ne0$, include it in the final
section so that $B(X,f)\ne0$ on all words used below.

## The equality case at a defective site

Put $T=X-a$, $Z=Y_0-y_a$ and $g=g_a$. Write $\nu_i$ for the
minimum of $iu+j$ on translated terms $T^uZ^j$, infinite for zero.
The local bounds and identity of adjacent defect give
$$
 \begin{aligned}
 g&\le\min(\nu_1(C)+3,\nu_2(C)+1),\\
 g&\le\min(\nu_1(B)+5,\nu_2(B)+1),\\
 5T C_{[g-1]}+Z^2 B_{[g-1]}&=0,
 \end{aligned}
$$
where brackets select the $(2,1)$ homogeneous part. At a defective
site $\nu_2(C)=\nu_2(B)=g-1$. All exponents of $T$ in $B_{[g-1]}$
are between one and three. Indeed the corresponding exponents in
$C_{[g-1]}$ lie between zero and two by $\nu_1(C)\ge g-3$.

Call a defective site exceptional when $\nu_1(B)=g-5$. Here all
$T$ exponents on the ordinary initial form of $B$ are at least five.
For a term with $u+j=g-5$, use the
[translated block](leading-misses.md#a-weight-layer-of-the-last-coefficient)
of degree $t=5+j$ and weight minus parameter exponent $z=13-u$.
Its transformed $V$-weights are at least $g+z-t=13$ and at most
13. If $u\le4$, the input $h$-weights are at least nine, and the
weight-thirteen rows of length below five vanish. Set $V_0=h_0=1$
at fixed degree and relax the degree restriction. The 39 columns
of weight thirteen in the $V$ variables have rank 39 on the
forced zero rows, so this block vanishes. The verifier checks
this rank and the adjacent identity with rational pivots whose
absolute numerators and denominators are below $2^{200}$.

## A stronger discriminant charge

Suppose $B\ne0$. Use the [squarefree decomposition](squarefree-layers-half.md#layer-estimate-for-arbitrary-length)
of $B$ over the algebraic closure of the constants. Write $v$ for
the site order of the content. For each $i\ge1$ let $F_i$ be the
product of the distinct primitive nonlinear factors occurring at
least $i$ times. Write $u_i=\deg_{Y_0}F_i$, $b_i=\nu_1(F_i)$,
$y_i=\nu_2(F_i)-b_i$. These sequences are nonincreasing and
$0\le y_i\le\min(b_i,u_i-b_i)$. Linear factors have zero difference.
At an exceptional site,
$$
 v+\sum_i y_i=4,\qquad 0\le v\le3.
$$
The second bound follows from the maximum exponent on the $(2,1)$
initial form. Thus all positive differences occur in the first
five layers.

For a nonempty layer of height $uD+e$, the
[all-fibre discriminant estimate](tight-quadratics.md#discriminants-on-all-fibres)
can be strengthened to
$$
 \sum_a \frac{b_a(b_a-1)+y_a^2+\epsilon_a}{2(u-1)}
 \le uD/2+e .
$$
Use zero cost on empty layers. Set $\epsilon_i=0$ except at
exceptional sites. There put $j=1+\mathbf1_{v=0}$. We claim
$y_1\ge j$ and may take
$$
 (\epsilon_1,\ldots,\epsilon_5)=
 \begin{cases}
 (j,0,0,0,0)&y_1>j,\\
 (y_1,\ldots,y_5)&y_1=j .
 \end{cases}
$$

To prove this, make leading coefficients units by the simultaneous
projective change in the cited estimate. Substitution
$Z\mapsto Z/(1+\theta Z)$ and multiplication by a power of
$1+\theta Z$ preserve both initial forms. Split over a valued
algebraic closure with $T$ of valuation one. For root valuations
$t$ counted with multiplicity, the least and greatest $T$ exponents
on the $(2,1)$ initial form of $B$ are
$v+\sum_{t<1/2}t$ and $v+\sum_{t\le1/2}t$ respectively. The least
on the ordinary initial form is $v+\sum_{t<1}t$. These formulas
follow by multiplying initial linear forms, with both extremes
surviving. The gap from at most three to at least five forces
a valuation in $(1/2,1)$. When $v=0$ the lower bound one also
forces a valuation in $(0,1/2)$. Neither can come from a primitive
linear factor, so both requirements persist in the first layer.

In any layer a group of $m$ roots of valuation $0<t<1$ has
$mt$ integral by the endpoints of the Newton polygon segment.
Its contribution to $y$ is $m\min(t,1-t)$, a positive integer.
Thus $y_1\ge j$. Equality leaves exactly one such group in each
required open half, contributing one, and no midpoint group.
Each nested sublayer retains a subset of the roots, so each group
that remains contributes one there too.

For the layer let $N(s)$ count roots of valuation at least $s$.
On the two half intervals in $[0,1]$ its means are $b+y,b-y$.
The discriminant numerator before averaging is bounded below by
$\int_0^1 N(s)^2\,ds-b$. On either half starting at $a=0,1/2$,
the integral of squared deviation from its mean $M$ equals
$$
 \int_a^{a+1/2}N(s)(N(s)-1)\,ds-M(M-1)/2 .
$$
This is integral. The constant endpoint contribution is integral,
and an interior jump by $m$ at $t$ contributes
$m(2N_{\rm after}+m-1)(t-a)$, integral since $mt$ is integral
and $m(2N_{\rm after}+m-1)$ is even. Each half with an interior
jump therefore adds at least one above the mean-square estimate.
This proves the claimed gains, separately for each layer.

## Combining the two estimates

Use any distribution on the fixed marked trajectories. Write $p=p_a$
for the marking probability at a site, $\alpha=A/n$,
$\beta=\min(p/4,1-p)$ and $V=\sum_a(p_a-\alpha)^2/n$.
Suppose $V\le0.0062$. As in [the defective-site bound](adjacent-defect.md#how-many-defective-sites-are-necessary)
the three squarefree layers of $C$ give
$$
 \mathbb E E_f\le15+n(0.111+24V)+\sum_{\rm defective}\beta .
$$
Here only the second contact bound loses one unit on defective
sites. If $B=0$ there are none and this estimate suffices.

For nonzero $B$ put $Y=v+\sum_{i=1}^5 y_i$ and $l=g-\nu_1(B)$.
At an ordinary site $l\le\min(5,Y)$ by the usual truncation of
nested layers. A positive difference beyond layer five would already
saturate the minimum. Thus $pl\le5p+\beta(Y-5)$. At a defective
site outside the exceptional set, $l\le\min(4,1+Y)$ by integrality
and the same truncation. Relative to the preceding bound this saves
$p-2\beta\ge2\beta$. At an exceptional site $l=5$, $Y=4$, so the
extra cost is $\beta$.

After charging the linear factors and later layers by evaluation,
the content term $(p+\beta)v$ leaves slack $v(1-p-\beta)$ against
its ordinary root budget. For each of the first five layers set
$k_u=\max(8,3u/5)$, $h_u=3(u+1)/4$. Use the exact slopes of
[squarefree layers](squarefree-layers-half.md), changing only
$s_8,s_9,s_{10}$ to $0.92,0.91,0.95$. Define
$$
 \begin{aligned}
 F_u(p,b,y,\epsilon)={}&p(b+1)+\beta(y-1)
 -s_u\left(\frac{b(b-1)+y^2+\epsilon}{2(u-1)}-u/4\right)\\
 &-(u+1)/2-h_u(p-\alpha)-k_u(p-\alpha)^2 .
 \end{aligned}
$$
For $u=0$ set $b=y=\epsilon=0$ and take zero discriminant cost.
Summing the discriminant correction over sites costs at most
$s_u(e-u/2)\le e$ for a layer of height $uD+e$. The linear terms
sum to zero. Also $n(u+1)/2=(u+1)D+u+1$. Thus summing the five
costs and subtracting $\Delta$ leaves at most
$13+5+\sum u_i\le49$ beyond the local maxima and quadratic terms.

For each nonincreasing five-tuple $(u_i)$ with entries zero or at
least two and sum at most $d-5$, compute two bounds.

* $G$ is the sum of the five maxima of $F_u$ with $\epsilon=0$,
  over $0\le p\le1$, integer $0\le b\le u$ and
  $0\le y\le\min(b,u-b)$.
* $J$ is the maximum over exceptional patterns. Enumerate the ten
  possibilities given by $0\le v\le3$, nonincreasing $y_i\ge0$,
  $v+\sum y_i=4$, $y_1\ge1+\mathbf1_{v=0}$. Discard any with
  $2y_i>u_i$. For each pattern sum the five maxima at those $y_i$
  with the proved $\epsilon_i$, adding
  $(\beta-v(1-p-\beta))/5$ to each expression before maximizing.
  If no pattern is possible, omit $J$.

Allowing independent $p$ in the five maxima gives an upper bound.
Each maximum in $p$ is attained at the clipped stationary point
on one of $[0,4/5]$, $[4/5,1]$. The verifier uses rational arithmetic
on both intervals for all 3350 tuples with sum at most 31.

Take fraction $t$ of the $C$ estimate and $1-t$ of the $B$ estimate.
If $J$ is absent take $t=1/2$. Otherwise put
$z=\max(0,G-J)$ and $t=\min(1/2,z/(z+1/5))$. A nonexceptional
defective site contributes no extra cost since $2(1-t)\ge t$.
For an exceptional site use $\beta\le1/5$. Hence
$$
 \begin{aligned}
 c&=\max\big((1-t)G+0.111t,\ (1-t)J+0.311t\big),\\
 K&=(1-t)\sum_i k_{u_i}+24t,\\
 \mathbb E E_f&\le60+n(c+KV).
 \end{aligned}
$$
Omit the second entry if $J$ is absent. Use $(c,K)=(0.111,24)$
for $B=0$. Both estimates use the same distribution.

## Interpolation and charge

For each $15\le d\le36$ start with $x_0$ the ceiling of row W
at $(d,13,3)$ in [active products](active-products.md#one-definition-and-three-tests).
Through degree 32 split $[x_0,\gamma]$ at
$\lfloor(x_0+\gamma)/2\rfloor$, assigning ties once. For degrees
33 through 36 take one interval. For each interval $[x,y]$ use
$$
 V_x=\min_{(c,K)}\frac{(x-60)/n-c}{K},
$$
over the allowed tuples and the zero case. Each lies strictly
between zero and $0.0062$, so every distribution on the interval
has $V\ge V_x$ even when $V>0.0062$.

Use [bounded interpolation by excess interval](squarefree-layers-half.md#interpolation-by-excess-interval)
with $(m,W,v,c_{\rm last},C_{\rm grade})=(20000,14624,26896,2203,94275)$,
scale $15877$ and **absolute** excess. For the same fixed markings
at every quotient step, charge $y$ times the sum of shifted counts
with shifts $(d,13,3,3d)$. The matrix below reports the minimum
floor of surplus after debit and quotient loss divided by $mZ$,
where $Z$ is the starting monomial count. Multiply the resulting
proper sections and the nonzero $B$ when present. This adds at
most $d-5$ to total degree and zero to derivative weight.

| Degrees | Intervals | Minimum floor | At degree | Aggregate caps | Maximum charge |
|---|---:|---:|---:|---|---:|
| 15–32 | 2 | 9297 | 31 | $(53819,29248)$ | 162801578852633145555176267599663256 |
| 33–36 | 1 | 671 | 33 | $(26927,14624)$ | 91859336373289704056355183327002018 |

For $s$ intervals the [regular charge](residual-deletions.md#population-after-all-cuts)
is $\lceil Q_3\phi(d,13;26896s+d-5,14624s)\rceil$. In the separate
length-four case adjacent layers uses at most three intervals with
caps at most $(80744,43872)$ and maximum charge
$205032573688074279463436194799943680$. This is the maximum over
both alternatives. At most one such cubic can occur by the active
last-degree cap. All sections fit the common $(129200,70700)$
deletion allowance, so when using that allowance count the deletion
only once. Other weights remain separate obligations.

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/mixed_cubic_layers.py)
with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/mixed_cubic_layers.py
