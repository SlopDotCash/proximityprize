# Shortest top-weight terms at weights nine and thirteen

Use the [active product](active-products.md) setting after the
[leading coefficient exclusions](leading-misses.md). At $A=722000000$
agreements an active irreducible factor of last degree $q=2$ or $3$
and derivative weight $w=4q+1$ can be removed by a proper section
whenever **any weight-$w$ positive-slot monomial of length $q+1$
has a nonzero coefficient**. In particular, this includes the case
where $[Y_4^q]H$ depends on $Y_1$. The conclusion is a written
deletion test with [exact arithmetic](../../../scripts/probes/fourth_order_lists/adjacent_layers.py).
It leaves the case of longer top-weight terms open.

Take any injective grid of size $n=2^{30}$ over a prime field of
size at least $P_{\rm BLS}$, any positive interleaving width packed
over $F$, one centre and message degree at most $D=2^{29}-1$.
Write $H$ for the primitive irreducible over $F(X)$, $d$ for total
jet degree, $\Delta$ for discounted degree, $g_a$ for forward order
and $\gamma=A-D+4=185129093$. For each remaining regular trajectory
choose one set $I_f$ of $A$ hits. Its integral excess
$E_f=\sum_{a\in I_f}g_a-\Delta$ is at most $\gamma$ and at least
the row W bound of [active products](active-products.md#one-definition-and-three-tests).
Leading misses gives $d\ge11$ for $q=2$ and $d\ge15$ for $q=3$.
The active degree caps are 47 and 37 respectively. Row W at
$(37,13,3)$ gives ceiling $185645538>\gamma$, reducing 37 to 36.

## Pricing the first layers by their actual degrees

Fix a nonzero coefficient $B(X,Y_0)$ of a top-weight monomial of
length $r=q+1$. It has ordinate degree at most $d-r$ and height
at most $\Delta-rD+w$ for weights $(1,D)$. Include $B$ in the
section, so every trajectory still under consideration has nonzero
evaluation of $B$. For the orders $\nu_i$ minimizing $iu+b$ on
translated terms $(X-a)^u(Y_0-y_a)^b$, we have
$$
 g_a\le\min(\nu_1(B)+r,\nu_2(B)).
$$
Indeed the [top-weight bound](top-jet-contact.md#statement) has
minimum length $r$ here. In the forward substitution, taking any
lower slot in place of the corresponding free variable would
decrease derivative weight. Thus the coefficient of the same
positive-slot monomial in the free variables is exactly
$T^r B(a+T,y_a+TU_0)$.

Use the [layer decomposition](squarefree-layers-half.md#layer-estimate-for-arbitrary-length)
of $B$. For a distribution on the marked trajectories let $p=p_a$
be the probability of using site $a$, $\alpha=A/n$ and
$V=n^{-1}\sum_a(p_a-\alpha)^2$. In layer $j$ take the product of
the distinct primitive nonlinear factors of multiplicity at least
$j$, over the algebraic closure of the constants. Write $u_j$ for
its ordinate degree, $b_j$ for its first order and $y_j$ for the
second order minus the first. Empty layers have all three zero.
A positive difference in a layer beyond $r$ entails a positive
difference in each of the first $r$ layers. Hence, writing $v$ for
content order and $l$ for the combined first order of linear factors,
$$
 g_a\le v+l+\sum_j b_j+\min(r,v+\sum_{j=1}^r y_j).
$$
Use $\beta=\min(9/50,p,1-p)$ on the second argument of the minimum
and $p-\beta$ on the first. Since $p+\beta\le1$,
$$
 pg_a\le v+pl+p\sum_{j>r}b_j+
 \sum_{j=1}^r\big[p(b_j+1)+\beta(y_j-1)\big].
$$
The first three terms sum to at most their corresponding heights by
evaluation. For one of the first $r$ layers omit $j$ and write its
height as $uD+e$. We have $0\le y\le\min(b,u-b)$ and the
[all-fibre discriminant inequality](tight-quadratics.md#discriminants-on-all-fibres)
gives $\sum_a C\le uD/2+e$ for
$C=(b(b-1)+y^2)/(2(u-1))$, with $C=0$ for the empty layer.
Each nonempty layer is squarefree and has degree below characteristic.

Let $V_*=62/10000$. For $K\in\{8,10,12,16,24\}$ put
$k_u=\max(K,3u/5)$ and take the following $(s,h)$.

* For $u=0$ use $(0,1)$ and for $u=2$ use $(\alpha,5/2)$.
* For $u\ge3$ put $h=3(u+1)/4$. For $3\le u\le7$ take $a$ in
  order from $(2,2,3,4,5)$ and set
  $s=\min(1,(u-1)(\alpha+(2a+3-2h)/(4k_u))/a)$.
  For $u\ge8$ use $s=94/100$.

For every integer state $0\le b\le u$, $0\le y\le\min(b,u-b)$,
use $(i,j)=(0,9/50)$ and, when $y=0$, also $(1,0),(-1,1)$.
With $t=b+1+i(y-1)$ define $P_K(u)$ as the maximum over these
states and lines of
$$
 \alpha t+j(y-1)-s(C-u/4)-(u+1)/2+
 \frac{(t-h)^2}{4k_u}+(k_u-K)V_* .
$$
Indeed $p(b+1)+\beta(y-1)$ is at most the maximum of
$pt+j(y-1)$ on the indicated lines. Subtracting
$h(p-\alpha)+k_u(p-\alpha)^2$ gives a concave quadratic whose
maximum over the reals accounts for the square above.

When $V\le V_*$, summing over sites cancels the linear deviations
and bounds the corrected quadratic contribution by $nKV$.
Also $s\sum_a(C-u/4)\le s(e-u/2)\le e$ and
$n(u+1)/2=(u+1)D+u+1$. Thus the layer costs at most
$$
 uD+e+D+u+1+n(P_K(u)+KV).
$$
For $d\in[d_0,d_1]$ maximize $\sum_{j=1}^r P_K(u_j)$ over
$u_j\in\{0,2,3,\ldots\}$ with $\sum_j u_j\le d_1-r$ and call
the result $C_K$. This relaxation drops the nesting constraint.
Adding heights and subtracting $\Delta$ yields
$\mathbb E E_f\le d_1+w+n(C_K+KrV)$.
Consequently on any interval of integral excess starting at $x$,
every distribution has variance at least
$$
 V_x=\max_K \frac{(x-d_1-w)/n-C_K}{Kr}.
$$
The verifier checks $0<V_x<V_*$ at every step, so this also
covers distributions of variance above $V_*$.

## Covering the integer excesses

Use [interpolation by excess interval](squarefree-layers-half.md#interpolation-by-excess-interval)
with the fixed markings above and **absolute** excess. Use its
bounded support $(m,W,v,c,C)=(20000,14624,26896,2203,94275)$,
scale $\ell=15877$ and counts $Z,P,U,R,P_+$.
For the minimum-norm distribution, first variation and the orders
$\lfloor m+\ell\sqrt{V_x/V}(p_a-\alpha)\rfloor$ give cutoff
$L=(m-1)A+\lfloor n\ell V_x\rfloor$. Round $\sqrt{V_x}$ strictly
up to the next millionth $h_x$ for the linear error. The surplus
before charging the interval endpoint is
$$
 S_x=LZ-DP+U-nR-nP_+(9\ell^2 V_x/14+3\ell h_x).
$$
Let $\mathcal M$ sum the support counts after subtracting all
positive multiples of $(d_0,w,q,3d_0)$ in degree, weight, last
degree and grade. Start $x$ at the ceiling of row W for $(d_0,w,q)$.
Choose $y=\min(\gamma,\lceil S_x/\mathcal M\rceil-1)$.
The verifier checks $x\le y$ and $S_x-y\mathcal M>0$.
The cited telescoping argument with step cutoff $L-i(\Delta+y)$
therefore gives a proper section for the words marked in $[x,y]$.
Continue at $y+1$ through $\gamma$, omitting empty populations.

| $q$ | $d$ | First $x$ | Intervals | Minimum floor of $(S_x-y\mathcal M)/Z$ |
|---|---|---:|---:|---:|
| 2 | 11–14 | 101309944 | 4 | 5 |
| 2 | 15–16 | 107572371 | 5 | 33 |
| 2 | 17 | 111003176 | 6 | 112 |
| 2 | 18 | 112801972 | 10 | 20 |
| 2 | 19 | 114659983 | 11 | 18 |
| 2 | 20 | 116579136 | 13 | 11 |
| 2 | 21 | 118559274 | 18 | 5 |
| 2 | 22 | 120598841 | 10 | 11 |
| 2 | 23 | 122695350 | 7 | 41 |
| 2 | 24–25 | 124845736 | 5 | 43 |
| 2 | 26–47 | 129294561 | 4 | 25 |
| 3 | 15–20 | 145284142 | 2 | 158 |
| 3 | 21–23 | 154504134 | 2 | 7 |
| 3 | 24–27 | 159567349 | 3 | 54 |
| 3 | 28–36 | 166858038 | 2 | 78 |

For a row with $t$ intervals multiply their sections and $B$.
Each is coprime to $H$ and the product has caps
$(tv+56,tW)$. Its [regular section charge](residual-deletions.md#population-after-all-cuts)
is at most $\lceil Q_3\phi(d_1,w;tv+56,tW)\rceil$ since
$d_1\ge w+1$. The largest single-factor ceilings are
$341726320556025446173841759358156800$ at $q=2,d=21$ and
$205032573688074279463436194799943680$ at $q=3,d=24$ through $27$.
An active product has last degree at most three, so at most one of
these factors occurs. These ceilings concern that factor alone.

~~~sh
python3 -B scripts/probes/fourth_order_lists/adjacent_layers.py
~~~
