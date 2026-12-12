# Site-dependent interpolation orders at half rate

For $n=2^{30}$ and $k=2^{29}$, take any injective grid over a prime
field $p\ge P_{\rm BLS}$ and any positive interleaving width.
At every centre **723,310,559 agreements** suffice to keep the list
within $\lfloor p/2^{128}\rfloor$. Thus **350,431,265 errors** are
safe and the first failure is at least **350,431,266**, a gain of
6,371 errors over [ordinary volume](volume-half.md). This is a
computer-assisted written bound. The exact crossing remains open.

The key case is a quadratic in the last slot. Its highest-weight
coefficients can vanish on a fixed set of fibres, even for words
that miss those sites. Raising interpolation orders there turns
the missed-site roots into a saving in the quotient calculation.

## A fixed set of sites

Use [the packed half-rate setup](half-cuts.md) with $A=723310559$,
$D=k-1$ and $\gamma=A-D+4=186439652$. Let $G$ be the current nonempty
squarefree product of primitive last-slot factors. Write $d,w,q,\mu$
for its total jet degree, derivative weight, last degree and degree
for the grading $3t+2x$, where $t$ counts all jet factors and $x$
counts those of positive order. Use discounted degree $\Delta$ with
weights one on $X$ and $D-i$ on $Y_i$. Write $g_a$ for forward contact
at the received point $(a,y_a)$. At any regular solution of one
factor off the others, every set $I$ of $A$ hits satisfies
$$
 s_I=\sum_{a\in I}g_a\le\Delta+\gamma,
$$
by differentiating $G$ in $Y_4$ and summing orders at least $g_a-1$.

Suppose $(w,q)=(8,2)$. Put $Y=Y_0$, $B=[Y_4^2]G\ne0$ and
$M=\deg_Y B$. For $M\le9$ keep the
[frequency estimate](filtered-incidence.md#high-contact-on-the-quadratic-product)
with discounted allowance $\eta_F=\Gamma+8=132727667$.
For $M\ge10$ put $e=\Delta+8-12D$. Then $\Delta+8\ge Dd$,
$d\ge M+2\ge12$, $\mu\ge3M+10\ge40$ and $e\ge0$.
On a band $e_0\le e\le E<2D$ we have $d\le13$, $M\in\{10,11\}$
and $\mu\le3\cdot13+2\cdot8=55$. Define
$$
 J=M-7,\qquad c_J=(J-1)A-JD+8,\qquad H_* = E-(J-3)D .
$$

**Claim.** There is a set $H$ of sites determined by $G$ and the
centre, with $h=|H|\le H_*$, such that outside at most eleven
polynomials every choice of $I$ satisfies
$$
             s_I\le\Delta+c_J+2|I\cap H|-h.                 \tag{1}
$$

Write $C_i$ for the sum of the coefficients of positive-slot
monomials of weight eight and length $i$, so $C_2=B$. The
[variation lemma](cubic-variation.md#a-general-coefficient-lemma)
uses the polynomials
$$
 K_2=B,\quad K_3=B_Y+C_3,\quad
 K_4=B^{[2]}+\partial_Y C_3+C_4
$$
with $B^{[2]}$ the second Hasse partial in $Y$. Choose the largest
$j$ from $2$ to $J$ with $K_j\ne0$, and set $H=\{a:g_a\ge8+j\}$.
On $H$ both $B(a,Y)$ and $K_j(a,Y)$ vanish identically.
Indeed [maximal-weight divisibility](filtered-incidence.md#high-contact-on-the-quadratic-product)
makes every weight-eight coefficient on the fibre divisible by
$(Y-y_a)^{g_a}$, and $\deg_Y C_i\le13-i$.

* For $j=J$ the contact is at least $M+1$ and at least eleven.
  All relevant coefficients vanish by their degrees.
* For $M=10,j=2$ we have $B_Y=-C_3$. On $H$ divisibility by
  $(Y-y_a)^{10}$ forces this derivative of degree at most nine to
  vanish on the fibre. Thus $B(a,Y)$ is constant and divisible
  by the same power, hence zero.
* For $M=11,j=3$, $C_3,C_4$ vanish on those fibres. The identity
  $K_4=0$ forces $B^{[2]}(a,Y)=0$. Thus $B(a,Y)$ has degree at
  most one and vanishes by divisibility. Then $K_3(a,Y)=0$ too.
* For $M=11,j=2$, $K_3=K_4=0$ imply $C_3=-B_Y$ and
  $C_4=B^{[2]}$. On $H$ the latter vanishes since its degree is
  at most nine. The same degree and divisibility argument gives
  $B(a,Y)=0$.

Here the characteristic exceeds thirteen. The leading ordinate
coefficient of $B$ has $X$-degree at most $e-(J-3)D$, proving
$h\le H_*$. Exclude the at most $d-j\le11$ polynomial roots
of $K_j$ over the rational function field. The nonzero
$K_j(X,f)$ has degree at most $\Delta-jD+8$. Its orders at chosen
hits are at least $g_a-j+1-\mathbf1_H(a)$ by the variation lemma,
and each site in $H\setminus I$ contributes at least one further
root. Summing proves (1), since $(j-1)A-jD+8\le c_J$.

## Changing the starting orders

Choose an integer $l>0$. Raise the local order from $m$ to $m+2l$
precisely on $H$, keeping all jet caps fixed. Use step orders and
strict discounted cutoffs
$$
 m_{ia}=(m+2l\mathbf1_H(a)-ig_a)_+,\qquad
 L_i=mA-i(\Delta+\gamma)+\min(i,l)(\gamma-c_J+h).
$$
Every retained word has $\sum_{a\in I}m_{ia}\ge L_i$. Indeed with
$r=\min(i,l)$ use (1) for $r s_I$ and the ordinary derivative bound
for $(i-r)s_I$. The residual term $2(l-r)|I\cap H|$ is nonnegative.

Use the [telescoping spaces](telescoping-quotient.md#the-chain-of-spaces)
with the [graded caps](graded-tilt.md#the-quotient-test)
$(v-id,W-iw,c-iq,C-i\mu)$ at step $i$. Let $S_i$ be global
dimension with cutoff $L_i$, $B_i$ global dimension on those
same caps with cutoff $L_{i-1}-\Delta$ for $i\ge1$, and $R_i$
the sum of exact local image dimensions at orders $m_{ia}$.
Multiplication by $G$ still injects the next local image because
$m_{i+1,a}=(m_{ia}-g_a)_+$. The hit inequality above gives global
vanishing on the retained words. By additivity and primitivity,
$B_i$ counts all multiples in the preceding source. If every test
failed to escape the multiples then $S_{i-1}-B_i\le R_{i-1}-R_i$.
Summing through the first empty jet support gives
$$
                   S_0-R_0\le\sum_{i\ge1}(B_i-S_i).
$$
This cancellation uses exact intermediate dimensions and allows
either sign. The cutoff difference is $c_J-h$ for $1\le i\le l$
and $\gamma$ thereafter.

If $0\le h<c_J$, (1) gives $s_I\le\Delta+2c_J$ and we use the
ordinary Middle frequency test since $2c_J\le\eta_F$. Otherwise
$h\ge\max(0,c_J)$. Let $Z(t,b,r,u)$ count jets with total, weight,
last and graded caps $t,b,r,u$, taking zero for negative caps.
A jet of total degree $t$ and weight $b$ contributes
$(L-Dt+b)_+$ at cutoff $L$.

For the early differences use
$$
 T_-=\sum_{i=1}^{l}Z\left(
 \min\left(v-13i,\left\lfloor\frac{mA-i(12D+E-8)}D\right\rfloor\right),
 W-8i,c-2i,C-55i\right).
$$
These jets belong to the true support since $d\le13,\mu\le55$.
Their smaller cutoff $L_{i-1}-\Delta=mA-i\Delta+(i-1)(h-c_J)$
is at least $mA-i(12D+E-8)\ge Dt$. Each therefore contributes
exactly $-(h-c_J)$ and all omitted terms are nonpositive.

For the positive tail put $U=l(\gamma-c_J+H_*)$ and take
$$
 T_+=\gamma\sum_{i>l}Z\left(
 \min\left(v-12i,\left\lfloor
 \frac{mA+U+W-i(12D+e_0+\gamma)+\gamma-1}{D}
 \right\rfloor\right),W-8i,c-2i,C-40i\right).
$$
This enlarges the support. A positive contribution requires
$L_i+\gamma-Dt+b\ge1$. Use $b\le W-8i$, $\Delta+8\ge12D+e_0$
and $h\le H_*$ to get the displayed threshold. Each contribution
is at most $\gamma$.

Write $Z,P,U_{\rm wt}$ for the initial jet count and its degree
and weight moments. Let $\rho_s$ bound the local rank at order $s$
on the unchanged caps. With $S=mAZ-DP+U_{\rm wt}-n\rho_m$,
a sufficient strict comparison is
$$
      S-T_+-h(\rho_{m+2l}-\rho_m)+(h-c_J)T_->0.             \tag{2}
$$
Here the rank cost is $(n-h)\rho_m+h\rho_{m+2l}$, so both rank
bounds have nonnegative multiplicities. Dropping positive-part
corrections in the initial source is safe. The expression is affine
in $h$, hence the endpoints $\max(0,c_J)$ and $H_*$ suffice.

[AdaptiveOrder.lean](../../../ArkLib/Research/ProximityGap/Frontier/AdaptiveOrder.lean)
proves that the two contact inequalities imply the cutoff after
truncation, checks both signed width bounds, and gives the existence
of a successful dimension comparison from the initial, net and final
bounds. The variation inputs, dimensions and geometry are separate.

## Numerical certificate

Keep [the primary setup and ordinary deletion tests](half-cuts.md)
with $\ell=33$ and the supports below. The primary cutoff is
$1679347533734$ with margin $2117057435099756169066$.

| Support | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2330 | 1714 | 3100 | 428 | 10985 |
| Light | 2000 | 1448 | 2696 | 200 | 9442 |
| Middle | 16000 | 11584 | 21568 | 1520 | 75536 |
| Linear | 320000 | 232384 | 431360 | 43392 | 1511008 |
| Quadratic | 200000 | 143452 | 269600 | 18400 | 943000 |

Use Light unchanged in purpose, including the final low-contact
comparison. Middle retains the two weight-nine alternatives with
saving $15000000$ and excess $4368854954$, the weight-ten test,
the large linear test and the frequency test. For $M\ge10$ use
(2) on Middle through $e=850000000$ with the following bands.
Here $c_3=-163991607,c_4=22448041$. The ranks at orders
$16000,16048,16028$ respectively are
$2063549154583471213614$, $2079261171909161579910$ and
$2072706716815034804308$.

| $[e_0,E]$ | $J$ | $l$ | Minimum of (2) |
|---|---:|---:|---:|
| $[0,750000000]$ | 3 | 24 | 579275699543722699581843 |
| $[0,750000000]$ | 4 | 24 | 369581589257609015964276518 |
| $[750000000,850000000]$ | 3 | 14 | 12879048157030417253944674 |
| $[750000000,850000000]$ | 4 | 14 | 143799488482332732340927888 |

Above this range with $M\ge10$ use Quadratic with
$(d,w,q,\eta,e_{\rm lower},\mu_0)=(12,8,2,\gamma,850000000,40)$.
This covers $d\ge14$ since then $e\ge2D$. For Linear keep degrees
through $(28,26,23,20,15,9)$ at weights four through nine. Test
one above each cap and at $(3,10,1)$. Omit Graded linear as in
[ordinary volume](volume-half.md).

| Ordinary support | Tests | Weakest triple | Minimum margin |
|---|---:|---|---:|
| Light | 3 | $(4,12,1)$ | 5547192165303036381401 |
| Middle | 5 | $(3,10,2)$ | 122285045362023421726158665 |
| Linear | 7 | $(10,9,1)$ | 303936814977317994457653829715 |
| Quadratic | 1 | $(12,8,2)$ | 277043179506888333619868467295357 |

Use [the three-dimensional charges](half-cuts.md#charges) with
aggregate pairs $(93,51),(93,11),(39,11),(93,8)$ in the table
order. The raised orders leave all Middle jet caps intact. At
each stage choose one applicable branch and delete one missed
factor. Each deletion consumes at least four units of weight,
and the $52n^2$ reserve covers all exceptions, including the
at most eleven variation roots per applicable step.
The inequalities $n^2-11\ge n(A-D)$ and $150+300kn/A<n^2$
hold. The 4,424 cofactor checks pass. The largest starting degree
or weight cap including twice the primary caps is $431360<k-2600$.
Also $6A\ge n$, $10(A-k)\ge n$, $p>k+1300$, and every initial
threefold degree times $(k+80)^3$ is covered by its charge below $p$.

Over the 115 isolated pairs use the [ordinary volume subtraction](graded-volume.md)
at $(15,8)$ and the previous charges elsewhere. The maximum occurs
at $(15,8)$ and rounds up to $146382387859853961968721180274184786395$.
Including all four deletion charges, the full sum rounds up to
**153112602213260751140025086560539236539**, leaving
$982585408697905288797067966362287946$ below the minimum sponsor budget.

## Limit of these fixed tests

At $A-1$ the Linear margin at $(10,9,1)$ is
$-216453987265589444772958475522$. Its margin is strictly increasing
throughout $[k,A]$. To see this, extend the ordinary test to real
agreement parameter $a$ using the same positive parts. Its corrected
surplus has slope at least $mZ(m-1,W,c,C)$ away from breakpoints,
since each initial jet of degree below $m$ earns slope $m$ and all
others earn nonnegative slope. For the loss use
$$
 (u+\gamma_a)_+-u_+,\quad
 u=ma+W-i(10D+\gamma_a)-Dt,\quad\gamma_a=a-D+4 .
$$
There are at most $b=\min(c,\lfloor W/9\rfloor,\lfloor v/10\rfloor)=25820$
steps. At each step fully charged jets have slope one. Since
$0<\gamma_a<D$, at most one degree is partially charged, with slope
$m-i+1\le m$ per jet. At any one degree the number of jets is at
most the unrestricted number $F(W+1)$ of positive-slot partitions
with weight at most $W$, since the zero-slot exponent is determined.
Thus the margin slope is at least
$$
 mZ(m-1,W,c,C)-b\big(Z+mF(W+1)\big)
 =275251102771782825155508640700>0 .
$$
Continuity across the finitely many breakpoints proves the assertion.
This rules out any smaller admissible agreement parameter for the
specified tests. It gives no lower bound on the actual list size.

Run the [verifier](../../../scripts/probes/fourth_order_lists/adaptive_order.py)
with assertions enabled to check the displacement identities through
degree thirteen, the ranks by two counts on Middle, all quotient
signs and the rational population sum.

~~~sh
python3 -B scripts/probes/fourth_order_lists/adaptive_order.py
~~~
