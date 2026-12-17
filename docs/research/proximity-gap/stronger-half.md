# A wider adaptive range and two linear cases at half rate

At $n=2^{30}, k=2^{29}$ on every injective grid over a prime field
$p\ge P_{\rm BLS}$ and at every positive interleaving width, at most
$\lfloor p/2^{128}\rfloor$ words have **723,291,061 agreements** or
more with a fixed centre. Thus **350,450,763 errors** are safe and
the first failure is at least **350,450,764**, improving
[adaptive order](adaptive-order.md) by 19,498 errors. This is a
computer-assisted written proof. The exact crossing remains open.

Use the packed scalar setup of [half cuts](half-cuts.md) with
$A=723291061$, $D=k-1$ and $\gamma=A-D+4=186420154$.
Write $t,x,b$ for total jet degree, degree in the positive slots
and derivative weight of a monomial. Write $d,w,q,\mu$ for the
degrees of the current squarefree last-slot product $G$ in $t,b$,
last slot and $3t+2x$, respectively. Write $\Delta$ for its
discounted degree with weights one on $X$ and $D-i$ on $Y_i$.
At a regular solution of one factor off the others, the sum
$s_I$ of the forward contacts $g_a$ on any $A$ chosen hits
satisfies $s_I\le\Delta+\gamma$.

## Controlling degree ten at weight nine

Suppose $(d,w,q)=(10,9,1)$. Let $W_*$ be the largest weight in the
homogeneous jet-degree-ten part of $G$ and put $e=\Delta+9-10D$.
When $W_*\ge8$, choose the nonzero coefficient $B(X)$ of any
degree-ten monomial of that weight. Then $\deg B\le e$. We claim
$$
                g_a\le7+2\operatorname{ord}_a B.                \tag{1}
$$

At site $a$ translate $X$ by $a$ and the ordinate by the received
value. This preserves the top homogeneous jet part up to replacing
$X$ by $a+T$. The forward substitution is homogeneous in the free
variables after translation. Thus the top part separately vanishes
to order at least $g_a$.

Use the [triangular contact basis](triangular-contact.md) with
$t=10$, weight bound $W_*$, last degree at most one and no cut
on positive length. Index monomials by
$\alpha=(b_0,i,j,u,r)$ in slots zero through four and write
$b_\alpha=i+2j+3u+4r$. The basis column $Q_\alpha$ has substitution
order at least $\lambda_\alpha$, the sum of $b_0$ and its maximal
accepted promotion. The checker uses the three promotion inequalities
on the entire support. It suffices to test through $W_*$ since a
promotion $\delta$ requires
$\delta\le i+j+W_*-b_\alpha+u\le W_*$.

| $W_*$ | Columns | Sum of orders | Maximum $\lambda_\alpha-2(W_*-b_\alpha)$ |
|---|---:|---:|---:|
| 8 | 52 | 520 | 7 |
| 9 | 69 | 690 | 7 |

On $N$ columns the substitution matrix is triangular with determinant
$T^{10N}$ since each slot stays in place with coefficient $T$ or
moves down. The basis change has unit determinant up to sign.
Removing $T^{\lambda_\alpha}$ from each substituted column therefore
leaves an invertible matrix over $F[T]$, by the order sum in the
table. Writing the top part as $\sum_\alpha c_\alpha(T)Q_\alpha$
gives $\operatorname{ord}_T c_\alpha+\lambda_\alpha\ge g_a$
for every column. Every contribution to $B(a+T)$ carries the
additional power $T^z$ with $z=W_*-b_\alpha$ by triangularity.
Its order is at least
$$
             z+\max(0,g_a-7-2z)\ \ge\ (g_a-7)/2.
$$
This proves (1) even in the presence of cancellation.
The [general top-weight bound](top-jet-contact.md) also proves (1)
directly from Taylor compression at any derivative order.

Hence $s_I\le7A+2e$. When $e\le400000000$ we have
$7A+400000000\le10D-9+\gamma-3000000$, so the allowance
$\gamma-3000000$ suffices. For larger $e$ use ordinary allowance
with excess at least $400000000$. These are the two extra Linear
tests at $(10,9,1)$ with $\mu\ge30$. The surviving alternative
$W_*\le7$ gives **$2t+b\le27$** on all monomials, since $t\le9$
already implies that inequality.

## The quadratic case at weight eight

Let $(w,q)=(8,2)$, $B=[Y_4^2]G$, $M=\deg_{Y_0}B$ and
$e=\Delta+8-12D$. For $M\le9$ use the Middle frequency test
with $\eta_F=\Gamma+8=132723948$. Otherwise $d\ge M+2$,
$\mu\ge3M+10$ and $e\ge(d-12)D$.

Use the Quadratic support when either of the following applies.

* For $M\ge10$ and $e\ge1030000000$, use degree twelve, graded
  degree at least 40 and excess $1030000000$.
* For $M\ge11$ and $e\ge915000000$, use degree thirteen, graded
  degree at least 43 and excess $915000000-D=378129089$.

Both use ordinary allowance. In particular $M\ge12$ is covered
since $2D>1030000000$. The remaining adaptive bands have
$0\le e<2D$, hence $12\le d\le13$ and $40\le\mu\le55$.

### Raising orders also outside the chosen set

Use the [fixed-set lemma](adaptive-order.md#a-fixed-set-of-sites)
on a band $e_0\le e\le E$. Put $c_J=(J-1)A-JD+8$.
For $M=10$ take $J=3$ and for $M=11$ take $J=4$.
The lemma supplies a fixed set $H$ of sites with
$h=|H|\le E-(J-3)D$ and
$$
              s_I\le\Delta+c_J+2|I\cap H|-h.                   \tag{2}
$$
In the fourth variation case $h<c_4=22389547$ permits the
ordinary Middle frequency test since $2c_4\le\eta_F$.

For $M=10$ and $h\ge800000000$ we use a different comparison,
labelled $J=2$. For the same $H$, the proof of the lemma gives
$B(a,Y_0)=0$ identically for every $a\in H$, whether its chosen
variation was cubic or quadratic. Exclude the at most ten roots
of $B(X,f)$ over the rational function field, meaning the
polynomials $f$ on which this evaluation is identically zero.
The [second variation](cubic-variation.md#a-general-coefficient-lemma)
gives order at least $g_a-1-\mathbf1_{\{g_a\ge10\}}$ on hits,
while every site in $H\setminus I$ contributes a further root.
Since the degree is at most $\Delta-2D+8$, this gives
$$
             s_I\le\Delta+c_2+A+|I\cap H|-h.                  \tag{3}
$$
Here the branch is selected using $G$ and the centre alone, so
only the exceptions of the selected comparison need be counted.

For $l$ early steps, use initial order $m+2l$ on $H$. Off $H$
use $m$ for (2) and $m+l$ for (3). At step $i$ subtract $ig_a$
at each site and take the positive part. The strict cutoff is
$$
 L_i=mA-i(\Delta+\gamma)+\min(i,l)(\gamma-c_J+h).
$$
Indeed the extra initial order on the hits is $2l|I\cap H|$ for
(2) and $l(A+|I\cap H|)$ for (3). It covers the corresponding
terms when using the chosen bound for $\min(i,l)$ copies of $s_I$
and the ordinary bound for the remaining copies.

Use the [signed telescoping comparison](adaptive-order.md#changing-the-starting-orders).
Write $R_j$ for the local rank bound at order $m+j$ on the same
initial support. Let $S$ be the initial surplus at order $m$
including the [negative width correction](joint-quarter.md#a-correction-for-negative-coefficient-widths).
This correction is valid here since $L_0=mA$ in every branch.
On an interval $h_0\le h\le h_1$ put $U=l(\gamma-c_J+h_1)$.
Use the sums $T_-,T_+$ of adaptive order with $H_*$ replaced by
$h_1$. In detail, with $Z$ the clipped prefix count in total,
weight, last and graded caps, these are
$$
\begin{aligned}
 T_-&=\sum_{i=1}^l Z\left(
 \min\left(v-13i,\left\lfloor\frac{mA-i(12D+E-8)}D\right\rfloor\right),
 W-8i,c-2i,C-55i\right),\\
 T_+&=\gamma\sum_{i>l} Z\left(
 \min\left(v-12i,\left\lfloor
 \frac{mA+U+W-i(12D+e_0+\gamma)+\gamma-1}D
 \right\rfloor\right), W-8i,c-2i,C-40i\right).
\end{aligned}
$$
In every interval $h_0\ge c_J$. Thus the early differences are
nonpositive and use the smaller support in $T_-$. The positive
tail uses the larger support in $T_+$. As the local ranks telescope,
only the initial order change remains, giving the sufficient test
$$
 S-T_++(h-c_J)T_- - h(R_{2l}-R_0)
 -\mathbf1_{\{J=2\}}(n-h)(R_l-R_0)>0 .
$$
The margin is affine in $h$, so the two endpoints suffice. For
$J=3$ use $[0,\min(E,800000000)]$, for $J=2$ use
$[800000000,n]$, and for $J=4$ use $[c_4,E-D]$.
The table uses millions for excess endpoints only. Dashes denote
ranges covered by other comparisons or empty.

| Excess band | $l$ | Minimum for $J=3$ | Minimum for $J=2$ | Minimum for $J=4$ |
|---|---:|---:|---:|---:|
| 0–650 | 160 | 23878231502534739966630057036159 | — | 44424347520531253113434358262804 |
| 650–850 | 100 | 5478907503414274347106019452725 | 3731337902644994679680267357915 | 6855021729759641670081468707067 |
| 850–915 | 80 | 8934919144379054334319804415968 | 7840511438594832520783388820410 | 1781666149320561095577203615906 |
| 915–1030 | 70 | 9579389601547379832389633699895 | 8757644129335906060586577460327 | — |

## Full interpolation profile

Keep the [primary setup](half-cuts.md#support-choices) with
multiplicity 33. The cutoff $1679302727330$ exceeds $Dv$ on
the primary support and its margin is $515491974530706318150$.
The initial squarefree product has caps $(93,51)$.
The last column below caps $3t+2x$.

| Support | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2330 | 1714 | 3100 | 428 | 10985 |
| Light | 1100 | 796 | 1483 | 110 | 5193 |
| Middle | 48000 | 34560 | 64704 | 4560 | 226560 |
| Linear | 64000 | 46476 | 86272 | 8678 | 302201 |
| Linear 2 | 240000 | 175440 | 323520 | 32400 | 1132560 |
| Adaptive | 96000 | 68947 | 129408 | 8928 | 452832 |
| Quadratic | 400000 | 287280 | 539200 | 37200 | 1886800 |

As in [half cuts](half-cuts.md#which-factors-are-removed), each
successful deletion removes one missed factor and restarts.
Use Light for $w\ge12$. At $w\le11$ we have $q\le2$.
Use Middle at $(3,10,2)$ for weights ten and eleven and at
$(3,9,2)$ for weight nine with the second derivative alternative
of saving $15000000$ or excess $4368776962$. For weight eight
and $q=2$ use the preceding quadratic analysis.

For $q=1$ there is only one factor. Apply Middle at $(40,4,1)$
when $d\ge40$. For smaller degrees use Linear one above each
entry in this row.

| Weight | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Retained degree | 28 | 26 | 23 | 20 | 16 | 10 | 3 |

The weight-ten comparison $(4,10,1)$ covers weight eleven since
$w\le3d+1$. At weight ten equality is possible with $d=3$,
for instance on the monomial $Y_3^2Y_4$. Include $(3,10)$ in
the isolated count. At $(10,9)$ use the two extra Linear tests
above, leaving $2t+b\le27$. At $(16,8)$ use Linear 2 if
$\mu\ge52$, leaving $3t+2x\le51$. On each retained factor apply
the final Light comparison at allowance four to words of contact
sum at most $\Delta+4$. The remaining regular targets have
independent Taylor tails by [saturated contact](saturated-contact.md).

| Support | Ordinary tests | Weakest triple | Minimum margin |
|---|---:|---|---:|
| Light | 3 | $(4,12,1)$ | 9663676623675476507 |
| Middle | 5 | $(3,10,2)$ | 100684771193595600406767134743 |
| Linear | 9 | $(10,9,1)$ | 120491735980006245919659589041 |
| Linear 2 | 1 | $(16,8,1)$ | 72794782350981705851830026603 |
| Quadratic | 2 | $(13,8,2)$ | 457822459502096221241982771155163 |

## Accounting by terminal weight

For the isolated population use [the two graded cases](graded-cells.md)
at $(16,8)$ and $(10,9)$ with the monomial hypotheses just proved.
Keep [ordinary volume](graded-volume.md) at $(15,8)$ and the
[earlier estimates](half-cuts.md#charges) elsewhere. In particular
$(3,10)$ costs $(2303/48)(k+4)^4$. The maximum over 118 pairs
occurs at $(16,8)$ and rounds up to
$150705840377393961774077573550982052997$.

Use the same threefold charges as half cuts. In both branches
pay for the initial small chart, outside and singular populations,
$52n^2$ exceptions and Light cuts on aggregate caps $(93,51)$.
The possible final Light cut uses a different factor from all
earlier Light deletions. The exception reserve suffices as in
[adaptive order](adaptive-order.md), since each deletion uses at
most one exceptional set and consumes at least four units of weight.

* If the retained factor has weight at least eight, a prior Middle
  deletion is impossible since it would have left at most seven.
  Adaptive or Quadratic would have left at most four and either
  Linear deletion would have removed the last factor. Add only
  the isolated maximum to the common costs.
* Otherwise include Middle on $(93,11)$, Quadratic on $(93,8)$
  and Linear 2 on $(39,11)$, plus the maximum isolated cost
  through weight seven. This covers the empty product too.
  Quadratic dominates the Adaptive caps and Linear 2 dominates
  Linear in both auxiliary degrees.

The 4,424 cofactor checks pass. We have $6A\ge n$, $10(A-k)\ge n$,
$n^2-11\ge n(A-D)$ and $150+300kn/A<n^2$. All starting caps,
including twice the primary caps, are at most $539200<k-2600$.
The characteristic exceeds $k+1300$ and all selected threefold
cycle charges with their cut multipliers, so the
[differential cut hypotheses](differential-cuts.md#the-count)
hold. The branch totals rounded up once each are
$154013234571596865637221154376631958521$ and
$129454961007503397499435547870967867252$.
The maximum leaves $81953050361790791601000150269565964$
below the minimum sponsor budget.

At $A-1$ Linear 2 has margin $-21946843014164201639310526887$.
The [piecewise linear slope bound](adaptive-order.md#limit-of-these-fixed-tests)
applies with at most $\min(c,\lfloor W/8\rfloor,\lfloor v/16\rfloor)$
steps. The verified slope lower bound on $[k,A]$ is
$49413456211200636931703671140>0$. Thus this specified test
prevents any further decrease of $A$ within the fixed profile.
It does not determine the actual list threshold.

Run the [verifier](../../../scripts/probes/fourth_order_lists/stronger_half.py)
with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/stronger_half.py
~~~
