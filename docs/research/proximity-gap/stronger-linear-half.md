# Weighted contact on the half-rate terminal factors

For $n=2^{30}$, $k=2^{29}$, any injective grid over a prime field
$p\ge P_{\rm BLS}$ and every positive interleaving width, at most
$\lfloor p/2^{128}\rfloor$ messages have **723,245,237 agreements**
or more with a fixed centre. Thus **350,496,587 errors** are safe,
and first failure is at least **350,496,588**. This improves
[the height bound](height-half.md) by 4,088 errors. The result is
a written proof with exact integer and rational checks. The exact
threshold remains open.

Two uses of agreement frequencies make this possible. A sharper
ordinary multiplicity estimate gives an inexpensive charge for a
weight-eight linear factor. For a quadratic product, a second-moment
bound on the contact marks forces enough variation in the hit
frequencies to use the same weighted interpolation method.

## Parameters and common comparison

Use the scalar packing and [primary interpolation](half-cuts.md)
with $A=723245237$, $D=k-1$, $\gamma=A-D+4=186374330$ and
[frequency allowance](filtered-incidence.md#high-contact-on-the-quadratic-product)
$\eta_F=132715190$. A jet monomial has total degree $t$, length $x$
in positive slots, derivative weight $b$ and last exponent $r$.
At order $m$ impose caps $W,v,c,C$ on $b,t,r,3t+2x$.

| Support | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2480 | 1843 | 3317 | 401 | 11681 |
| Light | 1100 | 796 | 1483 | 116 | 5193 |
| Middle | 64000 | 46080 | 86272 | 6528 | 302080 |
| Linear | 5120000 | 3748800 | 6897440 | 695200 | 24155200 |
| Adaptive | 384000 | 276864 | 517632 | 36864 | 1812096 |
| Ordinary | 640000 | 465600 | 862720 | 88000 | 3020000 |
| Small | 64000 | 46560 | 86272 | 8800 | 302000 |

Let $Z,P,B$ be the number of jet monomials and the sums of $t,b$.
Write $F(m)$ for the [triangular rank](triangular-contact.md#formula).
Use primary multiplicity 33 and power parameter 47. The strict
cutoff $L=mA-32(A-D)=1787684209328$ exceeds $Dv$ and
$L(Z-1)-DP-nF(m)=20335265004427455517932>0$.
The initial exceptional product has caps $(100,55)$.

Use the [signed quotient comparison](height-half.md#interpolation-and-quotient-counts)
on the current primitive squarefree product $G$. Denote its maxima
of $t,b,r,3t+2x$ by $d,w,q,\mu$, its discounted degree with weights
$1,D,D-1,\ldots,D-4$ by $\Delta$, and its forward orders by $g_a$.
For each regular solution choose $A$ hits $I$ with
$s_I=\sum_{a\in I}g_a\le\Delta+\eta$. Unless specified,
$\eta=\gamma$ by the separant bound.

For clarity, the signed source surplus at cutoff $B_*$ is
$B_*Z-DP+B-nF(m)$ before a possible rank debit. Given lower bounds
$d',w',q',\mu'$ and $\Delta+w\ge d'D+e'$, charge $\eta$ times
the count of jet monomials and steps $i\ge1$ satisfying
$$
 b+w'i\le W,\quad t+d'i\le v,\quad r+q'i\le c,\quad
 3t+2x+\mu'i\le C,\quad
 t+(d'+a/b_0)i\le(B_*+W+\eta-1)/D .
$$
Here $aD\le b_0(e'+\eta)$, usually $a/b_0=\lfloor6(e'+\eta)/D\rfloor/6$.
The last inequality is necessary for positive width before the loss
at step $i$. Negative initial widths can be dropped. Strict surplus
after loss and debit gives an auxiliary missing at least one factor.
Ordinarily $B_*=mA$, the debit is zero, $e'=0$ and $\mu'=3d'$.
Normalized margins below are floors after division by $mZ$.

## Two preimages per positive tuple

For the two weighted tests let $p_a$ be the probabilities of the
selected hits under any distribution on the specified population.
We prove lower bounds $V_0>0$ on $V=\sum_a(p_a-A/n)^2/n$.

The quarter-rate [weighted-order argument](graded-hit-orders.md)
requires a new multiplicity estimate for the present grading.
Fix the positive tuple and write $b'$ for the ordinate exponent.
The ungraded promotion $\delta_0(b')$ in the triangular formula
is nondecreasing because more ordinate factors become available.
The grade cap allows at most $H=\lfloor(C-5x-3b')/2\rfloor$
promoted factors. The least number needed for promotion $\delta$
is the least $u$ with $3u+\min(u,c-r)\ge\delta$. Hence the order is
$$
 \min\{b'+\delta_0(b'),\ b'+3H+\min(H,c-r)\}.
$$
The first entry increases strictly and the second decreases by at
least two per step. Any fixed order occurs at most twice for this
tuple. Use $J$ equal to twice the number of positive tuples satisfying
$b\le W,r\le c$, allowing zero exponents.

The two classes can collide under a shift of the first exponent.
For example, on Small with only the first two slots used, take
$(b',x)=(63998,22001)$ and $(17438,22002)$. In both cases
$\delta_0=46560$ by the triangular test. The grade leaves
$H=0,69838$ respectively. Both orders are 63998 and shifting
$x$ by $H+1$ only when clipped gives the same 22002. The
two-preimage count allows this coincidence.

For a nonempty population minimize squared norm in the convex hull of
the hit indicators. Its minimizer $p$ gives
$\sum_{I}(p_a-A/n)\ge nV$ for each word by first variation.
With $l$ the nearest integer to $Z/J$, use orders
$\lfloor m+l\sqrt{V_0/V}(p_a-A/n)\rfloor$, nonnegative since $lA<mn$.
As in [the weighted comparison](graded-hit-orders.md#choosing-one-order-at-each-site),
take
$$
 B_*=(m-1)A+\lfloor nlV_0\rfloor,\qquad
 \text{debit}=J(n/8+nl^2V_0/2).
$$
Indeed the piecewise linear rank has slope jumps at most $J$,
the unrounded displacements sum to zero and their squares sum to
$nl^2V_0$. The quadratic bound about the central slope costs another
$J/8$ per site by linear interpolation. Every selected set receives
total order at least $B_*$. Subtracting $ig_a$ locally and
$i(\Delta+\eta)$ from the cutoff gives the same telescoping argument,
so the rank debit is paid once.

## A smaller charge at $(16,8,1)$

Consider the single irreducible factor in this cell. Put
$e=\Delta+8-16D$. A word is tight if some $A$ hits have
$s_I\ge\Delta+\gamma-4000000$. Use the
[length bands and factorization](linear-hit-moment.md#a-local-estimate-sensitive-to-length)
for a shortest positive-slot monomial of weight eight, length $r$,
with coefficient $B(X,Y_0)$. Reserve at most 13 polynomial roots
of $B$. Group primitive factors by multiplicity $\lambda_i$.
Use $a_i=\nu_1(F_i)$ and $b_i=\nu_2(F_i)-a_i$ at the marked site,
where the two minima weight the parameter by one and two respectively.
For the groups of ordinate degree $d_i>1$ let
$m_0=\sum\lambda_i d_i$, $x=\sum\lambda_i a_i$ and $y=\sum\lambda_i b_i$.
Let $h$ be the content order and $g'$ the positive part after
subtracting the other groups' $\sum\lambda_i a_i$ from $g_a$.

With the same $L_r,c_r$ as in the band table we have
$$
 g'\le\min\{x+h+r-L_r(h+x),\ x+y+2h+r-c_r,\ m_0+r+h-L_r(h)\}.
$$
Only the first entry changes from the earlier estimate. In each
lowest ordinary homogeneous part take the least parameter exponent.
Their product gives a nonzero term at the sum of these exponents,
since no other choices contribute there. Each degree-one group
can take exponent zero by primitivity. Thus the parameter exponent
is at most $h+x$. Apply the nonincreasing band table and subtract
the degree-one contributions. All three bounds are nonnegative.

For $(r,m_0)=(4,12),(6,9)$ take $E=410000000$, otherwise
$E=620000000$. In the first two cases $\mu\ge3(r+m_0)+2r\ge56$
from the highest ordinate term of the chosen coefficient.
Always $\mu\ge48$. For $e\le E$ every distribution on the
remaining tight words has $\sum p_a^2>0.454n$.
To verify this use [the local and summed inequalities](linear-hit-moment.md#the-moment-certificate)
with allowance 4000000, moment 0.454 and excess bound $E$.
The original local inequalities still apply except that we choose
three new rows with just one nonlinear group. Dividing by the
original scale, these rows check
$$
 c+sp+qp^2+(1+w)h+z(a_i(a_i-1)+b_i^2)-pg'\ge0 .
$$

| $r$ | $d_i$ | $\lambda_i$ | $c$ | $s$ | $q$ | $w$ | $z$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 6 | 1 | 3.45 | −8 | 15.35 | 0.21 | 0.064 |
| 7 | 3 | 2 | 2.82 | −8 | 15.35 | 0.31 | 0.391 |
| 8 | 5 | 1 | 3.44 | −8 | 15.37 | 0.16 | 0.112 |

The probe checks the endpoints and interior minimum on $[0,1]$
for all allowed minima and $0\le h\le r$. At $h=r$ the bound
becomes $x+h+r$ and the remaining slope is nonnegative.
Each row satisfies $2(d_i-1)z\le(1+w)\lambda_i$, so the same
height summation applies. All 233 contradiction margins are positive,
with minimum floor 348782.

At $e\ge E$ use one comparison on all words. Otherwise use separate
comparisons on the tight words after exclusions and their complement.
The tight test has $V_0=0.454-(A/n)^2$ and
$(J,l,B_*)=(16267572352303584,32873,46297463510481)$.

| Population | Support | $\eta$ | $e'$ | $\mu'$ | $a/b_0$ | Margin |
|---|---|---:|---:|---:|---:|---:|
| Higher excess, ordinary patterns | Ordinary | $\gamma$ | 620000000 | 48 | 3/2 | 911 |
| Higher excess, two exceptional pairs | Linear | $\gamma$ | 410000000 | 56 | 11/10 | 28 |
| Non-tight | Small | $\gamma-4000000$ | 0 | 48 | 1/3 | 803 |
| Tight, weighted | Small | $\gamma$ | 0 | 48 | 1/3 | 11140 |
| Low contact | Light | 4 | 0 | 48 | 0 | 2252107 |

Each successful comparison cuts the factor properly. Count words with
some $s_I>\Delta+4$ by the [proper high-contact bound](linear-hit-moment.md#population-from-a-proper-high-contact-cut)
$$
 \mathcal B(v,W)=
 \left\lceil\frac{80(v+8W)(33+55(k-1))^3}{9\cdot17\cdot25\cdot33}
 \right\rceil .
$$
The charge is the maximum of Ordinary, Linear and twice Small plus
13 exclusions, hence $601901635468271523908032247173255026$.
All remaining regular words use Light with allowance four and
the regular cylinder charge $851620185749485963706933465874432$.
Together this gives $602753255654021009871739180639129458$.
In the global calculation Light is already charged in aggregate.

## Variance for the quadratic population

At $(w,q)=(8,2)$ let $M$ be the ordinate degree of $B=[Y_4^2]G$.
Use the [frequency comparison](filtered-incidence.md#high-contact-on-the-quadratic-product)
at $M\le9$. At $M\ge10$ use ordinary Adaptive if $d\ge15$.
This leaves $10\le M\le12$ and $M+2\le d\le14$. A split product
here consists of two last-linear factors of weight four, each of
degree at most thirteen. Stop and charge each separately, using
Light for low contact on that factor and its isolated charge
otherwise. The initial singular charge includes their intersection.
The separate tight and non-tight comparisons below are used only
for an irreducible product, so both miss the same factor.

Write $e=\Delta+8-12D$. Use the
[two prices for marks](height-half.md#two-prices-for-the-marks)
with $U$ now the total nonlinear ordinate degree of $B$, counting
multiplicities. Let $h_L$ be the summed height of primitive linear
factors with weights $(1,D)$, $\lambda_a$ their summed ordinary
multiplicity, $V$ the degree of the vertical content and $v_a$
its local order. Exclude at most twelve polynomial roots of linear
factors. Define
$$
 t_0=e-(M-10)D-(h_L-(M-U)D)-V,\qquad
 w_a=(g_a-\lambda_a-3/2-3U/8)_+ .
$$
By the height budget $t_0\ge0$. The [mixed estimate](mixed-half.md#marking-the-remaining-quadratic-cases)
and both local discriminant prices in the height bound give
$$
 \begin{aligned}
 0\le w_a&\le21,\qquad w_a\le5U/8+5v_a/4,\\
 \sum_a w_a&\le3nU/8+\min(3t_0/2,4t_0/3+n/12)+5V/4 .
 \end{aligned}
$$
Indeed primitivity gives $g_a\le d+8\le22$. Each nonlinear factor
of degree $u$ contributes at most $5u/8$ pointwise. The two summed
prices are valid at every nonnegative excess, with at most three
fees $n/36$ from degree-four factors. This uses only $d\le14$ and
$U\le12$, without imposing an upper bound on $e$.

Call a word tight here if some $s_I\ge\Delta+\gamma-T$ for
$T=9000000$. Write $c_0=\lceil3A/8\rceil$,
$R_0=2D-8+\gamma-\lceil3A/2\rceil$, $\alpha=A/n$.
Since $\sum_I\lambda_a\le h_L$, each such choice gives
$\sum_I w_a\ge R_0+(D-c_0)U+t_0+V-T$.
Average under any distribution on the remaining tight words and
subtract $\alpha\sum_a w_a$. The coefficient of $U$ is
$D-c_0-3A/8<0$, so use $U=12$. The expression
$t_0-\alpha\min(3t_0/2,4t_0/3+n/12)$ is minimized at $t_0=n/2$
since $1-3\alpha/2<0<1-4\alpha/3$. Thus
$$
 \frac1n\sum_a(p_a-\alpha)w_a
 \ge a_0+b_0V/n,\qquad
 (a_0,b_0)=\frac1{4294967296}(375716279,678741111).
$$
Also $w_a^2-(15/2)w_a\le(5/4)v_aw_a\le105v_a/4$.
Completing the square in the mean bounds the variance of the marks
by $225/16+105V/(4n)$. Comparing constant and linear terms gives
$$
 (a_0+b_0z)^2>(225/16+105z/4)/2500\qquad(z\ge0).
$$
By Cauchy–Schwarz the normalized hit variance exceeds $1/2500$.
Use this $V_0$ with $(J,l,B_*)=(19429849960497995458,197223,277810154396264)$.
The Adaptive tests at $(d',\mu')=(15,45)$ for ordinary high degree
and $(12,40)$ for the complement and weighted tight population
have margins $178,21263,4013$. Only the complement reduces
$\gamma$ by $T$. The grade 40 follows from $3M+10\ge40$.

## Remaining comparisons

Follow the [ordinary schedule](height-half.md#ordinary-schedule),
restarting after each deleted factor. Light covers $w\ge12$ and
low contact at the terminal factors. Use Middle on the weight-eight
frequency branch with $\eta_F$, and at $(40,4,1)$ for $q=1,d\ge40$.

For $q=2$ and $9\le w\le11$ use Middle with $d'=3$, $\mu'=15$
since at least three positive factors are necessary. First allow
$\eta=\gamma-16000000$. If any retained word violates this bound,
use $u=16000000$ in the [derivative alternative](shared-contact.md#2-a-second-derivative-forces-a-larger-actual-degree).
At weight nine reserve the second-derivative exceptions as there
and use $\Delta\ge D-4+4(A-u)+5(D-4-u)$, giving $e'=4359593666$.
At weights ten and eleven the separant alone requires more than
$A-u$ sites of contact at least five, spending at least four zeros
each. Hence $\Delta\ge D-4+4(A-u)$, giving $e'=1755239132$ at
$w'=10$. These two higher-excess tests use allowance $\gamma$.
The minimum Light and Middle margins are 9091 and 14944.

For $q=1$ retain degree caps $(28,26,23,20,16,10,3)$ at weights
four through ten. Use Linear one above these caps at weights four
through eight, and at degree twelve for weight nine. For weights
ten and eleven keep the [degree-four alternative](height-half.md#leading-coefficient-height)
and the degree-five comparison. At degree seventeen, weight eight
use $a/b_0=42/121$. The exact margin is
$3899500833412858107365003711174915359$, positive even though
the normalized floor is zero. At $A-1$ it is
$-5087921720009189057601750862551212593$ for this support and slope.

At weight nine use the [leading coefficient comparisons](height-half.md#leading-coefficient-height)
with these new parameters. The degree-ten comparison is needed
only when the degree-ten part has weight at least eight, so at least
three positive slots occur there and $\mu\ge36$. Otherwise the
[graded isolated charge](graded-cells.md) applies since $2t+b\le27$.

| Degree | Excess split | Early steps | Maximum $j$ | Tail grade | Marked margin | Ordinary margin |
|---:|---:|---:|---:|---:|---:|---:|
| 11 | 396000000 | 2048 | 8 | 33 | 2552 | 2142 |
| 10 | 900000000 | 2560 | 0 | 36 | 22402 | 2379 |

Use additional slope $13/12$ for the ordinary degree-eleven test.
The marked tests use early caps $d,3d+18$, early degree slope
$d+2$ and tail slope $d+1/3$. The same rank secant and early-count
inequalities are checked at the new parameters.

## Population and verification

Apply [the aggregate charges](reduced-half.md#coupling-to-the-initial-weight)
with the new caps. The initial singular charge and Light use $(100,55)$,
including the terminal low-contact cuts on distinct factors. The
exception reserve is $56n^2$. The outside caps are $(201,111)$.
For retained $(10,9)$ divide out the common exceptional powers before
counting outside. The residual family has caps
$(3317-33\cdot10,1843-33\cdot9)=(2987,1546)$, giving $(181,93)$
for its threefold charge. The full Light charge is retained.

Through terminal weight seven include Middle on $(100,11)$ and
Linear on $(39,11)$. Either deletion would leave weight at most
seven. Adaptive begins at weight eight and either deletes a factor
of weight at least four or finishes the product. In the smallest
branch allow two Adaptive charges on $(100,8)$ and the larger of
one ordinary weight-four isolated charge and two such charges
through degree thirteen. This includes the split quadratic case.
Use the previous isolated charges except for $(16,8)$ as above.

| Terminal branch | Ceiling after summation |
|---|---:|
| Empty, through weight four or split quadratic | 34786509692863574960982175689719215437 |
| Weight five through seven | 152081779588853752869164804210232043245 |
| Other weight at least eight | 151054219980378950723821903432992788680 |
| Retained $(10,9)$ | 153456709747337409920491619289685464809 |

The maximum leaves $638477874621246508330535237216059676$ below
the minimum budget. The [probe](../../../scripts/probes/fourth_order_lists/stronger_linear_half.py)
recounts the primary support, checks all 4772 ordinary and 3968
conditional cofactor inequalities, and verifies the rate and
characteristic requirements of the earlier proof. In particular
the primary cutoff gives $\Delta+4<p$ for retained factors,
and the largest starting degree cap is $6897440<k-2600$.

~~~sh
python3 -B scripts/probes/fourth_order_lists/stronger_linear_half.py
~~~
