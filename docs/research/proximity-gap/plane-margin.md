# Refining plane counts in fourth-order interpolation

An evaluation plane can carry fewer independent equations than its
monomial count suggests, simply because it contains too few points.
Combining sparse planes with dense ones before taking the minimum
can hide this saving. Taking the minimum on smaller groups improves
the four production bounds without changing either interpolation
support.

Let $n=2^{30}$, $k=n/r$ and
$$
P_{\rm BLS}=52435875175126190479447740508185965837690552500527637822603658699938581184513.
$$
On every injective grid over $\mathbb F_p$ for prime $p\ge P_{\rm BLS}$,
at every positive interleaving width, a received word has at most
$\lfloor p/2^{128}\rfloor$ distinct messages with at least $A$ joint
agreements for the values below.

| Rate | Agreements $A$ | Safe errors | First failure at least | Gain in errors |
|---|---:|---:|---:|---:|
| $1/2$ | 724,493,538 | 349,248,286 | **349,248,287** | 1 |
| $1/4$ | 476,146,020 | 597,595,804 | **597,595,805** | 1 |
| $1/8$ | 313,667,728 | 760,074,096 | **760,074,097** | 7 |
| $1/16$ | 207,652,661 | 866,089,163 | **866,089,164** | 9 |

This is a computer-assisted written result. The comparison uses
[coupled incidence](coupled-incidence.md) at the first three rates and
[the graded primary estimate](graded-primary.md) at the fourth. We use
their geometric arguments, primary ranks and decomposition of the
auxiliary ranks into block contributions. The [verifier](../../../scripts/probes/fourth_order_lists/plane_margin.py)
recomputes the change in every selected block, all quotient tests and
the final list bounds.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PlaneMargin.lean)
checks the terminal charge and strict budget inequalities given the
external estimates. The exact first failures remain open.

## A rank bound on disjoint groups of planes

In a Taylor block of degree $t$ and cutoff $y$ put $M=m+y-t$,
$z=W+1-M$, $Q=\min(z,c+1)$, $D_R=z+c$. Here $1\le y,M\le W$.
The [Taylor and rectangle reductions](coupled-incidence.md#2-a-full-tail-rank-bound)
give the point set
$$
 \mathcal P=\{t\ge x_1\ge x_2\ge x_3\ge x_4\ge0\colon
          M\le \textstyle\sum x_i\le W,\ x_4\le c\}
$$
of integer points and the spanning monomials
$x_1^i x_2^j x_3^a x_4^u$ with exponent set
$$
 \mathcal E=\left\{\begin{array}{l}
 i+2j+3a+4u<y,\quad i+j+a+u\le t,\\
 4i+3j+2a+u\le4t-M,\quad u<Q,\quad a+2u<D_R
 \end{array}\right\}.
$$
All exponents are nonnegative. The first coordinate lies in $[a_0,b_0]$
with
$$
 a_0=\max(\lceil M/4\rceil,\lceil(M-c)/3\rceil),\qquad b_0=\min(t,W).
$$
Empty bands with $M>4t$ contribute zero.

Select $s$ first-coordinate values to remove, forming a set $E$. In
each column of the tail $\mathcal E_s=\{(i,j,a,u)\in\mathcal E:i\ge s\}$
replace $x_1^i$ by
$$
                   x_1^{i-s}\prod_{b\in E}(x_1-b).
$$
All lower powers occur with the same other exponents in $\mathcal E$.
This gives a triangular basis change with diagonal ones. Its tail
vanishes on the removed planes. On each surviving plane $x_1=x$, that
tail is spanned by at most $T_s$ monomials, where $T_s$ counts
distinct triples $(j,a,u)$ in $\mathcal E_s$. Write $N_x$ for the
number of points there. For any partition $\Pi$ of the surviving
planes, rank subadditivity gives
$$
 \operatorname{rank}\operatorname{ev}_{\mathcal E}
 \le |\mathcal E|-|\mathcal E_s|
      +\sum_{I\in\Pi}\min\left(\sum_{x\in I}N_x,\ |I|T_s\right).        \tag{1}
$$
We need no independence among restrictions to different planes.

Use the same lower bound $H\le|\mathcal E_s|$ and upper bound
$T\ge T_s$ as in [equations (8)–(10)](coupled-incidence.md#2-a-full-tail-rank-bound).
Specifically, let $K_{\lambda}(L)$ count tuples with strict weighted
sum below $L$ and the last two constraints $u<Q$, $a+2u<D_R$.
With $R_0=y-s$,
$$
 H=K_{1234}(R_0)-K_{1123}(y-t-1)-K_{4,5,10,15}(4y-4-4t+M),
 \qquad T=K_{234}(R_0).
$$
For $\mu(I)=|I|T-\sum_{x\in I}N_x$ the group cost is
$|I|T-\mu(I)_+$. Splitting $I$ into disjoint parts $I_j$ therefore
lowers that cost by
$$
               \sum_j\mu(I_j)_+ - \left(\sum_j\mu(I_j)\right)_+
               \ \ge\ 0.                                               \tag{2}
$$
This works even when populations are nonmonotone. For each block we
maximize the saving over choices of $E$ and the earlier adaptive bound.
The increase in this **maximum** is the amount deducted from the old
bound. A gain at one fixed choice might contribute nothing if another
choice already did better.

## Computing the populations independently

Write $F_\lambda(L)$ for the strict weighted count without the rectangle
constraints, zero when $L\le0$. Let $U(x,L)$ count decreasing quadruples
allowing ties, of total sum below $L$ and first coordinate at least $x$,
without either cap $t,c$. Then
$$
 U(x,L)=\sum_{J\subseteq\{1,2,3\}}(-1)^{|J|}
 F_{1,2,3,1+|J|}\left(L-(1+|J|)x-\sum_{j\in J}j\right).
$$
Indeed, at first coordinate $b$ the remaining triple is a partition
inside a $3$-by-$b$ rectangle. Expanding the Gaussian-binomial numerator
$\prod_{j=1}^3(1-X^{b+j})$ gives the eight terms. Summing $b\ge x$
adds the weight $1+|J|$ to each denominator. This is the cumulative
version of [the interval formula](coupled-incidence.md#exact-plane-populations-and-interval-sums).

To exclude $x_4\ge h=c+1$, subtract $h$ from **all four** coordinates.
The required cumulative count is
$$
 V(x,L)=U(x,L)-U(\max(0,x-h),L-4h).
$$
For an interval $[a,b)$ within the plane range its population is
$P(a)-P(b)$ with $P(x)=V(x,W+1)-V(x,M)$. The verifier collects the
eight terms by subset size before looking up the cumulative counts.

## Which blocks change

Start with the [primary and auxiliary ranks](coupled-incidence.md#7-exact-production-inputs-and-numerical-conclusions)
at strides 8 and 32. Only auxiliary blocks change. For each row interval
$[a,b)$ produced by the original degree-$t$ split, use
$$
          y=b-1-32j,\qquad j\in\{0,1,2,4,8,16,32,64\},\quad y\ge a.
$$
Use every $t$ at half rate and only $8\mid t$ at the other rates.
These are distinct blocks from the original stride-32 calculation.
All other contributions are retained. Thus summing the differences
is justified by the original additive rank bound, without assuming
that the original ranks or the new inequalities are attained.

For each tested tail the original counter retains an initial and a
final interval of planes. It bisects each interval at its lower
integer midpoint. Keep these boundaries. Subdivide each resulting
$[a,b)$ at $a+\lfloor j(b-a)/8\rfloor$ for $0\le j\le8$.
Repeated boundaries give empty pieces. Equation (2) applies separately
to each half.

Both calculations use the same candidates. Put
$S=(b_0-a_0+1)_+$, $d=\max(1,y-S)$. Take values of $R_0\in[d,y]$
from $\min(y,jd)$ for $j=1,2,3,4,5,6,8,12$ and
$\lfloor jy/8\rfloor$ for $1\le j\le8$. With $h=S+R_0-y$ surviving
planes, put $g=4a_0-M$, $p_0=3a_0+c-M$, $u_0=W-b_0$. The initial
interval length is one of
$$
 \left\lfloor\frac{h+u_0-g+4}{5}\right\rfloor,\qquad
 \left\lfloor\frac{7(h+u_0)-10p_0+30}{37}\right\rfloor,\qquad
 \lfloor h/j\rfloor\quad(j=5,4,3,2),
$$
clipped to $[0,h]$. The final interval takes the balance. The
[original counter](../../../scripts/probes/fourth_order_lists/full_planes.cpp)
truncates negative quotients toward zero, which gives the same result
after clipping. The verifier independently includes the earlier
short-tail saving in both maxima. Since each plane cost is nonnegative,
any candidate with $H$ no larger than the current old maximum can be
skipped in both searches.

| Rate | Selected | Strict gains | Additional saving per site | New auxiliary rank bound |
|---|---:|---:|---:|---:|
| $1/2$ | 59,192 | 2,151 | 95,581,829,335 | 22062865554850854266 |
| $1/4$ | 12,300 | 2,602 | 642,606,335,623 | 81529961809168071968 |
| $1/8$ | 14,773 | 4,134 | 8,065,877,109,043 | 142578053011531843332 |
| $1/16$ | 16,391 | 4,981 | 28,607,746,785,782 | 251401567790790949879 |

## From rank to agreements

Keep the first three
[coupled incidence profiles](coupled-incidence.md#7-exact-production-inputs-and-numerical-conclusions)
and the [sixteenth-rate graded profile](graded-primary.md#numerical-certificate).
Put $D=k-1$. The global auxiliary degree is truncated to
$\min(v,\lfloor mA/D\rfloor)$, respectively 10,187, 14,190, 18,696 and
24,754. The local rank on the original support remains valid after this
restriction. Recompute the jet count $Z$, total-degree moment $P$ and
derivative-weight moment $U$ on the truncated support. For new rank
bound $R$ the available surplus is
$$
                      mAZ-DP+U-nR.
$$
Compare it against every boundary loss in
[the quotient test](coupled-incidence.md#3-quotient-cancellation-with-the-improved-rank).
The table shows the smallest difference and the primary contact margin
$m_4A-L_4-(l-1)(A-D)$.

| Rate | Critical $(d,w,q)$ | Quotient margin | Primary margin | Ceiling of complete charge |
|---|---|---:|---:|---:|
| $1/2$ | $(9,7,1)$ | 47785835313943023733 | 169553211 | 141643417005161438295158019723121909441 |
| $1/4$ | $(5,9,2)$ | 441511850469104917238 | 128664857 | 147844614800100580644988284414516515788 |
| $1/8$ | $(12,8,2)$ | 1151933115334949361023 | 139584751 | 98944006148321432035375578139340261777 |
| $1/16$ | $(16,9,2)$ | 2686854933380075242727 | 58774694 | 152366147424544553775034038287894650100 |

The complete charge maximizes over the residual pair and all allowed
splits while charging deletions only against the remaining degrees.
At the fourth rate the graded proper-intersection envelope is
$2092712878435/288$. Every ceiling is below
$\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.
The budget grows with $p$. Packing interleaved rows as coefficients of
an indeterminate preserves both distinctness and joint agreements,
so the same result holds at all positive widths. At one fewer agreement
each fixed profile has a negative quotient margin. That failure of the
test leaves open whether a larger list actually exists there.

## A check on the direction of the inequality

For $(t,W,M,c,y)=(14,40,35,5,14)$ there are 306 points and 126 columns.
The original bound is 124, and the finer groups give 114. With exact
tail counts, removing planes 12 and 13 leaves 54 tail monomials, 25
distinct triples, and populations $1,13,146$ on planes $10,11,14$.
Equation (1) gives
$$
                126-54+1+13+25=111.
$$
Elimination over $\mathbb F_{65537}$ gives rank 105. Summing the
positive savings over the tested middle intervals gives 93, greater
than the actual nullity 21. The kernels for different choices can
overlap. This is why only the maximum saving is used within one block.

## Reproduction

Run from the repository root with Python 3.10 or later, NumPy and
assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/plane_margin.py
~~~

The default run takes the eight earlier rank totals as inputs. To
regenerate those totals too, pass **--counter** followed by the path
of an executable built from **full_planes.cpp**. This also compares
every selected old block against the original implementation.

The per-block tables and counts use signed 64-bit integers. For
$W\le10600$ even $32\binom{4W+12}{4}<2^{63}$ bounds the sum of the
absolute population terms. The products of group lengths and triple
counts are bounded by $W\binom{W+3}{3}$. Sums across blocks, source
moments and quotient losses use Python integers. All list charges use
exact rational arithmetic. No stored search output is required.
