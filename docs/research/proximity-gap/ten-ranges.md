# Weight ten through degree 21 at 722 million agreements

Take one primitive irreducible fourth-order equation $H$ over the
[packed scalar field](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
with total jet degree $3\le d\le21$, derivative weight ten and
last degree $q=1$ or $2$. Use one centre, any positive interleaving
width, any injective grid over a prime field of size at least the BLS
scalar prime and
$$
 n=2^{30},\quad k=2^{29},\quad D=k-1,\quad A=722000000,\quad
 \alpha=A/n,\quad \gamma=A-D+4=185129093 .
$$

The table gives upper bounds on distinct regular trajectories of
degree at most $D$ with at least $A$ hits. These apply also at higher
agreement counts by choosing just $A$ hits. No contact lower bound,
Taylor independence or discounted excess restriction is required.

| Degrees | Sections | Last degree one | Last degree two |
|---|---:|---:|---:|
| 3–14 | 2 | 5363318581378612077371203383611345 | 30777428104618233846316273238702203 |
| 15–19 | 7 | 26145417620914559820806836396904434 | 148075587036422616548800641292663877 |
| 20–21 | 11 | 45720617886979085035558392629244794 | 258055949649969641945465609718715692 |

These are written per-factor bounds. A whole-list comparison must
pay separately for other factors and singular trajectories.

## The common coefficient argument

Write $\Delta=dD-10+e$ for discounted degree, $e\ge0$, and
$g_a$ for the free forward order of $H$. Mark any $A$ hits $I_f$
per regular trajectory $f$ and put
$$
 u_f=\Delta+\gamma-\sum_{a\in I_f}g_a .
$$
This is nonnegative since the last partial evaluates nontrivially
with degree at most $\Delta-D+4$ and order at least $g_a-1$ at a hit.

Choose a shortest positive-slot monomial of weight ten with nonzero
coefficient $B(X,Y_0)$. Its length $r$ lies between three and ten.
Remove the at most $d-r$ polynomial roots of $B(X,f)=0$ once.
Its height for weights $(1,D)$ is bounded by $(d-r)D+e$.

Use the [length estimate](linear-hit-moment.md#a-local-estimate-sensitive-to-length).
For lengths three through nine use the
[weight-nine loss rows](../../../scripts/probes/fourth_order_lists/nine_moment_half.py),
including $L_8(2)=3$. For length ten take
$$
 L_{10}=(10,6,3,2,2,2,1,1,1,1).
$$
Extend each row by zero from index $r$ onward. Recheck all 52
positive entries at weight ten. In the translated homogeneous block
expand the triangular columns of weight greater than $10-L_r(u)$.
The rows of weight below $10-u$ together with weight-ten rows
shorter than $r$ span each weight-ten row of length $r$ on these
columns. The calculation includes all 94 positive-slot exponent
tuples of weight at most ten, allowing last exponents through two.
The rational pivots survive reduction in the given characteristics.
Thus the same loss bounds apply to both last degrees.

Follow the [coefficient and Newton polygon proof](nine-ranges.md#one-coefficient-and-its-newton-polygons).
Group primitive factors of $B$ by exact multiplicity and remove
degree-one groups, retaining a partition $\pi$ with $d_i$ copies of
multiplicity $\lambda_i$ per kept group of ordinate degree $d_i$.
Put $d_0=r+\sum_i\lambda_i d_i\le d$.
For any distribution on the remaining marked trajectories write
$p_a=\Pr(a\in I_f)$ and $V=\sum_a(p_a-\alpha)^2/n$.
With [the same integer prices](nine-ranges.md#price-verification)
the bound is
$$
 \begin{aligned}
 \mathbb E u_f&\ge B_\pi-QnV/M,\\
 B_\pi&=(d_0-1)D+A-6-
 \frac{cn+sA+Qn\alpha^2+
 D(\sum_{i\le j} z_{ij}d_i(d_j-\mathbf1_{i=j})+\sum_i b_i d_i)}{M}.
 \end{aligned}
$$
Here $-6=-10+4$ comes from $\Delta+\gamma$. The height prices
cancel the content and remaining height exactly as there.

## Interpolation

Use [the degree-seventeen support](seventeen-ranges.md#interpolation-in-each-range)
with order, weight, degree, last exponent and grade caps
$$
 (m,W,v,c_*,C)=(24615,18023,33160,3342,116130).
$$
The grade is $3t+2x$ for total degree $t$ and positive length $x$.
The jet count, positive tuple count, local rank and source surplus are
$$
 \begin{aligned}
 Z&=4602248056207014504,&P&=182590749698843,\\
 R(m)&=29955857993521460565177,&
 S&=167207076884133830689815577323 .
 \end{aligned}
$$
Let $\mathcal L(b)$ sum the counts after subtracting
$j(10,b,1,\max(3b,15))$ from the four caps for $j\ge1$. These
are lower reductions for $b\le d$ since a weight-ten monomial has
positive length at least three. The [signed quotient](tilted-sixteenth.md#signed-quotient)
on a deficit range with lower endpoint $L$ succeeds if
$$
 S+(B_*-mA)Z-T>(\gamma-L)\mathcal L(b).                    \tag{1}
$$
Here $B_*$ bounds the order sum from below on each chosen hit set
and $T$ bounds the increase in rank. Indeed at step $j$ the orders
$(m_a-jg_a)_+$ sum on those hits to at least
$B_*-j(\Delta+\gamma-L)$. Summing to the empty support cancels
$\Delta$ and the intermediate ranks.

### Two sections through degree fourteen

For each retained partition use the [Newton rows](newton-half.md)
and [extra prices](newton-prices-half.md) of denominator $M=10^8$.
Use the greatest available length $r_0\le r$ for the same partition
and add $(r-r_0)M$ to $s$. Recheck the resulting local quadratics
on the whole probability interval, including content through $r$,
with valuation denominator $\operatorname{lcm}(1,\ldots,11)$.
The 145 partitions and 36914 states give
$$
 \min_\pi(\lfloor B_\pi\rfloor-Qn(0.0035)/M)-87000000
 \ge621182.
$$

Use $b=3$, so $\mathcal L(b)=1695291677787647587648$.
At deficit at least 87000000 take uniform order $m$ and $T=0$.
On the complement every distribution has $V>V_0=0.0035$. Take
the minimum-norm hit vector $p$ and
$m_a=\lfloor m+l\sqrt{V_0/V}(p_a-\alpha)\rfloor$ with $l=19604$.
First variation gives $\sum_{a\in I_f}(p_a-\alpha)\ge nV$.
The [spacing estimate](weighted-curvature.md#a-bound-on-slope-changes)
and $\sqrt{V_0}<1/12$ permit
$$
 B_*=(m-1)A+\lfloor nlV_0\rfloor,\qquad
 T=Pn(9l^2V_0/14+3l/12).
$$
The floors of the margins in (1) divided by $mZ$ are 7500 and 164265.

### Extension through degree twenty-one

Use the [weight-nine prices](../../../scripts/probes/fourth_order_lists/nine_ranges.json)
of denominator $10^9$ where present. Use the same default
discriminant pricing elsewhere apart from eight new length-ten rows
at retained degrees 20 and 21. Those rows are in the verifier with
$Q=29M$. All local inequalities are checked again.

Use $b=d_0$ and the [eight-interval rank estimate](nine-ranges.md#occupied-orders-in-eight-intervals)
on this smaller support. It gives
$$
 J=46185155619601491/224,\quad K_*=423006593031459,\quad
 l=\operatorname{round}(Z/J)=22321.
$$
Run the [successive ranges](nine-ranges.md#successive-deficit-ranges)
for each partition with these constants and the corrected $B_\pi$.
Begin with uniform orders. Each step uses the least nonnegative
endpoint prescribed there from (1) with the same 10000 reserve.
At the next step the moment bound forces variance above the chosen
$V_0\le1/144$ for every distribution below the preceding endpoint.
Use the same minimum-norm orders with the new $l$ and
$T=n(Jl^2V_0/2+K_*l/12)$. Each sequence reaches zero.

The verifier checks 886 partitions and 180522 compressed local
states. The minimum normalized interpolation floor is 118 and
the minimum moment margin rounds down to 10002. The maximum
numbers of sections at retained degrees 15 through 21 are
$7,6,5,5,6,11,6$. The table takes cumulative maxima since $d_0$
can be smaller than the actual degree.

## Population and verification

For $q=1$ use the [direct regular chart](seventeen-ranges.md#population-on-the-regular-open-set)
with $(E,G)=(\max(7,d-1),7)$. The last partial omits the last slot,
so the scaled derivation and the cleared numerator recurrence each
add at most these caps. For $q=2$ use the
[regular derivative graph](nine-ranges.md#regular-population) with
$(E,G)=(\max(11,d),11)$. The factor itself and its raised derivative
fit level one. The graph on the separant open costs at most twice
the cycle degree of the proper intersection. Both cases satisfy
the [differential-cut conditions](differential-cuts.md#the-count),
including $6A\ge n$, $10(A-k)\ge n$, initial levels below $k-2600$
and the charge below the characteristic.

Apply the [mixed degree bound](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product)
using actual degrees first. The coefficients in the auxiliary
caps are nonnegative for $E\ge G$. At equality the extra truncated
fifth power has zero second derivative. For $s_d$ sections from
the table the resulting ceiling, including coefficient roots, is
$$
 s_d\left\lfloor q(k+80)^3\Phi(E,G;d,10;33160,18023)\right\rfloor+d-3 .
$$

The [verifier](../../../scripts/probes/fourth_order_lists/ten_ranges.py)
returns the maximum charge and provides per-factor values via
`cost(d,q)`. Run from the repository root with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/ten_ranges.py
