# Half-rate quadratic comparisons by ordinate degree

At each of **723,200,000**, **723,210,000** and **723,171,000**
agreements the following calculation covers the weight-eight,
last-degree-two branch of the [half-rate argument](stopped-half.md).
It uses the original Adaptive support and fits the existing population
charges. This is a written branch lemma with exact arithmetic. A global
list bound at one of these counts also needs the primary interpolation,
the other deletion branches and their combined population check there.

The key parameter is the ordinate degree $M$ of the leading quadratic
coefficient. As $M$ increases, the variance estimate gets weaker, but
the same coefficient forces larger reductions in two of the support
caps. We apply both estimates within each range of $M$.

## Setup and first comparisons

Use scalar packing on any injective grid over a prime field
$p\ge P_{\rm BLS}$, at positive interleaving width, with $n=2^{30}$,
$k=2^{29}$, $D=k-1$, agreement count $A$ as above, $\alpha=A/n$
and $\gamma=A-D+4$. Use the
[shared parameters and width count](stopped-half.md#shared-parameters-and-width-count).
Let $G$ be the current primitive squarefree product of distinct factors
involving $Y_4$, of derivative weight eight and last degree two.
Write $d,\mu$ for the maxima of total jet degree $t$ and grade $3t+2x$
where $x$ counts positive-slot factors. Write $\Delta$ for discounted
degree with weights $1,D,D-1,\ldots,D-4$ and $g_a$ for forward order
at the received mark. Only regular words remain, so the separant is
nonzero on each trajectory and every choice $I$ of $A$ hits satisfies
$s_I=\sum_{a\in I}g_a\le\Delta+\gamma$.

The nonzero coefficient $B=[Y_4^2]G$ involves only $X,Y_0$. Put
$M=\deg_{Y_0}B$. Then $d\ge M+2$ and $\mu\ge3M+10$. Use
$(m,W,v,c,C)=(384000,276864,517632,36864,1812096)$ for Adaptive.

* If $M\le9$ use the
  [frequency test](filtered-incidence.md#high-contact-on-the-quadratic-product)
  with Middle at $(2,8,2,6)$ and allowance $\Gamma+8$. Indeed
  $g_a\ge10$ forces $B(a,Y_0)=0$ by the fibre divisibility there.
  This uses only the ordinate degree bound. In the discounted degree
  convention $\deg B(X,f)\le\Delta-2D+8$, giving the extra eight.
  Reserve at most $n^2$ exceptions as before.
* At $d\ge17$ use the complete ordinary Adaptive comparison at
  $(17,8,2,51)$. The lower grade follows from $\mu\ge3d$.
  Either comparison removes at least one missed factor, after which
  the deletion procedure restarts.
* Otherwise $10\le M\le14$ and $M+2\le d\le16$. If the product
  splits, it consists of two weight-four last-linear factors of
  positive degrees summing to at most 16. Use Light with allowance
  four for low contact on each and the
  [isolated charge](half-cuts.md#charges) for higher contact on
  that factor. The earlier singular charge includes their intersection.
  The largest sum of the two isolated charges occurs at degrees
  $(15,1)$ and equals $828459834562916889965387259049704384$.
  This fits the single weight-four allowance
  $1563458322886841763096239186646726240$ through degree 28.

In the rest of the proof $G$ is irreducible over the function field.
This ensures that auxiliaries on different subpopulations all cut the
same factor properly.

## Mark estimates through ordinate degree fourteen

Extend the [quadratic covariance argument](stronger-linear-half.md#variance-for-the-quadratic-population)
as follows. Write $e=\Delta+8-12D$. The height of $B$ for weights
$(1,D)$ is at most $10D+e$. Factor over the algebraic closure of the
packed constant field, counting multiplicities. Write $V$ for the
degree of the content, $v_a$ for its order, $U$ for the total
ordinate degree of primitive nonlinear factors, and $h_L,\lambda_a$
for the total height and total ordinary multiplicity at the mark
of primitive linear factors. Put
$$
 t_0=10D+e-h_L-UD-V.
$$
By height additivity $t_0$ dominates the sum of nonlinear height
excesses $H-uD$, where $u$ is the individual ordinate degree.
All excesses are nonnegative. Excluding the polynomial roots of the
linear factors costs at most 14 words and gives
$\sum_{a\in I}\lambda_a\le h_L$ by evaluation.

For a translated polynomial let $\nu_j$ minimize $ji+b$ over terms
$T^i(Y_0-y_a)^b$, where $T=X-a$. By
[top-weight contact](top-jet-contact.md#statement), $g_a\le\nu_2(B)$.
Taking the last free variable squared in the forward chart gives
$g_a\le2+\nu_1(B)$. Take a quarter of the first and three quarters
of the second. For a primitive factor of degree $u$, set
$b=\nu_1$ and $y=\nu_2-\nu_1$. Then $0\le y\le\min(b,u-b)$ by
primitivity and $\nu_2\le2\nu_1$. In particular $y=0$ for a linear
factor. Both minima add on products, so the marks
$$
 w_a=(g_a-\lambda_a-3/2-3U/8)_+
$$
are bounded by $5v_a/4$ plus the sum of nonlinear contributions
$P_a=(b+y/4-3u/8)_+$. Each $P_a\le5u/8$. Also
$g_a\le d+8\le24$ by [primitivity](top-jet-contact.md#two-applications-and-the-formal-boundary),
so $0\le w_a\le23$.

Use the [discriminant bound](tight-quadratics.md#discriminants-on-all-fibres)
$\sum_a[b(b-1)+y^2]\le(u-1)(2H-uD)$ on each nonlinear factor.
Here $u\le14<p$ gives separability. The verifier checks all 369
integer states for $2\le u\le14$ in the two inequalities
$$
 P_a+\frac{s}{2(u-1)}
 \left(\frac{u(u-1)}2-b(b-1)-y^2\right)\le3u/8+f .
$$
First use $f=0$ and slopes $s_2=s_3=1$, $s_5=4/3$, $s_6=5/4$
and $s_u=3/2$ otherwise. Next cap these slopes at $4/3$ and use
$f=1/36$ only at $u=4$, zero elsewhere. Since $n\ge2D$, summation
bounds the contribution by $n(3u/8+f)+s(H-uD)$. At most three
degree-four factors occur even with repetitions. Hence
$$
 \sum_a w_a\le3nU/8+\min(3t_0/2,4t_0/3+n/12)+5V/4 .
$$

## Covariance and comparison

Set $T=13000000$. A tight word admits a choice of $A$ hits with
$s_I\ge\Delta+\gamma-T$. Fix such a choice per tight word.
For every distribution on those words let $p_a$ be the probability
of using site $a$. Put $c_0=\lceil3A/8\rceil$ and
$R_0=2D-8+\gamma-\lceil3A/2\rceil$. Then
$$
 \sum_a p_aw_a\ge R_0+(D-c_0)U+t_0+V-T
$$
by subtracting the linear evaluation bound and the constant terms
from tight contact. In a band $l\le M\le h$, subtract
$\alpha\sum_a w_a$ using the upper estimate. The coefficient
$D-c_0-3A/8$ of $U$ is negative, so use $U\le h$.
The function $t-\alpha\min(3t/2,4t/3+n/12)$ is minimized at $n/2$
since $4\alpha/3<1<3\alpha/2$. Thus
$$
 \frac1n\sum_a(p_a-\alpha)w_a\ge a_0+b_0V/n,
 \quad a_0=\frac{R_0+(D-c_0)h+n/2-T-\alpha(3nh/8+3n/4)}n,
 \quad b_0=1-5\alpha/4 .
$$
Since $w_a\le5h/8+5v_a/4$ and $w_a\le23$,
$w_a^2\le(5h/8)w_a+115v_a/4$. Completing the square in the mean
bounds the site variance by $(5h)^2/256+115V/(4n)$.
For the displayed $V_0$ the verifier checks $a_0,b_0>0$,
$a_0^2>V_0(5h)^2/256$ and $2a_0b_0>115V_0/4$.
Cauchy–Schwarz therefore gives $n^{-1}\sum_a(p_a-\alpha)^2>V_0$.

Use the [weighted comparison](stronger-linear-half.md#two-preimages-per-positive-tuple)
on tight words with this variance threshold, allowance $\gamma$,
$J=19429849960497995458$ and order scale $197223$. For the complement
use uniform orders and allowance $\gamma-T$. Both comparisons use
the same lower degrees $d'=l+2,\ \mu'=3l+10$ from $B$ and need
no upper bound on $e$. Empty subpopulations require no cut.

| $M$ | $d'$ | $\mu'$ | $10^5V_0$ | 723,200,000 | 723,210,000 | 723,171,000 |
|---|---:|---:|---:|---:|---:|---:|
| 10–11 | 12 | 40 | 67 | 34508 / 33450 | 44326 / 43263 | 6036 / 4986 |
| 12 | 14 | 46 | 45 | 103137 / 47063 | 112959 / 56882 | 74654 / 18588 |
| 13 | 15 | 49 | 35 | 137452 / 56604 | 147275 / 66426 | 108962 / 28125 |
| 14 | 16 | 52 | 28 | 171766 / 74350 | 181592 / 84174 | 143271 / 45866 |

Entries give the complement and weighted margins divided by the
product of the reference order and source jet count, rounded down.
The ordinary degree-17 margins in column order are 29544, 39364 and
1061. The original [population accounting](stronger-linear-half.md#population-and-verification)
already pays for two Adaptive cuts and the single weight-four
allowance. Each deletion step reserves up to $n^2$ exceptions,
covering the linear roots here. The degree and characteristic
requirements on the initial product and the differential cuts are
those of the enclosing half-rate proof.

## Replay and integration

Run the [verifier](../../../scripts/probes/fourth_order_lists/split_covariance_half.py)
with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/split_covariance_half.py
~~~

In a successor to the [banded verifier](../../../scripts/probes/fourth_order_lists/banded_half.py),
import the module alongside the other probes and call
`split_covariance_half.adaptive()` inside the agreement-dependent
patch context. This replaces `p.hh.local()`, `h.quadratic()` and the
stopped Adaptive comparison at degree 15. Retain the ordinary
Middle frequency and Light allowance-four checks. The standalone
`replay(t)` also performs these two checks.
