# A half-rate list bound from the occupied range of orders

For any injective length-$2^{30}$ grid over a prime field of size
$p\ge P_{\rm BLS}$, dimension $2^{29}$ and any positive interleaving
width, every received word has at most $\lfloor p/2^{128}\rfloor$
messages at **723,060,000 or more joint agreements**. This gives
**350,681,824 safe errors** and a **first-failure floor of 350,681,825**,
up by 15,000 over [the preceding schedule](paired-prices-half.md).
This is a written bound with [exact checks](../../../scripts/probes/fourth_order_lists/short_tuples_half.py).
The exact crossing and full formalization remain open.

## Proof strategy

There are two reasons to pay attention to the order in which we count.
First, interpolation can force a single factor to carry nearly the whole
list. Then we can use different equations on different parts of its
population, knowing that each equation cuts that factor properly.
Second, when changing the interpolation orders at different sites,
we only pay for monomials whose vanishing orders the change can reach.
For some monomials the degree cap itself puts one of the two possible
orders above the whole range. This observation repairs the covariance
comparison at ordinate degree thirteen. The older estimate with the
same parameters has normalized floor $-10786$ there.

Set $A=723060000$, $n=2^{30}$, $D=2^{29}-1$,
$\gamma=A-D+4=186189093$. Suppose a list exceeds the budget.
Use [the primary and W reduction](primary-w-half.md), with the same
scalar packing, centre, primitive representative $H$ of the remaining
irreducible factor, and gradings $(d,w,q,\mu)$. Here $q$ denotes last
degree. The reduction leaves at least
$152841937653632352266919298844010139475$ regular trajectories on
$H$. For every choice $I$ of $A$ hits the contact excess is
$E_I=\sum_{a\in I}g_a(H)-\Delta(H)$, with $\Delta$ the discounted
degree. Write $e=\Delta(H)-dD+w\ge0$.

The following partition exhausts the 31 remaining triples. Each row
is an alternative. It suffices in each one to cover the remaining
trajectories by proper sections with aggregate degree and weight at most
$(260000000,156000000)$ and at most $n^2$ exceptions.

| $q$ | $w$ | $d$ | Comparison |
|---:|---:|---|---|
| 1 | 8 | 17–20 | [linear estimates](linear-w-half.md) |
| 1 | 10 | 8–10 | [linear estimates](linear-w-half.md) |
| 1 | 9 | 11–16 | common moment |
| 2 | 9 | 10–15 | common moment |
| 2 | 9 | 7–9 | signed |
| 2 | 8 | 12–16 | covariance |
| 2 | 8 | 17–19 | signed |
| 2 | 8 | 20 | ordinary |

Use the [ordinary and weighted comparisons](weighted-curvature.md)
and [signed test](repriced-half.md#signed-tests). Each strict
comparison gives a vanishing auxiliary outside the multiples of $H$,
hence a proper section. The floor of an ordinary or weighted test
means its surplus after losses divided by the reference order times
the full support size, rounded down.

## One weight-nine coefficient argument

Use the [weight-nine proof](nine-moment-half.md) with
$U=20000000$, $Q=45420/100000$, $E_d=(15-d)D+900000000$ and support
$$
 (m,W,v,c,C)=(320000,234300,431090,43450,1509700).
$$
We explain the two changes in its hypotheses.

* For a quadratic last slot, a monomial of derivative weight nine
  still has at least three positive slots. Repeat the coefficient
  row-span checks with all last exponents through two, including
  both the testing rows and the columns. These exhaust weight at
  most nine. The same seven rows of losses $L_r(u)$ pass. The
  argument from the coefficient to the hit moment uses only those
  losses, the degree and the height.
* In degree sixteen the W bound gives $\mu\le53$. For the chosen
  weight-nine coefficient of positive length $r$ and ordinate degree
  $m_0$, we have $3(r+m_0)+2r\le53$. Thus $r+m_0\le15$ as in all
  the other cases. For $e<E_d$ the remaining height at kept degree
  $m'$ is bounded by $(d-r-m')D+e<(15-r-m')D+900000000$,
  including at $d=16$ where $E_d=363129089$.

The excess on every marked set is at least $171757868$ for the
linear factor or $172528083$ for the quadratic. Both exceed
$\gamma-U=166189093$. Thus at $e<E_d$ all words are tight. After
at most twelve coefficient roots are excluded, the 189 duals
give $\sum p_a^2>nQ$ for every probability distribution on the
chosen sets, where $p_a$ denotes marginal inclusion probability.
The verifier repeats the 251,231 local checks. The minimum dual
margin in the normalization of that proof rounds down to 47,145,362.

Use the weighted comparison at lower degrees $(10,9,1,30)$ and
variance $Q-(A/n)^2$. Its floor is **58001**. This works for both
last degrees by monotonicity of the multiplier supports. At $e\ge E_d$
use the ordinary comparison at $(d,9,1,3d)$ with excess lower bound
$E_d$. The floors in order from $d=10$ through 16 are
$8347,9243,10302,11573,13126,15068,17564$. The cases depend on a
fixed degree of $H$, so only one cut is needed. The verifier also
checks the redundant non-tight and degree-sixteen high-grade tests.

## The range of a perturbation

For the quadratic at weight eight use Adaptive
$$
 (m,W,v,c,C)=(384000,276864,517632,36864,1812096).
$$
Fix the positive-slot exponents $(i,j,a,r)$, put $x=i+j+a+r$,
and let $b$ be the ordinate exponent. As in
[the spacing argument](weighted-curvature.md#a-bound-on-slope-changes),
the order to be counted is
$$
 \lambda(b)=\min\{b+\delta_0(b),\ b+3h(b)+\min(h(b),c-r)\},
 \qquad h(b)=\lfloor(C-5x-3b)/2\rfloor
$$
with $\delta_0$ nondecreasing. In an interval of real length $u$
the increasing branch contributes at most $1+u$. The other branch
decreases by at least seven every two steps, so it contributes at
most $2+2u/7$ by splitting into parities.

Put $\alpha=A/n$. In the [minimum-norm distribution](weighted-curvature.md#weighted-interpolation)
let $V=n^{-1}\sum(p_a-\alpha)^2\ge V_0>0$ and use
$z_a=l\sqrt{V_0/V}(p_a-\alpha)$ with $0<l\le m$.
Every interval between $m$ and $m+z_a$ has upper endpoint at most
$m(2-\alpha)$. Choose $X=99254$. Then
$$
 C\ge3v+2X,\qquad v+3\lfloor(C-3v)/2\rfloor-4X>m(2-\alpha).
$$
For $x\le X$ and $b\le v-x$ one has
$h(b)\ge\lfloor(C-3v)/2\rfloor-x+(v-x-b)$.
Thus the second branch stays above this entire range and the smaller
$1+u$ estimate suffices. The [finite interval proof](../../../ArkLib/Research/ProximityGap/Frontier/ShortTupleOrders.lean)
uses integer endpoints. For a real interval containing integers one
can take the first and last integers it contains without increasing
its length.

Let $P$ count positive tuples with weight at most $W$ and $r\le c$,
and $S$ count those with $x\le X$. The ordinary lattice counter and
the [Gaussian polynomial count](telescoping-quotient.md) agree on
$$
 P=9714924980248997729,\qquad S=3336749829390697435.
$$
The bound on slope jumps in any such interval is $K+Ju$ with
$J=(9P-2S)/7$, $K=3P-2S$. Integrating from $m$ in either direction
gives
$$
 R(m+z)\le R(m)+zR'_-(m)+Jz^2/2+K|z|.
$$
For support size $Z$ take $l=\min(m,\operatorname{round}(Z/J))=332142$.
The linear terms cancel in the sum, $\sum z_a^2=nl^2 V_0$ and
$\sum |z_a|\le nl/30$ since $V_0<1/1000$. Flooring orders preserves
the rank upper bound. Use cutoff $(m-1)A+\lfloor nlV_0\rfloor$
as in weighted interpolation and debit $n(Jl^2V_0/2+Kl/30)$.

## Applying the covariance test

For $d\le16$, the ordinate degree $M$ in the leading coefficient
of $Y_4^2$ satisfies $10\le M\le d-2\le14$ by the primary reduction.
Use the [quadratic covariance argument](split-covariance-half.md#covariance-and-comparison)
at lower degrees $(M+2,8,2,3M+10)$. The verifier repeats the 369
local states and tests $a_0,b_0>0$, $a_0^2>V_0(5M)^2/256$ and
$2a_0b_0>115V_0/4$ in that notation. The non-tight population uses
ordinary allowance $\gamma-U$ and the tight population uses the new
weighted estimate with allowance $\gamma$.

| $M$ | $U$ | $10^7V_0$ | Non-tight floor | Weighted floor |
|---:|---:|---:|---:|---:|
| 10 | 21200000 | 7927 | 15226 | 77717 |
| 11 | 18900000 | 6125 | 15200 | 31580 |
| 12 | 16160000 | 4849 | 9918 | 9676 |
| 13 | 13220000 | 3903 | 2959 | 2968 |
| 14 | 10820000 | 3133 | 4517 | 4368 |

One row applies to the factor. The two proper sections have aggregate
pair $(1035264,553728)$ with at most 14 root exclusions.

## Remaining quadratic tests and conclusion

At $(20,8,2,60)$ the ordinary Adaptive test gives floor **2626**.
For weight eight and degrees 17 through 19, use the signed comparisons
of [the paired schedules](paired-prices-half.md#the-quadratic-comparisons)
and [the additional rows](nine-moment-half.md#signed-comparisons).
For weight nine and degrees 7 through 9 use the former. Keep each
price fixed at its reference agreement count. As shown there the
normalized floor changes by precisely the change in agreements at
zero excess and the excess slope is nonnegative. The exact checks
of 102 grades and 2,299 contacts give minimum floors
$32849,126824,170107$ and $49893,41210,31485$ respectively.
Each uses one section with pair bounded by Adaptive.

Every case now fits the proper-section and exception allowance
including [the two linear families](linear-w-half.md). The largest
of the three [section ceilings](primary-w-half.md#regular-proper-sections)
including all prior costs is
$149981496008157934311665934687231565321$, strictly below
$154095187621958656428822154526901524485$. The isolated and split
alternatives were already strictly below that budget. This contradicts
the proposed overflow.

Run the combined proof checks with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/short_tuples_half.py
