# One set of site orders for two derivative constraints

For every prime $p\ge P_{\rm BLS}$, every injective grid of length
$n=2^{30}$ and every positive interleaving width at dimension
$k=2^{29}$, at most $\lfloor p/2^{128}\rfloor$ messages agree with a
fixed word on **723,206,598** or more sites. Thus **350,535,226 errors**
are safe. This gains 18,402 over [grade intervals](banded-half.md).
This is a written argument with [exact checks](../../../scripts/probes/fourth_order_lists/simultaneous_half.py).
The exact first failure remains open.

## Motivation and scope

The [December 12 release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#december-12-2026)
suggested a question about simultaneous vanishing. In Section 3 of
[The abc conjecture](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
a single polynomial must keep divisibility after substitution in
several directions. Here the issue is to impose two derivative
estimates on the **same hit set** while using a single interpolation
space. The argument below works directly with ordinary jets and
integer orders. It uses no theorem from that preprint. In particular,
there is no passage from one prime field to a family of lifts over a
number field.

The starting point is the [variable site order](refined-eighth.md#signed-comparison-with-a-variable-initial-order)
and the [two derivative bounds](shared-contact.md#2-a-second-derivative-forces-a-larger-actual-degree).
Usually one uses the second bound to force a large degree once,
then prices the subsequent interpolation using only the first bound.
That discards which sites have contact at least ten. We keep the
extra information through every quotient. The benefit is largest
when the minimum remaining rank would occur at only one or two
integral contacts. We can change the order exactly there.

## The combined inequality

Use the [previous half-rate setup](banded-half.md) with
$A=723206598$, $D=k-1$, $\gamma=A-D+4=186335691$ and
$\eta_F=132707788$. For a remaining product $G$ write
$H=\Delta+\gamma$ and $g_a$ for its forward contact. On $A$ hits
$I$ of a regular solution the separant gives $\sum_I g_a\le H$.
At weight nine and last degree two let $u_a=\mathbf1_{g_a\ge10}$.
Exclude identically vanishing second derivatives along trajectories
as in [the exceptional count](shared-contact.md#exceptional-trajectories-of-c).
This costs fewer than $n^2$ words once per deletion, within the
existing reserve. Equation (4) of that proof gives
$$
                  \sum_I g_a+D-4\le H+\sum_I u_a.
$$
Take integers $M>0$ and $b\ge r\ge0$, using $r=0$ whenever only
the separant estimate is available. At step $j$ set
$$
 m_{ja}=(M+r u_a-(b+j)g_a)_+,\qquad
 L_j=MA+r(D-4)-(b+j)H.
$$
Adding $b+j-r$ copies of the first bound and $r$ copies of the
second proves $\sum_I m_{ja}\ge L_j$ simultaneously for every word.
This also gives $m_{j+1,a}=(m_{ja}-g_a)_+$. The
[Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/JointHitOrders.lean)
`JointHitOrders.simultaneous` verifies this implication including
truncation. Its theorem `middle` specializes the actual coefficients.

Use the [stopped quotient argument](stopped-quotient.md#the-signed-inequality).
The global cutoff drops by $H$ at each step. Take lower and upper
degrees $d_-,d_+$ and grades $\mu_-,\mu_+$, with exact weight and
last degree $w,q$. Let $e=\Delta+w-d_-D$ lie in $[e_0,e_1]$.
For the loss through $J$, take [the width count](stopped-half.md#shared-parameters-and-width-count)
with lower reductions, cutoff $L_0(e_0)$ and extra slope $\sigma$
with $D\sigma\le e_0+\gamma$. Denote this cost by $\mathcal L$.
The upper bound on $S_J$ is
$$
 F(e)=\sum_{\text{terminal jets}}(L_J(e)+W-Jw-Dt)_+
$$
with lower reductions. Write $R_0(g)$ for the enlarged local rank
at $m_{0a}$ on the original support and $R_J(g)$ for the enlarged
rank at $m_{Ja}$ on the support with upper reductions. The latter is
a lower bound by inclusion and [triangular equality](triangular-contact.md#formula).
For the initial jet count $Z$ and total-degree and weight sums $P,U$,
it suffices that
$$
 \min_{e\in\{e_0,e_1\}}\big(L_0(e)Z-DP+U-\mathcal L-F(e)\big)
 +n\min_{0\le g\le d_++w}\big(R_J(g)-R_0(g)\big)>0.                 \tag{1}
$$
Indeed $F$ is convex, the first expression before minimization is
concave, and [primitivity](top-jet-contact.md#two-applications-and-the-formal-boundary)
gives the contact bound even at misses. Summing the rank difference
at each site and telescoping gives a strict dimension gain at some
step below $J$. This last implication is `JointHitOrders.stopped`.
The construction and dimensions of the polynomial spaces are written
inputs to the Lean inequalities.

### Middle at weight nine

Use Middle and the gap 18000000 of [the preceding proof](banded-half.md).
The low-contact test gives margin 7613. Otherwise the derivative
bounds give $e=\Delta+9-3D\ge4341439110$. Use a full comparison
at $e\ge4650000000$ with extra slope 9 and lower grade 15, giving
7969. In between $d\le11$ since $4650000000<9D$, and
$15\le\mu\le51$ since weight nine requires at least three positive
slots and at most nine occur in any term. Take
$$
 (d_-,d_+,w,q,\mu_-,\mu_+)=(3,11,9,2,15,51),\quad
 (M,b,r,J)=(67753,417,120,1450),
$$
$$
 [e_0,e_1]=[4340000000,4650000000],\qquad \sigma=42/5 .
$$
The second minimum in (1) is at $g=10$. The floors of the full
expressions divided by $mZ$ are 321220 and 180914. In particular
the auxiliary works for the entire regular population of this
product, even if the product splits. The previous single full
comparison using only the lower excess 4341439110 had floor $-13843$.

### Linear at weight eight

Full comparisons cover $d\ge18$, then $\mu\ge63$ and
$e=\Delta+8-17D\ge600000000$ at degree seventeen. Their respective
floors are 12334, 15178 and 8608, the last with extra slope $4/3$.
For each exact grade 51 through 62 take
$$
 (d_-,d_+,w,q)=(17,17,8,1),\quad (M,b,r,J)=(5489200,28400,0,128000),
 \quad [e_0,e_1]=[0,600000000],\quad \sigma=1/3.
$$
For all twelve grades the minimum rank difference occurs at 13.
The smallest endpoint floor is 10174 at grade 62. This uses only
the first derivative and takes no variance hypothesis.

## Coverage and total

Follow [the grade interval proof](banded-half.md), retaining the
original population caps. Use $c=150$ for both weight-twelve
Light comparisons, with lower grade 15 at $(3,12,2)$ since
weight twelve needs three positive factors. Keep allowance four
on the original Light support. Middle keeps all other comparisons,
including the frequency criterion. Linear keeps degrees 29, 27,
24 and 21 in weights four to seven, and the degree-four through
degree-six schedule at weights ten and eleven. Use the following
additional comparisons at the actual $A$.

* At weight eight and last degree one, use the
  [single excess threshold](deep-cubic-half.md) for the retained
  degree sixteen. The smallest of the 233 dual floors is 6689404.
  The three high-contact comparison floors are 9079, 13693 and 9264.
* At weight eight and last degree two, use [the ordinate degree
  split](split-covariance-half.md). The 369 local states pass.
  The most expensive split pair has degrees 15 and 1 and is covered
  by the original single-factor charge at weight four.
* At weight nine and last degree one, use [grade and height
  intervals](height-bands-half.md) above degree ten, with minimum
  stopped floor 7392, then the [affine tail bound](affine-ten-half.md)
  at degree ten. Its limiting normalized floor is zero. The signed
  margin is strictly positive. The same test fails at $A-1$.

The primary cutoff $1787589621056$ gives surplus
$15528064695750018870636$. The original and residual cofactor
calculations check 4772 and 3968 cases. The ceilings after aggregation
are as follows.

| Population | Upper bound |
|---|---:|
| Empty, through weight four or split quadratic | 34786511356574709985444258418652731202 |
| Weights five through seven | 152081781252564887893626886939165559010 |
| Other weight at least eight | 151054221644090085748283986161926304444 |
| Retained $(10,9)$ | 153456710504469959773051918189937681251 |

The maximum is below the minimum budget by
$638477117488696655770236336963843234$. Run the entire calculation with

    python3 -B scripts/probes/fourth_order_lists/simultaneous_half.py
