# Direct contact prices for every grade at degree ten

For every prime $p\ge P_{\rm BLS}$, every injective grid of length
$n=2^{30}$, every positive interleaving width and every received
word, at dimension $k=2^{29}$ at most $\lfloor p/2^{128}\rfloor$
messages have **723,197,989 agreements** or more. This makes
**350,543,835 errors** safe and puts first failure at or above
**350,543,836**, improving [the joint-order argument](simultaneous-half.md)
by 8,609 errors. This is a written proof with
[exact arithmetic checks](../../../scripts/probes/fourth_order_lists/priced_half.py).
The adjacent crossing is open.

## Why degree ten can be removed

Previously the remaining degree-ten equation needed a count of
sites where the leading coefficient vanished. That count constrained
the total contact but lost the relation between the two local ranks
at each site. Retain the contact $g$ itself and assign a smaller
initial order where $g$ is large. The separant pays for the reduction
on each selected set of hits. The benefit comes from minimizing the
**difference** between the terminal and initial ranks at the same $g$.

Use the [combined inequality](simultaneous-half.md#the-combined-inequality)
with $A=723197989$, $D=k-1$, $\gamma=A-D+4=186327082$,
$\eta_F=132706136$. In the linear case at weight nine and degree ten
take $(m,W,v,c,C)=(5120000,3732795,6897106,697711,24188730)$
from the [affine comparison](affine-ten-half.md). Let
$e=\Delta+9-10D$, $H=10D-9+\gamma+e$. Every grade
$\mu=\max(3t+2x)$ is between 30 and 48 since $t\le10$, some
$t=10$, and the number $x$ of positive slots with repetitions
is at most nine.

For each exact grade use $J=125000$, $r=0$, $M=m+bc_*$. The orders
at step $j$ are $(M-(b+j)g)_+$, and the cutoff is
$L_j(e)=MA-(b+j)H$. Indeed the separant gives $\sum_I g\le H$ on
any chosen $A$ hits of a regular solution. The orders sum to at
least $L_j(e)$ there, and multiplication by the current product
gives the injection for the next local rank. The terminal caps
are $(W-9J,v-10J,c-J,C-\mu J)$.

For each closed interval $[u,v_e]$ below evaluate the width loss
at $L_0(u)$ and extra slope $\sigma$, so $D\sigma\le u+\gamma$.
This upper bound holds throughout the interval. The terminal
dimension is at most
$\sum_{\rm terminal}(L_J(e)+W-9J-Dt)_+$, convex in $e$.
Subtracting it from the signed initial dimension and the fixed
loss leaves a concave function. Check both endpoints, adding $n$
times the least terminal minus initial rank over $0\le g\le19$.
The latter range includes every site by primitivity, and the
terminal ranks use [triangular equality](triangular-contact.md#formula).
The last column is the minimum normalized floor over all 19 grades
and both endpoints.

| $u/10^6$ | $v_e/10^6$ | $b$ | $c_*$ | $\sigma$ | Floor |
|---:|---:|---:|---:|---:|---:|
| 0 | 600 | 31500 | 8 | $1/3$ | 10511 |
| 600 | 1100 | 30500 | 9 | $4/3$ | 11277 |
| 1100 | 1610 | 29500 | 9 | $7/3$ | 15377 |

The minimum signed surplus is
$94941732945565728248447194657799723797713$. At $e\ge1610000000$
the full comparison with grade 30 and extra slope $10/3$ has floor
2704. Thus in every case there is a proper auxiliary. No variance
or leading-coefficient hypothesis is needed for degree ten.

## Remaining cases

Keep [the previous coverage](simultaneous-half.md#coverage-and-total)
and its population bounds, making the following changes.

* In Middle increase the contact gap to 18100000. For $(3,9,2)$
  the low-contact comparison gives floor 694. Otherwise the lower
  excess is at least $4340000000$ by the same two derivative bounds.
  The upper interval starts at $4700000000<9D$ and uses extra slope
  $109/12$, giving floor 2258. In between use the original joint
  prices $(417,120)$ and $J=1450$. The endpoint floors are 314157
  and 147759.
* At last degree one and weight at least ten use the above affine
  support for the comparisons at degrees four, five and six. The
  floors are 237, 237 and 2548. It meets the original Linear caps.
* For [grade and height intervals](height-bands-half.md) at weight
  nine keep degree twelve, then split the first interval of grades
  at degree eleven into 33–34 and 35–36 with the original centre on
  each. Use the degree-twelve grade cap 24055200 also for the full
  degree-eleven comparison at grade at least 49. The smallest of the
  forty stopped floors is 787.

The primary cutoff $1787568546224$ gives surplus
$14456991752418047233260$. All 233 retained duals, 369 split states
and the two sets of 4772 and 3968 cofactor checks pass. Even retaining
the old degree-ten allowance in the population maximum gives
$153456710673180146277944851573983207211$, below the minimum budget
by $638476948778510150877302952918317274$.

    python3 -B scripts/probes/fourth_order_lists/priced_half.py

The limiting comparison at degree eleven, grade 33, excess at least
$1030000000$ and slope $9/4$ has strict signed margin
$1747158601160761636228643992011805871$. At $A-1$ it gives
$-7283555761365039207031601332236315210$. This is a limitation of
that choice of slope.
