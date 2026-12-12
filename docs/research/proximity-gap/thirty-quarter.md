# Multiplicity thirty at quarter rate

Fix $n=2^{30}$ and $k=2^{28}$. For every injective grid over a
prime field $p\ge P_{\rm BLS}$, at every positive interleaving
width, the list at **474,242,855 agreements** or more has size
at most $\lfloor p/2^{128}\rfloor$ for every centre. Thus
**599,498,969 errors** are safe and first failure is at least
**599,498,970**, gaining 30,770 over the
[second trace calculation](second-trace.md). This is a written
bound with exact arithmetic checks. The exact first failure is open.

## Move a cost from the first equation to the last few factors

Reducing the required primary multiplicity by one makes it easier
to construct two independent equations. It also raises the degree
of the product that can occur in both. The old final comparison
would lose the gain on the new product. Instead, stop after three
ordinary stages and count each of nineteen remaining exceptions
separately. Ten use the second discriminant coefficient. The two
heaviest quadratics use the same rank calculation as a cubic with
one fewer last-slot factor charged at each step.

## Initial comparisons

Use the [scalar reduction and primary argument](quarter-cuts.md)
with $A=474242855$, $D=k-1$ and $\gamma=A-D+4$. With notation
$(m,W,v,c,C)$ for order, weight, total degree, last degree and
$t+4x$ cap, use
$$
 P=(2310,2264,4058,416,11180),\qquad \ell=30.
$$
Here $t$ is total jet degree and $x$ counts positive-order factors.
The cutoff $L=mA-29\gamma=1089532580334$ exceeds $Dv$. The jet
count, total moment, weight moment and rank are
$$
 (Z,P_t,U_w,R)=(142561961677374,354244515603339837,
                 254515209101611791,56097390569854483).
$$
The projection margin $L(Z-1)-DP_t+U_w-nR$ is
$18987155958476546$. At one fewer agreement it is
$-306196678627611267$. Multiplicity thirty satisfies
$\ell^3\le54(\ell-3)^2$. The initial common product has caps
$(135,75,13)$.

Use [the tilted schedule](tilted-quarter.md#interpolation-and-the-four-deletion-stages)
for Early and Middle, including their original supports and width
corrections. The minimum margins are $1067577976426430296$ and
$73320789518625227902802$, with remaining caps $(64,23,5)$
and $(47,15,3)$ respectively. At Late apply the
[ordinary quotient test](shifted-quarter.md#deletion-before-the-quadratic)
using $m=24000000,W=23395200,v=42410400,C=115728000$,
allowance $\gamma$, graded reduction $d$ and slope $3/4$.

| Last degree | Last cap $c$ | Tested pairs $(d,w)$ |
|---:|---:|---|
| 1 | 3946800 | $(31,11),(22,12),(17,13),(14,14),(12,15)$ |
| 2 | 3946800 | $(34,10),(26,11),(16,13),(10,14),(9,15)$ |
| 3 | 3336000 | $(18,12),(13,13),(8,14),(8,15)$ |

The smallest Late margin is
$1588361987264645921245445636277880276867104524$ at $(18,12,3)$.
A product dominating a test admits the corresponding deletion.
Repeat from the first applicable stage until no test applies.

## Nineteen remaining cases

For a split product of last degree two or three, maximize the
[sum of the separate graph charges](tilted-quarter.md#accounting-for-all-trajectories)
over all splits. Below we describe the alternative charges for
primitive irreducible products, always counting regular words.

**Ten quadratics.** Use [the second trace bound](second-trace.md)
including the proof of $5q_0\le4d-6$ when the leading coefficient
involves $Y_3$. The table gives $U$ in millions in increasing order
of degree.

| Weight | Degrees | $U/10^6$ |
|---:|---|---|
| 11 | 23, 24, 25 | 9, 8, 6 |
| 12 | 17, 18, 19, 20, 21 | 11, 9, 8, 6, 5 |
| 13 | 12, 13 | 9, 8 |

For $d=25$ the discriminant has degree at most 48, so the largest
odd multiplicity is 47 and the shift 32 still suffices. In all
cases $32U+200<p$ and $U<A-D$. For low contact use the
[uniform supports](quadratic-trace.md#population-arithmetic) with
$B_1$ at weight eleven and $B_2$ otherwise. Use slope $7/10$ for
$\gamma-U$ and graded reduction $\max(d,5\lceil w/4\rceil)$.
The smallest margin is $34279877894404909724550139918576546302$
at $(17,12,2)$. Add this proper intersection cost to the larger
of the determinant and trace estimates for high contact.

**Seven cubics.** For weight twelve and degrees 15 through 17
apply the [missed-site estimate](leading-cubic-hit.md). At weight
thirteen use [the content bound](top-cubic-hit.md) in degrees nine
and ten and [the stopped calculation](stopped-cubic.md) in degrees
eleven and twelve. All three hit requirements hold at the present
$A$, taking a subset of hits if necessary.

**Two more quadratics.** Take $d=14,15$, $w=13$ and last degree two.
Use [the stopped cubic proof](stopped-cubic.md) with the following
parameters. The only change to the shape of the support is that the
last cap at step $j$ is $c-2j$. For the full comparisons the graded
reduction 20 is valid since weight thirteen requires at least four
positive slots. The lower degree 14 gives an upper bound for the
loss for both degrees.

Write $e=\Delta+13-dD\ge0$, $s=A/n$ and $V=0.19521-s^2$.
Use the support $(1000000,972830,1766700,166310,4821100)$
for both full comparisons. At $e\ge E=600000000$ take uniform
orders and slope 3 since $3D\le\gamma+E$. Otherwise, if every
distribution on the chosen hit sets has variance at least $V$,
use slope $3/4$ and common weighted orders with scale 1342169.
The jump bound is $1539482396558618098380$, giving weighted
cutoff 474436781302554. The respective margins rounded down are
$41891942116028519656466091768235617410$ and
$109948788790722315080805100704751835958$.

In the remaining case fix a distribution of variance at most $V$.
Take $m=12000000$, $W=11600000$, $v=\lfloor mA/D\rfloor$,
$c=1950000$, no grade cap and $J=300000$. Use slope $3/4$ through
$J$. Put $T=mZ$, $H=(dD-13+\gamma)/A$. Apply
[the stopped inequality](stopped-quotient.md#one-quadratic-per-contact-order)
with $\alpha=4400000T/n$, $\beta=220000000T/n$. Bound the terminal
dimension by summing
$$
 (mA-J(dD-13+\gamma+e)+W-13J-Dt)_+
$$
over terminal jets and use the larger of its value at zero and
its value at $E$ plus $\alpha E$ as $F$. For the subtracted rank
use equality on the enlarged local spaces at the terminal caps.
After multiplication by $n/T$ the minimum site margins rounded
down are 60,691 at order ten and 11,359 at order nine respectively.
Order 40 covers the infinite tail. Each alternative therefore gives
a proper auxiliary on the entire regular population. The largest
total and weight caps $(v,W)$ above suffice for its cylinder cost.

## Complete population check

There are 619 terminal triples, including the empty product. Charge
the 600 ordinary ones by the usual partition estimate. For all cases
include the small and singular charges and use outside caps
$(270-2d,150-2w)$. Subtract the final $(d,w)$ from the entry caps
of each deletion stage, skipping a stage when the last degree
cannot have fallen or the remaining caps exclude a positive-last-degree
factor. In the mixed bound enlarge a remaining total cap to at least
its remaining weight plus one. There are 89,284 cofactor comparisons.

| Group | Maximizer | Total ceiling |
|---|---|---:|
| Empty | $(0,0,0)$ | 56443451919671280670916026914938640405 |
| Ordinary linear | $(47,10,1)$ | 150949063612610573651114328159192849694 |
| Ordinary quadratic | $(16,12,2)$ | 153104064208109927134930965161288825392 |
| Ordinary cubic | $(14,12,3)$ | 148338279584188903645141667500951765517 |
| Special | $(17,12,2)$ | 139617957507638529060298619067421118913 |

The minimum budget exceeds the maximum by
$991123413848729293891189365612699093$. Run the
[combined verifier](../../../scripts/probes/fourth_order_lists/thirty_quarter.py)
with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/thirty_quarter.py
~~~
