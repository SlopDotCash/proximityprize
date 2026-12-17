# One interpolation support for 55 half-rate triples

Use the [common-cofactor reduction](primary-below-half.md) at
$A=723000000$, $n=2^{30}$, $D=2^{29}-1$ and $\gamma=A-D+4=186129093$.
Retain its hypotheses on the grid, field, packing, irreducible
factor and regular trajectories. **One proper section per surviving
factor**, of degree at most 3368 and weight at most 1830, together
with at most 18 exceptions, suffices for the 55 triples below.
These include 28 of the 31 terminal triples and all 27 lower-degree
linear triples at weights eight through ten. In particular we can
drop the paired-base estimates at those weights. At weight seven
the paired estimate is now optional. Using it lowers the largest
total ceiling from $145359582759600281199703239634715861435$ to
$112254651286743654380893261806939618196$ at the same agreement
threshold. The argument is written with exact arithmetic checks.

## Excess and variance

At the isolated step retain the last-linear factors at weights
eight through ten. Each has total degree $d\ge3$ by $w\le3d+1$.
The previous split cases have already been handled since their
factors have weights at most seven. In every row let $q$ be last
degree, $w$ weight and $E_0$ the lower bound on excess
$\sum_{a\in I}g_a-\Delta$ for any $A$ marked hits of a remaining
trajectory. For the four extra ranges $(q,w,d)=(1,8,3$–$13)$,
$(1,8,14$–$16)$, $(1,9,3$–$10)$ and $(1,10,3$–$7)$ use the
[common cofactor](primary-below-half.md#four-tests-with-one-cofactor-charge)
ratio at the left endpoint, without a height cut. Use L for weights
eight and nine and T for weight ten. The other rows keep their
previous bounds. All excesses are at most $\gamma$ by regularity.

| $q$ | $w$ | $d$ | $E_0$ | $10^5 V_0$ | Newton minimum | Interpolation floor |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 8 | 3–13 | 134412084 | 400 | 35493630 | 199998 |
| 1 | 8 | 14–16 | 159893731 | 250 | 1582345 | 169835 |
| 1 | 8 | 17–18 | 169415095 | 185 | 2892410 | 45371 |
| 1 | 9 | 3–10 | 150317748 | 400 | 248173400 | 580165 |
| 1 | 9 | 11–17 | 167714474 | 185 | 8624751 | 22499 |
| 1 | 10 | 3–7 | 166753469 | 400 | 428770373 | 876487 |
| 1 | 10 | 8–11 | 176841000 | 185 | 245593314 | 161768 |
| 2 | 8 | 12–20 | 160067680 | 250 | Layers | 105160 |
| 2 | 9 | 11–16 | 171726172 | 185 | 27932577 | 41572 |

Fix one marking $I$ per trajectory. Choose a shortest positive-slot
monomial of weight $w$ with nonzero bivariate coefficient $B(X,Y_0)$,
of length $r$. Its height is at most $\Delta-rD+w$. Remove at most
$d-r$ polynomial roots of $B(X,f)$. For any probability distribution
on the remaining words write $p_a=\Pr(a\in I)$, $\alpha=A/n$ and
$V=n^{-1}\sum_a(p_a-\alpha)^2$. We claim $V>V_0$.

### Lengths three through ten

In all but the weight-eight quadratic row we have $r\ge3$.
Use the [length bands for weights nine and ten](terminal-below-half.md#the-same-moment-estimates-at-two-weights)
including the two last degrees at weight nine. For length eight
one can weaken the third entry from three to two. This agrees with
the [weight-eight bands](linear-hit-moment.md). Apply the
[Newton polygon comparison](newton-half.md#primitive-groups)
to $B$ with these bands. It uses only the height, the local
length inequality and nonzero evaluation. For retained ordinate
mass $m_*$ we have $j=r+m_*\le d$. After removing degree-one
groups, the contact lower bound in that comparison becomes
$jD+E_0-w+E$, with $E$ the height allowance there. It cancels
using the same pair and evaluation prices. Thus $V\le V_0$ implies
$$
 M(jD+E_0-w)-C-sA-bn(\alpha^2+V_0)\le0,
$$
where $M=10^8$, $C$ sums the constant, pair and evaluation costs
and $s,b$ are the linear and quadratic prices.

Take the [Newton rows](newton-prices-half.md) through degree 18
for $r\le8$ and degree 13 for $r=9$. For the missing length-nine
partitions through degree 17, use the length-eight row of the same
partition and add $M$ to $s$. At length ten only the empty partition
survives through degree 11. Use the length-nine empty row with the
same increment. The verifier retests all 407 rows including these
14 additions at all 392320 local states, using denominator
$\operatorname{lcm}(1,\ldots,15)$ for clipped valuations.

For a reference comparison use $V_*=0.00185$ and substitute
$E_0-w=\gamma-8-18414621$. The minimum left side divided by $M$
and rounded down is 1191787. For each row in the table restrict to
$r\le w$ and $j$ at most the upper degree. Add the floor of
$$
 18414621-(\gamma-E_0+w-8)-bn(V_0-V_*)/M
$$
to each corresponding reference floor. This gives the positive
Newton minima in the table.

### The length-two row

Here $B=[Y_4^2]H$. Use the [squarefree layer estimate](squarefree-layers-half.md#layer-estimate-for-arbitrary-length)
with $r=2$. Each of the first two layers has degree $u\le18$.
In inequality (2) there use the same $s_u,h_u$ and replace the
quadratic price $K_u$ by 11 throughout, dropping the variance
correction. For $\alpha=723000000/n$ the left side is at most
$312045059681/576716800000<0.542-18/n$ in the 1426 tests over
both intervals of $p_a$. This includes the empty layer. Summing
as there and using $\deg_{(1,D)}B\le\Delta-2D+8$ gives
$$
 E_0\le10+2n(0.042+11V).
$$
At $V\le0.0025$ the right side is at most 149250124, below $E_0$.

## One proper section

Take the same support $(m,W,v,c,C_*)=(2500,1830,3368,339,11795)$
for each row. Its jet count, total and weight sums, enlarged local
rank and positive-slot tuple count are
$$
 (Z,P,U,R,J)=(50232059044559,102120302497348024,72342645491067140,
              33228102323651590,19617008579).
$$
For a nonempty family use the [minimum-norm weighted orders](weighted-curvature.md#weighted-interpolation)
with $\ell=\operatorname{round}(7Z/(9J))=1992$.
Here $\ell A<mn$ and $0<V_0<V$. For the shifts
$z_a=\ell\sqrt{V_0/V}(p_a-\alpha)$ use $\sum |z_a|\le n\ell b_0$
by Cauchy, with $b_0=1/10$ for $V_0=0.004$ and $1/20$ otherwise.
The shifts sum to zero, their squares sum to $n\ell^2V_0$ and the
orders $\lfloor m+z_a\rfloor$ are nonnegative. First variation
gives cutoff $L=(m-1)A+\lfloor n\ell V_0\rfloor$ on each marking.

Use the [full chain of quotients](squarefree-layers-half.md#interpolation-by-excess-interval)
with allowance $\gamma$. For degree left endpoint $d_0$ let
$\mathcal M$ sum the positive shifted counts using
$(d_0,w,q,3d_0)$. These lower shifts enlarge the loss.
The final column of the table divides
$$
 LZ-DP+U-nR-Jn(9\ell^2V_0/14+3\ell b_0)-\gamma\mathcal M
$$
by $mZ$ and rounds down. Positivity gives one equation outside
the multiples of the irreducible factor on every remaining word.

## Population

Use the [regular section bound](primary-w-half.md#regular-proper-sections)
with first degree $\max(d_{\rm hi},w+1)$ for the upper degree
$d_{\rm hi}$ in each row. Including the roots, the maximum is
$1910322867520352479145748591274681$. For $(1,8,19$–$21)$ retain
the [signed comparisons](eight-linear.md#signed-and-uniform-comparisons)
with maximum charge $179375697895829299416361644045866666$.
The split and isolated graph cases for individual weights through
six and eleven, including the preliminary charges, cost at most
$64351097733841451100412195380929156952$.

For weight seven the actual degree cap is 24. In the
[paired-base calculation](sixteen-base.md) use $(24,7)$ giving
ambient volume $16360/9$, paired volume $8824/3$ and leading
coefficient $11948/9$. The ceiling after adding
$C_{\rm out}=1965649119314279863359861636263569512$ is
$112254651286743654380893261806939618196$, the largest alternative.
Even using only the [isolated graph](isolated-low.md) at weight seven
gives $152980723141033726323902876210672078952$ including the same
preliminary charges, below $154095187621958656428822154526901524485$.
This gives a second proof of the [same safety floor](combined-below-half.md)
without the paired-base estimates.

The [exact replay](../../../scripts/probes/fourth_order_lists/one_support_below.py)
uses the primary input and the signed bounds from the cited results.

    python3 -B scripts/probes/fourth_order_lists/one_support_below.py

## Formal scope

[OneSupportBelow](../../../ArkLib/Research/ProximityGap/Frontier/OneSupportBelow.lean)
checks the slope choice, the three largest losses at their respective
variance levels, and the coverage of all nine mass entries by those
maxima. After clearing denominators, the margin is at least $22499mZ$
in every case. The final population comparison uses the supplied
individual bounds. The dimension counts, Newton estimates, geometric
reduction and signed comparisons are separate inputs.
