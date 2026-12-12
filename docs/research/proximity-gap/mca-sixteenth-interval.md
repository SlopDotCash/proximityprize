# Interval caps throughout the rate-1/16 MCA argument

**Result.** Put $n=2^{30}$, $k=2^{26}$, $D=k-1$ and $A=213784000$.
For every injective grid of length $n$ over a prime field of order
$p\ge P_{\rm BLS}$ and every positive interleaving width, $A$ agreements
suffice for Grand MCA at tolerance $2^{-128}$. This gives safety through
**859,957,824 errors** and puts any first failure at **859,957,825 or
above**, a gain of **425,000** over [the preceding sixteenth-rate
proof](mca-sixteenth-minor.md). This is a computer-assisted written
bound. It uses the campaign's written Taylor and geometric arguments.
It gives neither an exact threshold nor an end-to-end Lean theorem.

## One cap, two ways to use it

Use the preceding proof's scalar projection, one polynomial per bad
label, original nonjoint support and $A$ marked agreements, and strict
assignment as in [third quotient](mca-third-quotient.md) §§1–2.
Over $K=\mathbb F_p(X)$ write a monomial as
$Z^cY_0^sY_1^iY_2^jY_3^\ell$ in the scalar and divided jets. Put
$t=s+i+j+\ell$. Our five caps $C=(H,V,W,L,U)$ bound, in order,
$$
 c+t,\quad t,\quad i+2j+3\ell,\quad\ell,\quad j+2\ell.
$$
Write $N,J$ for the population and sum of $t$ under $C$. For the current
primitive squarefree product $f$ of pending regular factors write
$(h,d,w,a,z)$ for its actual maxima, and $\delta$ for the maximum of site
degree plus $Dt$. These six maxima add under multiplication, because
the highest parts for each weight multiply without cancellation.
In particular
$$
                 2a\le z\le\lfloor(w+a)/2\rfloor .
$$
The lower bound uses a monomial attaining $a$, the upper bound uses
$2(j+2\ell)\le i+2j+3\ell+\ell$. Thus a quadratic in the third jet
has **exactly** $z=4$ at index seven and $z\in\{4,5\}$ at eight.
These statements also hold for products. No regularity of the
coefficient of the highest power is needed for these inequalities.

The new cap is unchanged under recentering $Y_0$ by the scalar line.
Use the exact enlarged local rank $R$ of [Taylor intervals](taylor-intervals.md)
(1), with its interval parameter set to $U$, including the extra
constraints on the gain. Dropping terms from the old sum without
recomputing the gain would be unjustified. All uses here have
$V\ge m+W$ in the uniform calculation, or omit $V$ in the enlarged
local spaces for the signed calculation. The rank at nonpositive order
is zero.

**Uniform comparison.** Use $V=\lfloor(mA-1)/D\rfloor$ and
$\Sigma=mAN-DJ-nR(m;C)$. Primary needs $\Sigma>0$.
For a removal corner $(x,y,r,t_0,a_0,\eta)$ assume
$(h,d,w,\delta,a)\ge(x,y,r,t_0D,a_0)$ and contact excess at most
$\eta$. Require
$$
 \Sigma>\eta\sum_{b\ge1}N\left(
 H-bx,\ \min\left(V-by,\left\lfloor
 {mA-1-bt_0D-(b-1)\eta\over D}\right\rfloor\right),
 W-br,\ L-ba_0,\ U-2ba_0\right).                         \tag{1}
$$
Here $N$ is zero for negative caps. To see the sign of the last
subtraction, follow the division argument of [capped rank](mca-capped-rank.md)
§2. If every solution is divisible by $f$, divide by its primitive
representative. After $b$ divisions the local orders are at least
$(m-bg_x)_+$ for chart orders $g_x$ of $f$. The resulting site cutoff
before restoring the $b$-th excess is $mA-b\delta-(b-1)\eta$,
strictly. Tightening it by $\eta$ costs at most $\eta$ per remaining
monomial. The true new cap is $U-bz$, **at most** $U-2ba_0$.
Hence (1) overcounts the loss. Since $w>0$, division must terminate
with a nonmultiple. The restored cutoff and contact inequality
$\sum_{\rm marked}g_x\le\delta+\eta$ force identical vanishing on
each pending witness. This proves that the interval cap can be used
already at the primary stage and through every uniform removal.

**Signed comparison.** Here subtract the *actual* $z$. Use the ordinary
evaluation case of [signed minor](mca-signed-minor.md) §1 and the
argument of [interval minor](mca-interval-minor.md). Set
$C'=C-(h,d,w,a,z)$, mark its counts with primes, put $B_0=N-N'$,
and use hats to omit only $V$. With slope $\iota>0$ and integer $b$,
let $q_g=(m+\iota(b-g))_+$. For every nonnegative integer $g$ require
$$
 F_g=B_0[mA+\iota((b-1)A+D-\delta)]+N'\delta-D(J-J')
 -n[R(q_g;\widehat C)-R(q_g-g;\widehat {C'})]>0.          \tag{2}
$$
Indeed multiplication by $f$ accounts for exactly the multiples
in $C$, by additivity. Under full evaluation rank on the quotient
the complementary determinant has degree at most $D(J-J')-N'\delta$
by primitivity and leading weighted multiplication. Locally the
reduced image at order $q_g-g$ injects by multiplication into the
enlarged one at order $q_g$ when $g=g_x$. It is killed by marked
evaluations. For $v$ marked rows the minor therefore gains at least
$v q_g$ minus the indicated rank difference in site order. Summing,
with $\eta=A-D$ for the contact excess, contradicts the degree bound
by (2). Subtracting just a lower bound for $z$ here could overstate
the subspace of multiples. Either comparison allows deletion of one
factor on which the auxiliary is proper. Recompute on the remainder.

## Certificate data

All corner conventions below follow (1), with omitted $a_0=1$ and
$\eta=A-D$. Use the following uniform rows. The last column is the
smallest floor of the margin divided by $mN$, including the uncharged
surplus.

| Role | $m$ | $W$ | $H$ | $L$ | $V$ | $U$ | Floor |
|---|---:|---:|---:|---:|---:|---:|---:|
| Primary | 76 | 88 | 5580 | 20 | 242 | 41 | 10066 |
| Early | 141 | 164 | 9400 | 38 | 449 | 77 | 52196 |
| Middle height | 5000 | 5750 | 410000 | 1330 | 15928 | 2702 | 100639 |
| Middle degree and index | 5000 | 5800 | 1000000 | 1460 | 15928 | 2842 | 21348 |
| Peel | 12000 | 13800 | 50000000 | 3381 | 38227 | 6762 | 2143 |
| Peel9 | 12000 | 13800 | 50000000 | 3381 | 38227 | 6486 | 15459 |
| Short | 6000 | 7300 | 190000 | 1670 | 19113 | 3431 | 18322 |

The primary surplus is $16055880635532790$. Removing the interval cap from this primary alone makes the surplus
$-731814779124382410$. The previous primary tolerated only 934 fewer agreements
at the old parameters, as measured by the floor of $\Sigma/(mN)$.

For (2) keep the ranges and the $m,W,L,V,H,b$ of
[mca-sixteenth-minor.md §2](mca-sixteenth-minor.md#2-signed-comparison-data)
with the **single** exception $V=172500$ in I at $z=4$.
In particular keep $Q=1378416046$ and $R_*=952945854$.
Use the old N with no interval restriction, implemented by $U=W$
on both spaces (no subtraction from this redundant cap) since $j+2\ell$ is at most the index. Keep the original
slopes at index seven, with $U=\lfloor47W/100\rfloor$ in L1–L3
and $U=\lfloor45W/100\rfloor$ in T and the row named U.
Here are all the index-eight choices. The floors use the denominator
$B_0(m+(b-1)\iota)$.

| Row | $U$ at 4 | $\iota$ at 4 | Floor at 4 | $U$ at 5 | $\iota$ at 5 | Floor at 5 |
|---|---:|---:|---:|---:|---:|---:|
| I | 23500 | 1965 | 4378 | 23500 | 1850 | 179933 |
| II | 23500 | 1910 | 98252 | 23500 | 1885 | 222462 |
| III | 23265 | 1825 | 55450 | 23265 | 1800 | 79456 |
| IV | 24058 | 1870 | 14248 | 24581 | 1845 | 57002 |
| IVb | 24581 | 1795 | 3937 | 24581 | 1770 | 161833 |
| V | 24581 | 1795 | 12452 | 24581 | 1770 | 39349 |
| VI | 25438 | 1840 | 20016 | 25991 | 1800 | 137721 |
| VII | 25991 | 1760 | 8830 | 25991 | 1720 | 155703 |

The corresponding floors for N, L1, L2, L3, T and U are
$60265,23652,154845,255317,52145,41154$. At fixed $d,g$ the
unnormalized margin is separately affine in $h,\delta$, since
$H-h_{\max}\ge\max(V,m+b\iota+W)$ leaves every relevant scalar
multiplicity affine. Both endpoints of each variable suffice,
using $\max(dD,\delta_{\rm lo})$ at the lower end. The verifier uses
every integer $d$ and every $0\le g\le b+\lceil m/\iota\rceil$
(1,392 indices summed over the 22 rows with cases separated).
Above this both ranks are zero.

A failed shortcut illustrates why testing only the extreme jet degrees
is risky. At $A=213800000$, VII with $z=4,U=25991,\iota=1745$
gives $F_7=-42951161773842574788545883992194$ at
$h=3,d=17,\delta=17D$. This is a failure of a comparison in the
enlarged box, with no claim that the corner is realized.

## Coverage and the label count

Use [higher variation](mca-higher-variation.md) (1) with $(5580,242,90)$
for the initial exceptional bill. The primary caps imply the same
containing embedding used there, with $7\cdot5580<k$.
For regular factors the successive entry triples are
$g_0=(5580,242,88),g_1=(2200,85,22),g_2=(1350,42,10)$.

* Early uses $(2201,1,3,4),(86,86,3,86),(8,8,23,8)$.
  Middle uses $(1351,1,3,4)$ for height, then
  $(43,43,3,43),(4,4,11,4)$ for degree and index. Repeated deletion
  gives the indicated bounds since $h\ge d\ge\lceil w/3\rceil$ and
  $\delta\ge dD$. Charge Middle using the larger auxiliary triple.
* Peel once for index ten, or index eight or nine with $a\ge2$.
  At ten use $(4,4,10,4,2)$ if $a\ge2$. Otherwise use $(4,4,10,8)$
  from $8D$ and $(4,4,10,4,1,\lfloor4D/3\rfloor)$ below.
  At nine below $8D$ use $(3,3,9,4,2,\lfloor4D/3\rfloor)$.
  Both reduced excess tests apply to singletons since each regular
  factor costs at least $4D+3$. The single-factor bound of
  [adaptive contact](mca-adaptive-contact.md) §3 is at most
  $\lfloor4D/3\rfloor$ there. At nine from $8D$ use
  $(3,3,9,8,3)$ for $a=3$. For $a=2$ use signed N below $12D$,
  then Peel9 at $(3,3,9,12,2)$. At eight use I–VII including IVb
  below $19D$, then $(3,3,8,19,2)$. These tests allow a product.
* Removal lowers $w$ by at least three. If skipped at $w>7$ then
  $a=1$ gives a singleton. A remaining pair has indices $(3,3)$ or
  $(3,4)$, charged twice the largest direct price at three or four.
* For a singleton add the Peel corners
  $(3,3,7,24,2),(3,3,9,15),(3,3,8,22),(3,3,7,27),(2,2,6,28,2)$.
  Short uses $(585,3,8,4),(540,3,8,21),(620,3,7,4),(650,2,6,4)$
  and $(550,2,6,20,2)$. At seven with $a=2$ add L1–L3, T and U.
  This leaves at most the following direct boxes.

| $(w,a)$ | Degree $d$ | Maximal height |
|---|---|---|
| $(3,1),(4,1),(5,1)$ | through 42 | 1350 |
| $(6,1)$ | through 42 | 649 |
| $(6,2)$ | through 19, then 20–27 | 649, 549 |
| $(7,1)$ | through 26 | 619 |
| $(7,2)$ | through 20, then 21–23 | 452, 359 |
| $(8,1)$ | through 20, then 21 | 584, 539 |
| $(9,1)$ | through 14 | 584 |

Price each removal as in [sixteenth minor](mca-sixteenth-minor.md)
§4, using the containing three-cap body. That is, with upper summed
triple $g=(x,y,r)$ and auxiliary triple $u=(H,V,W)$ use
$\lceil 4k^3 D_gD_uP_5(x,y,r+2)/20\rceil$ with $P_5$ from
[signed minor](mca-signed-minor.md) §3. Each actual auxiliary is
in this body even with the extra cap. For signed rows use
$g=(h_{\max},\max(d_{\max},w+3),w)$. The code checks the three unit
directions before enlarging the actual first direction. Use the same
direct prices as in sixteenth minor, evaluated at the actual shape.

The ordinary prefix includes exceptions, Early, Middle and the largest
possible Peel bill (uniform or signed at eight or nine). Allow that
bill even if Peel was skipped. A final uniform singleton cut uses $g_2$,
and the largest final signed charge is
$114646070595369019777629523783188480000$ for T.
Only for a direct survivor at $(d,w,a)=(20,7,2)$ with $430\le h\le452$,
reserve $(430,20,7)$. Subtract this triple from $g_0,g_1,g_2$ in
the prefix charges for the three rounds, including their base
embeddings. Indeed it was present at entry throughout, and the individual
factor argument of [quarter minor](mca-quarter-minor.md) §3 applies to
the removed factors. Keep the original auxiliary directions and
exceptional cost. Any Peel before that survivor must have entered at
index ten with $a\ge2$, so only the uniform charge occurs then.

| Reservation | Prefix | Largest final charge | Spare labels |
|---|---:|---:|---:|
| None | 14437085670339939229469564987449409171 | 138737934405259138994658198381732061172 | 920167546359578204694391157720054142 |
| $(430,20,7)$ | 8130434021962214376772125271351249518 | 145825844843432689985272877088768199263 | 138908756563752066777152166782075704 |

The maxima occur at $(h,d,w,a)=(584,20,8,1)$ and $(452,20,7,2)$.
The larger total is $153956278865394904362045002360119448781$,
below $\lfloor P_{\rm BLS}/2^{128}\rfloor=
154095187621958656428822154526901524485$. This bounds all bad labels.
Scalar projection and monotonicity now give the result.

## Exact arithmetic and independent checks

Run the [main verifier](../../../scripts/probes/probe_mca_sixteenth_interval.py) and the
[independent sums and controls](../../../scripts/probes/probe_mca_sixteenth_interval_checks.py)
from the checkout root with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B scripts/probes/probe_mca_sixteenth_interval.py
python3 -B scripts/probes/probe_mca_sixteenth_interval_checks.py
~~~

The first script reuses the interval lattice counts and earlier pricing routines.
It uses integer and rational arithmetic and the perturbation from
[Brion bands](brion-bands.md). In the global count a monomial of degree
$t\le V$ contributes $M-2t$ copies at $M=2V+1,2V+2$. Their difference
gives $N$ and the first sum is $(2V+1)N-2J$. Locally it counts an extra
positive coordinate up to $q-s$ and subtracts those also at most the
interval gain. The coverage loop unions the applicable degree intervals
at each of 801,151 shapes through index ten, from
$\max(dD,4D+3)$ up to $P_{\rm BLS}$, larger than the primary cutoff.
It excludes Short when a product might require Peel. The direct
alternative is charged whenever the union has a gap.

For the many strip populations in (1) the following independent
description explains the fast sum. Replace $V$ by $\min(H,V)$.
For fixed $\ell\le\min(L,V,\lfloor U/2\rfloor,\lfloor W/3\rfloor)$
write
$$
 q=1+\min(V-\ell,\lfloor(W-3\ell)/2\rfloor,U-2\ell),\qquad
 b=\max(0,W-V-2\ell+1).
$$
Set $f(v)=\sum_{t=v}^V(t-v+1)(H+1-t)$ and
$F(v)=\sum_{u=v}^V f(u)=(H+1-V)\binom{V-v+3}3+\binom{V-v+3}4$,
zero for $v>V$. For $0\le j<q$ the unbounded first exponent
contributes $f(j+\ell)$ and the forbidden tail starts at
$i=W-2j-3\ell+1$, costing $f(W+1-j-2\ell)$. The latter applies
from $j=b$. The layer hence contributes
$$
 F(\ell)-F(\ell+q)-
 {\bf1}_{q>b}\big[F(W+2-2\ell-q)-F(W+2-2\ell-b)\big].
$$
On each parity of $\ell$ split at crossings of the affine limits
in $q,b$. The result has degree at most four on each piece, including
a possible zero at $V+1$, so finite differences sum it exactly.

The second script instead fixes $r=j+2\ell$. Then
$\max(0,2r-W,r-V)\le\ell\le\min(L,\lfloor r/2\rfloor)$,
the first term is $f(r-\ell)$ and the forbidden tail is $f(W-r+1)$
independent of $\ell$. Inserting the extra factor $t$ gives the
degree moment. The parity pieces now have degree at most five.
This checks 19,986 distinct strip populations and 460 distinct source
populations and moments. It also checks 250 small populations and
moments by direct summation and 50 small local ranks against the
explicit gain. This script also verifies the two failed comparisons
above, including both extreme jet degrees in the failed VII trial.
The checks validate the numerical inequalities. The interval Taylor
theorem and the geometric estimates remain written inputs, and there
is no matching bad family at this error count.
