# A Hermite primary and larger auxiliary supports at half rate

For $n=2^{30}$, $k=2^{29}$, every injective grid over a prime
field $p\ge P_{\rm BLS}$ and every positive interleaving width,
at most $\lfloor p/2^{128}\rfloor$ messages agree with any fixed
received word on at least **723,170,000** sites. Therefore
**350,571,824 errors** are safe and the first failure is at least
**350,571,825**. This gains 3,039 errors over
[degree-dependent contact prices](degree-prices-half.md).
The proof is written with exact computational checks. The first
failure itself and an end-to-end Lean proof remain open.

## Increasing primary multiplicity

Pack all rows in an indeterminate as in
[the scalar reduction](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
Write $A=723170000$, $D=k-1$, $\gamma=A-D+4=186299093$. For the
list of all qualifying messages mark $A$ joint hits per word.
The empty case is immediate. We can choose equations depending on
this list because the assertion bounds the whole population for
each given centre.

Use the [half-rate supports](stronger-linear-half.md#parameters-and-common-comparison)
with $t$ total jet degree, $x$ positive-slot degree, and caps
$(W,v,c,C)$ on derivative weight, $t$, last degree and $3t+2x$.
Here $m$ is the reference local order. The larger Light and Middle
supports are paid for below.

| Support | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2480 | 1843 | 3317 | 401 | 11681 |
| Light | 2200 | 1592 | 2966 | 300 | 10386 |
| Low contact | 1100 | 796 | 1483 | 116 | 5193 |
| Middle | 256000 | 184320 | 345088 | 26112 | 1208320 |
| Adaptive | 384000 | 276864 | 517632 | 36864 | 1812096 |
| Linear | 5120000 | 3748800 | 6897440 | 695200 | 24155200 |

Apply [Hermite trajectory rank](hermite-trajectory-rank.md) to the
primary down-set with $\ell=40$. Let $Z,P,U$ be the monomial count
and the sums of total degrees and derivative weights, $R$ the enlarged
[triangular rank](triangular-contact.md#formula) and $C_0=DP-U+nR$.
The comparison gives
$$
 Z=50822371600969,\quad R=33503177175446160,\quad
 L=mA-\tfrac56(40-1)\gamma=3574813758955/2,
$$
$$
 (Z-1)L-C_0=6240778046916101803959,\qquad
 Z-\lfloor C_0/L\rfloor=3491526256.
$$
In particular take two independent equations over the rational
function field, with polynomial coefficients, discounted degrees
$\Delta_*<L_0=1+\lfloor C_0/(Z-1)\rfloor=1787284083594$ and
multiplicity at least 40 on every listed jet. Here $\Delta_*$
uses weights $1,D,D-1,\ldots,D-4$ on $X,Y_0,\ldots,Y_4$.
Their ordinary cutoff can be bounded by $L_0+W$. The equations
also have free forward order at least $m$ at all sites.

Form the squarefree product of common irreducible factors involving
$Y_4$ whose minimum exponent is at least 40. Use primitive
representatives and Gauss's lemma. Their product has caps
$(d_0,w_0)=(82,46)$ and its discounted degree times 40 is below
$L_0$. Each individual factor $H$ thus has $\Delta_*(H)+4<p$.
Outside that product dividing by the actual minimum powers preserves
multiplicity 40 and independence. The two reduced equations have
no further common last-slot factor of that multiplicity. Keep the
original primary caps for this outside count.

The [division bound](contact-division.md#how-many-derivatives-survive-division)
would guarantee only 34 via $1+\lfloor(mA-L_0-4v)/\gamma\rfloor$
on regular solutions with contact sum at most $\Delta_*(H)+4$.
We use a separate low-contact auxiliary on solved factors, and
never need the divided equations to retain multiplicity 40 there.

## Light and Middle

Use the [deletion procedure](half-cuts.md#which-factors-are-removed)
with the above supports. Reserve the initial singular locus including
factor intersections. For the current product use $(d,w,q,\mu)$ for
its maxima of total degree, derivative weight, last degree and grade
$3t+2x$. Use $\Delta$ for its discounted degree and $g_a$ for its
forward orders. On regular solutions the separant bounds their sum
on any selected $A$ hits by $\Delta+\gamma$.

In ordinary comparisons use the
[signed width loss](stronger-linear-half.md#parameters-and-common-comparison)
with default extra slope $\lfloor 6(e+\eta)/D\rfloor/6$ at allowance
$\eta$ and lower excess $e$ relative to the tested $dD-w$.
Restart after a successful deletion. A normalized floor uses the
signed surplus after all costs divided by $mZ$ for that support.

* Light removes at $w\ge12$ using $(3,12,2,15)$ for $q\ge2$ and
  $(4,12,1,12)$ otherwise. Weight twelve requires at least three
  positive slots. For $q=1$ use $w\le3d+1$. The floors are
  164851 and 178789. On final factors use the Low contact row
  at $(1,4,1,3)$ with allowance four, floor 2176870.
* Middle at $(40,4,1,120)$ covers $q=1,d\ge40$ with floor 497262.
  For $q=2,w=8$ keep the
  [ordinate-degree split](split-covariance-half.md), using Middle
  at $(2,8,2,6)$ with $\eta_F=132700761$, floor 312858.
  Adaptive is unchanged. Its 369 local states pass and its smallest
  normalized floor is 79 at $(17,8,2,51)$.
* At $q=2$ and weights nine through eleven take gap $u=20000000$
  in the [derivative alternatives](shared-contact.md#2-a-second-derivative-forces-a-larger-actual-degree).
  Use Middle at $(3,10,2,15)$ for weights ten and eleven with
  allowance $\gamma-u$. If it does not apply, the separant forces
  $\Delta\ge D-4+4(A-u)$, so use excess at least 1738938184
  and allowance $\gamma$. The floors are 200286 and 2764.
  For weight nine use $(3,9,2,15)$ with allowance $\gamma-u$,
  floor 6760. Otherwise, reserving the second-derivative exceptions,
  $e=\Delta+9-3D\ge D-4+4(A-u)+5(D-4-u)+9-3D\ge4300000000$.

In this last case first test $d\ge12$ with $(12,9,2,36)$.
At excess $\Delta+9-12D\ge85000000$ the ordinary floor is 2815.
Below that threshold $d=12$ since $85000000<D$. Use the first
row below. Now only $d\le11$ needs testing. Relative to $3D-9$,
at $e\ge5050000000$ use the ordinary comparison at grade 15 with
extra slope $39/4$, floor 1002. This covers the whole upper interval
without any grade split.

For the three remaining intervals use the
[joint comparison](simultaneous-half.md#the-combined-inequality)
with $J=5800$, $M=m+9b$ and orders
$(M-(b+j)g_a+r\,\mathbf1_{g_a\ge10})_+$ at step $j$.
Use the stated lower and upper degrees and grades. The upper grades
follow from $x\le9$, and the lower grade 15 follows from the weight.
Excess is measured from the lower degree, in millions.

| Degree | Grade | Excess | $b$ | $r$ | Extra slope | Endpoint floors |
|---|---|---|---:|---:|---:|---|
| 12 | 36–54 | 0–85 | 1580 | 240 | $1/3$ | 37666, 9093 |
| 3–11 | 15–51 | 4300–4800 | 1668 | 480 | $25/3$ | 309127, 71636 |
| 3–11 | 15–51 | 4800–5050 | 1520 | 80 | $37/4$ | 43396, 2053 |

## Last degree one

After Middle we may assume $d\le39$. For weights four through six
keep all these degrees. At weights seven, ten and eleven apply the
ordinary Linear comparison at $(24,7,1,72)$, $(7,10,1,21)$ and
$(6,11,1,18)$, respectively. The floors are 110929, 4936 and
199722. This leaves the following caps for the final estimates.

| Weight | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Degree | 39 | 39 | 39 | 23 | 16 | 9 | 6 | 5 |

For weights eight and nine repeat all 275 exact-grade comparisons
from [the degree-dependent schedule](degree-prices-half.md#last-degree-one).
Use the same supports, prices, intercepts and intervals. Process
degrees in descending order so the exact degree is available even
on intervals wider than $D$. The only changes to $J=125000$ are
at weight eight and degree seventeen.

* For excess from zero through 200 million use $J=125500$ at
  grades 51 through 59.
* For excess from 200 through 600 million use $J=124500$ at
  grades 65 through 67.

The smallest of the 275 stopped floors, dividing by the original
$mZ$ before changing the intercept, is 416 at degree seventeen,
grade 60, in the first interval. As in the
[signed comparison](degree-prices-half.md#contact-prices), the
terminal local rank uses triangular equality on the full local
coefficient space. Neither the Hermite kernel dimension nor the
rank restricted to the actual list is subtracted there.

Use the same ordinary tests above the final interval per degree and
at degrees at least 19 and 14 respectively. The smallest ordinary
floor is 886 at degree ten, weight nine, excess at least 2000 million.
Every auxiliary here fits the Linear degree and weight caps.

At degree sixteen and weight eight below 1000 million excess use
[the retained factor test](degree-prices-half.md#degree-sixteen-at-weight-eight)
with gap **10000000** and second moment $4541/10000$.
All 233 duals pass with minimum floor 10800968. The ordinary and
weighted tests on the quarter-sized Linear support give floors
16862 and 7663. Their two high-contact costs plus 13 exceptions
fit the single full Linear high-contact bound. The Low contact
support is charged separately.

## Population

Use the [threefold and deletion charges](half-cuts.md#charges)
$C_3(s,t)$ and $J_T(s,t)=4(k+80)^3\Phi(s,t+1;s,t;v_T,W_T)$
for auxiliary $T$. Put $B=kn/A$, $K_2=1+2B+4B^2$. The common
charge is
$$
 C_3(82,46)+47n^2+J_{\rm Light}(82,46)
 +V_4(3317,1843)K_2+C_3(165,92)+J_{\rm Middle}(82,11).
$$
The first term covers the original singular locus, and the reserve
covers frequency and second-derivative exceptions, at most one set
per deletion with each deleted factor spending at least four weight.
Light dominates the Low contact caps and these cuts use distinct
factors of the initial product. The outside terms use the
[primary cylinder](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product)
with $(\lfloor2v/40\rfloor,\lfloor2W/40\rfloor)=(165,92)$.
The 4920 cofactor checks there concern the reduced family off the
initial product. All Middle deletions begin at weight at most eleven.

For the remaining costs distinguish the following possibilities.

* If Adaptive is used, a deletion leaves weight at most four,
  or the two cuts on the same irreducible product finish it.
  A split retained quadratic has the
  [two weight-four charges](split-covariance-half.md#setup-and-first-comparisons)
  within the single weight-four allowance. If Linear deletes a
  factor, that factor was the entire remaining product since $q=1$.
  Thus for these cases and the empty or weight-four case add
  $2J_{\rm Adaptive}(82,8)$ and the larger of
  $J_{\rm Linear}(39,11)$ and the maximum single weight-four charge.
  The resulting ceiling is **32233720834439352535367628156062481755**.
* Otherwise there is a final linear factor. At weights eight and
  nine keep the [previous isolated estimates](stronger-linear-half.md#population-and-verification)
  through degrees 16 and 9 with the degree-sixteen charge above.
  At the other weights take the [ordinary isolated bound](saturated-contact.md#4-the-cost-of-isolated-solutions-at-order-four)
  $\Phi_4(\max(1,d-1),w-3;(d,w))(k+4)^4$ for every degree in
  the table. Above the Low contact threshold the four Taylor
  gradients are independent. The new ordinary cells cost at most
  $(15592/9)(k+4)^4$ at $(23,7)$. The overall maximum is still
  at $(15,8)$, giving **151517329014183891142308547911860014902**
  including the common charge.

These alternatives are exhaustive because a last-degree-one
product has a single irreducible factor. Each Linear deletion
comparison above uses just one support for its fixed parameters.
The degree-sixteen split by populations is included in the second
case with its own two-cut estimate. Earlier Light and Middle costs
are included in both cases.

This leaves 2577858607774765286513606615041509583 below the minimum
budget. The geometric and characteristic hypotheses of the
[primary decomposition](isolated-half.md#inputs-and-primary-interpolation)
hold with power parameter 47 and $40^3\le54(40-3)^2$. The Hermite
comparison replaces the old interpolation test, including its
full-penalty cutoff condition. In particular
$Dv<L_0$, $0<A-D<n/4$ and the relevant power and derivative indices
are below the characteristic. For [differential cuts](differential-cuts.md#the-count)
we have $6A\ge n$, $10(A-k)\ge n$, and the starting caps including
the doubled primary caps are at most $6897440<k-2600$. The selected
threefold degrees with cut multipliers fit the displayed charges
below $p$. The final isolated counts use the separate four-section
argument.

Run the [integer and rational verifier](../../../scripts/probes/fourth_order_lists/hermite_half.py)
with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/hermite_half.py
