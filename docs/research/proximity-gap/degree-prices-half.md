# Contact prices by degree at half rate

For every prime $p\ge P_{\rm BLS}$, every injective grid of size
$n=2^{30}$, every positive interleaving width and every received word,
at dimension $k=2^{29}$ at most $\lfloor p/2^{128}\rfloor$ messages
have **723,173,039 agreements** or more. Thus **350,568,785 errors**
are safe and first failure is at least **350,568,786**. This gains
24,950 errors over [pricing degree ten](priced-half.md). The proof
is written with [exact arithmetic checks](../../../scripts/probes/fourth_order_lists/degree_prices_half.py).
The exact first failure remains open.

## Contact prices

Use the [half-rate setup](stronger-linear-half.md#parameters-and-common-comparison)
including scalar packing, with
$$
 A=723173039,\quad D=k-1,\quad \gamma=A-D+4=186302132,\quad
 \eta_F=132701345.
$$
Write $G$ for the current primitive squarefree product, $d,w,q,\mu$
for its total jet degree, derivative weight, last degree and grade
(the maximum of $3t+2x$ at total degree $t$ and positive-slot degree
$x$). The discounted degree $\Delta$ uses weights $1,D,D-1,\ldots,D-4$.
At a fixed deletion all words share these parameters. We may choose
the price from them, even when a product splits.

Here is the [joint comparison](simultaneous-half.md#the-combined-inequality)
used in this schedule. Take bounds $d_-\le d\le d_+$,
$\mu_-\le\mu\le\mu_+$, with $w,q$ exact. Put
$$
 e=\Delta+w-d_-D,\qquad H(e)=d_-D-w+\gamma+e.
$$
By the separant, forward orders $g_a$ sum to at most $H(e)$ on
any $A$ hits of a regular solution. For $(w,q)=(9,2)$ after the
[second derivative exclusions](shared-contact.md#exceptional-trajectories-of-c),
the same sum plus $D-4$ is at most $H(e)+\sum_{\rm hits} u_a$,
where $u_a=\mathbf1_{g_a\ge10}$. For price $b$ and bonus
$0\le r\le b$ (zero outside this quadratic case), use
$$
 m_{ja}=(I+r u_a-(b+j)g_a)_+,\qquad
 L_j(e)=IA+r(D-4)-(b+j)H(e).
$$
The two inequalities with multipliers $b+j-r,r$ give a total
order at least $L_j(e)$ on each chosen set. Since
$m_{j+1,a}=(m_{ja}-g_a)_+$, multiplication by $G$ injects the next
local image in the preceding one.

For $e\in[u,v_e]$ apply the [signed inequality](stopped-quotient.md#the-signed-inequality)
through $J$ steps, with $Z,P,U$ the initial jet count, total degree
sum and weight sum. On the support $(m,W,v,c,C)$, the four caps
after $m$ bound weight, total degree, last exponent and grade.
Use the [width loss](stopped-half.md#shared-parameters-and-width-count)
$\mathcal L_J$ with lower reductions $(w,d_-,q,\mu_-)$, cutoff
$L_0(u)$, allowance $\gamma$ and extra slope $\sigma$ with
$D\sigma\le u+\gamma$. The same lower reductions at step $J$
give an upper bound
$$
 F(e)=\sum_{\text{remaining jets}}(L_J(e)+W-Jw-Dt)_+
$$
on the terminal global dimension. For the terminal **local** rank
$R_J(g)$ use the smaller support with reductions $(w,d_+,q,\mu_+)$,
at order $m_{Ja}$ for $g_a=g$. This gives a lower bound by inclusion
and [triangular equality](triangular-contact.md#formula) for the
enlarged coefficient spaces. Use the original support for $R_0(g)$
at order $m_{0a}$. The strict test is
$$
 \min_{e\in\{u,v_e\}}
 \big(L_0(e)Z-DP+U-\mathcal L_J-F(e)\big)
 +n\min_{0\le g\le d_++w}\big(R_J(g)-R_0(g)\big)>0.
$$
The first minimum suffices by convexity of $F$, and the second
uses [primitivity](top-jet-contact.md#two-applications-and-the-formal-boundary)
even at missed sites. The two ranks use the same contact.
This yields an auxiliary vanishing on the regular targets but
not divisible by the entire product. Delete the factors on which
it cuts properly and restart. A split product needs just one such
factor. Ordinary tests use the full chain with constant initial
order $m$, no price or bonus, and the indicated lower reductions.

## Last degree one

For $q=1$ the product is irreducible since every factor involves
the last slot. As before, use Middle at $(40,4,1,120)$ if $d\ge40$.
For $d\le39$ and $w\le11$ use the following supports, all within
the original Linear caps on total degree and derivative weight.

| Support | $(m,W,v,c,C)$ |
|---|---|
| $L$ | (5120000,3748800,6897440,695200,24155200) |
| $R$ | (5038710,3748800,6787142,655032,23782711) |
| $R_5$ | (5036819,3748800,6777809,662649,23723253) |
| $R_7$ | (5096320,3748800,6860368,687466,24043482) |
| $T$ | (5120000,3732795,6897106,697711,24188730) |
| $U_L$ | (5120000,3714000,6897106,696800,24188730) |
| $V$ | (5120000,3660000,6897106,680000,24250000) |

All stopped linear tests use $J=125000$, $r=0$, exact degree $d$
and $\sigma=\lfloor6(u+\gamma)/D\rfloor/6$. The table gives
$I$ directly, replacing $m$ as the starting order at contact zero.
For ordinary tests use the same slope convention with $u$ the
lower excess, and grade $3d$ unless specified. Excess endpoints
in the tables are in millions.

At each tabulated weight first cover all degrees **above** the largest
listed degree by an ordinary comparison at the next degree and
zero excess. Then process the listed degrees in decreasing order.
Use the ordinary test on the tail beginning at the final upper
endpoint for each degree. This makes the degree exact in each
stopped test even when the upper endpoint exceeds $D$.

At weights eight and nine use $L$ and $T$ respectively for the
ordinary comparisons. In each stopped row check every exact grade
from $3d$ through $3d+2w$, since $x\le w$. These are 275 checks.

| $w$ | $d$ | Excess | Support | $b$ | $I$ |
|---:|---:|---:|---|---:|---:|
| 8 | 16 | 1000–1500 | $L$ | 28000 | 5512000 |
| 8 | 17 | 0–200 | $R$ | 29500 | 5414835 |
| 8 | 17 | 200–600 | $L$ | 29000 | 5489750 |
| 8 | 17 | 600–1000 | $L$ | 28000 | 5512000 |
| 8 | 18 | 0–500 | $L$ | 27500 | 5505000 |
| 9 | 10 | 0–500 | $V$ | 30500 | 5386875 |
| 9 | 10 | 500–1000 | $V$ | 29500 | 5385500 |
| 9 | 10 | 1000–1500 | $V$ | 28500 | 5390750 |
| 9 | 10 | 1500–2000 | $V$ | 27500 | 5395000 |
| 9 | 11 | 0–500 | $V$ | 29500 | 5400250 |
| 9 | 11 | 500–1000 | $V$ | 28500 | 5397875 |
| 9 | 11 | 1000–1500 | $V$ | 27500 | 5401875 |
| 9 | 12 | 0–500 | $V$ | 28500 | 5412125 |
| 9 | 12 | 500–1000 | $V$ | 27500 | 5415625 |
| 9 | 13 | 0–500 | $V$ | 27000 | 5383250 |

In table order the minimum floors over both endpoints and all grades,
normalized by the original support's $mZ$, are
$$
 31404, 1498, 2424, 62805, 30180,\quad
 26018, 10673, 27230, 13442,\quad
 14311, 26405, 16530, 30051, 18591, 28006 .
$$
The individual stopped lines in the verifier use $IZ$ instead.
Among these 275 checks the smallest margin relative to $mZ$ occurs at degree seventeen,
grade 59 and contact 13 in the first interval.

For the remaining weights the ordinary support is in the last
column. The ordinary test above the largest degree uses the
support of that largest degree. For stopped tests use $L$ through
weight seven and $U_L$ at weight ten.

| $w$ | $d$ | Grade bands | Excess | $b$ | $I$ | Ordinary |
|---:|---:|---|---|---:|---:|---|
| 4 | 29 | 87–95 | 0–500 | 24500 | 5659000 | $R$ |
| 5 | 27 | 81–91 | 0–500 | 25000 | 5626250 | $R_5$ |
| 6 | 24 | 72–84 | 0–800 | 26000 | 5588000 | $L$ |
| 7 | 22 | 66–73, 74–80 | 0–500 | 26500 | 5570500 | $R_7$ |
| 7 | 21 | 63–70, 71–77 | 0–800 | 27000 | 5552000 | $L$ |
| 10 | 4 | 15–20 | 1070–1700 | 30000 | 5270000 | $U_L$ |
| 10 | 5 | 15–25 | 535–1200 | 30000 | 5270000 | $U_L$ |
| 10 | 6 | 18–30 | 0–700 | 30000 | 5270000 | $U_L$ |

At weight eleven $w\le3d+1$ forces $d\ge4$, so use $U_L$
at $(4,11,1,15)$. Both weights ten and eleven require at least
three positive slots in some term, justifying grade 15 also
on the degree-four tail. At weight ten, $d=4,5$ below the listed
intervals, [the leading coefficient](height-half.md#leading-coefficient-height)
has $0\le j\le d-3$. Since $A\le2D$, the hit sum is at most
$$
 A(d-3-j)+2jD+2e\le2D(d-3)+2e\le dD-11+e\le\Delta
$$
for $e\le(6-d)D-11$. Both starting endpoints are within this
range, so Light with allowance four covers the gap.

## Degree sixteen at weight eight

Here $q=1$ and $e=\Delta+8-16D$. The first table starts at
$e=10^9$ on purpose. Below that threshold apply the
[retained factor argument](deep-cubic-half.md), replacing
its gap, second moment and upper excess by
$$
 U=8700000,\qquad Q=45410/100000,\qquad E=10^9 .
$$
Thus a tight word has some $A$ hits with sum at least
$\Delta+\gamma-U$. On discarding at most 13 coefficient roots,
every hit distribution on the chosen tight words satisfies
$\sum_a p_a^2>Qn$. Indeed the same 233 partition duals with these
parameters give minimum contradiction floor 12095090, at length
six with parts $(1,1,2,2,2)$. This includes the
[repeated cubic correction](repeated-cubic-half.md#a-local-constraint-on-the-cubic)
in the separate $(3,3,3)$ case.

Use a quarter of $L$ on both populations. The ordinary comparison
with allowance $\gamma-U$ for non-tight words gives floor 322.
For tight words use the [weighted comparison](stopped-half.md#shared-parameters-and-width-count)
with variance $Q-(A/n)^2$, giving floor 9604. The linear factor
is irreducible, so these separate auxiliaries both cut it properly.
Use Light on words with no hit sum exceeding $\Delta+4$.
For high contact the sum of the two quarter-support charges and
13 exclusions is below the single $L$ charge. Above the threshold
only one of the stopped or ordinary tests is needed since $e$ and
$\mu$ are properties of the factor. Thus a single high-contact
charge $601901635468271523908032247173255026$ covers the alternatives.

## Middle

Keep Middle $(64000,46080,86272,6528,302080)$ and set the contact
gap $u_*=20000000$. At $q=2$ and weights nine through eleven
use allowance $\gamma-u_*$ if every regular target has hit sum
at most $\Delta+\gamma-u_*$ after the indicated exclusions.
Otherwise the [derivative alternative](shared-contact.md#2-a-second-derivative-forces-a-larger-actual-degree)
forces $\Delta\ge D-4+4(A-u_*)$ from the first derivative alone.
This gives the ordinary comparison at $(3,10,2,15)$ for weights
ten and eleven with lower excess $1738950340$ and floor 1399.

At weight nine the second derivative additionally forces
$5(D-4-u_*)$ units of degree, giving
$\Delta+9-3D\ge4323304874$. First treat $d\ge12$ separately,
measuring $e$ from $12D-9$. At $e\ge85000000$ the ordinary
comparison at grade 36 gives floor 1466. Below this $d=12$ since
$85000000<D$. The first row below covers this case.
Now assume $d\le11$ and measure $e$ from $3D-9$. The grade is
at least 15 and at most $3\cdot11+2\cdot9=51$ independently of
the upper excess. This matters since the second interval for
these degrees extends past $9D$.

Use $J=1450$ and $I=64000+9b$ in each row. The last column
gives floors of the endpoint margins divided by $64000Z$.

| $d_-,d_+$ | $\mu_-,\mu_+$ | Excess in millions | $b,r$ | $\sigma$ | Floors |
|---|---|---|---|---|---|
| 12,12 | 36,54 | 0–85 | 395,60 | $1/3$ | 35992, 7504 |
| 3,11 | 15,51 | 4300–4800 | 417,120 | $25/3$ | 306912, 69936 |
| 3,11 | 15,51 | 4800–5050 | 380,20 | $37/4$ | 41695, 599 |
| 3,6 | 15,19 | 5050–5200 | 380,20 | $39/4$ | 116524, 80912 |

For $e\ge5050000000$ and grade at least 20 use the ordinary
comparison with slope $39/4$, floor 906. Below grade 20,
$3d\le19$ gives $d\le6$, justifying the last terminal support.
From $5200000000$ on, the ordinary comparison at grade 15 with
slope 10 gives floor 7855. These tests apply to the entire regular
population of the fixed product, including the split case. In particular
one does not choose different prices for the words on different factors.

## Population and replay

The [primary comparison](stronger-linear-half.md#parameters-and-common-comparison)
with support $(2480,1843,3317,401,11681)$ and multiplicity 33 has
strict cutoff $1787507468624>D\cdot3317$ and two-equation surplus
$11352883268722764116460$. Begin with product caps $(100,55)$.
Use the [deletion order](half-cuts.md#which-factors-are-removed),
restarting after each deletion.

* At weight at least twelve use Light $(1100,796,1483,150,5193)$
  for $(3,12,2,15)$ if $q\ge2$, and $(4,12,1,12)$ if $q=1$.
  Weight twelve requires at least three positive factors and with
  $q=1$ requires total degree at least four. Low-contact tests
  with allowance four use the original Light with $c=116$.
* Below twelve the last degree is at most two. At $(w,q)=(8,2)$
  keep the [ordinate degree split](split-covariance-half.md).
  Apply the frequency bound $\eta_F$ with Middle at ordinate degree
  at most nine in the quadratic coefficient. Otherwise Adaptive
  covers degree at least 17. Up to degree 16 use the separate
  split-pair charge or the irreducible covariance comparisons,
  checked at this $A$ including all 369 local states. The maximum
  split charge at degrees 15 and 1 fits the single weight-four
  allowance. The preceding sections cover the other last-degree-two
  tests and the last-degree-one comparisons above the isolated caps.
* Apply the [aggregate accounting](stronger-linear-half.md#population-and-verification).
  Light on $(100,55)$ includes terminal low-contact tests, applied
  on distinct factors. The exception reserve is $56n^2$. Middle
  on $(100,11)$ and Linear on $(39,11)$ are needed only through
  terminal weight seven because each deletion consumes at least
  four weight units. Adaptive starts at eight and is charged twice
  only in the smallest branch. All alternate supports stay within
  the corresponding total and weight caps. Exact grades and prices
  select a single comparison per product and do not multiply the
  population charge.

For clarity, outside the initial singular charge the remaining
isolated linear cases have degrees at most $28,26,23,20,15,9,3$
at weights four through ten respectively, together with the separate
degree-sixteen high-contact estimate at weight eight. These use the
[isolated bounds](stronger-linear-half.md#population-and-verification)
on the individual factor. The total-degree and weight caps for
outside solutions remain $(3317,1843)$ with compressed pair
$(201,111)$. In the unused degree-ten alternative these become
$(2987,1546)$ and $(181,93)$ after removing the common powers.

The ordinary and residual cofactor sweeps have 4772 and 3968 checks.
Degree ten at weight nine is already cut by the new schedule, so
including the old conditional ceiling as an additional entry in the
maximum is conservative.

| Population | Ceiling |
|---|---:|
| Empty, through weight four or split quadratic | 34786512801768510034714037051192343952 |
| Weights five through seven | 152081782697758687942896665571705171760 |
| Other weight at least eight | 151054223089283885797553764794465917194 |
| Former retained degree ten at weight nine | 153456711162158210952741466167454859144 |

The maximum leaves $638476459800445476080688359446665341$ below
the minimum budget. At $(3,12,2,15)$ with slope $1/3$ the signed
Light margin is $172343527709397$ at $A$ and $-706640919168261$
at $A-1$. This adjacent failure concerns only this schedule.

Run from the repository root with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/degree_prices_half.py

The verifier evaluates all intervals directly at $A$. For the
linear tests it caches the clipping coefficients and residue data
of the [cone count](brion-bands.md) across right sides with identical
normals. It resolves zero slack by the same lexicographic perturbation
and clears the common denominator before summing the shifted sixth
coefficients. It compares an entire terminal rank calculation with the
uncached version at degree seventeen, grade 59, contact 13. The
counter and agreement-dependent parameters are restored after use.
