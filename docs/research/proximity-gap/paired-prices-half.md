# A larger primary family and two signed schedules at half rate

Let $n=2^{30}$, $k=2^{29}$. For every prime field with
$p\ge P_{\rm BLS}$, every injective grid, every positive interleaving
width and every received word, at most $\lfloor p/2^{128}\rfloor$
messages have at least **723,075,000 agreements**. Thus
**350,666,824 errors** are safe and the first failure is at least
**350,666,825**, gaining 33,067 over [the preceding bound](repriced-half.md).
This is a written proof with an [exact verifier](../../../scripts/probes/fourth_order_lists/paired_prices_half.py).
The exact crossing and a full Lean proof remain open.

## Bounding the product before choosing the pair

Let $D=k-1$, $A=723075000$ and $\gamma=A-D+4=186204093$.
Use [scalar packing](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
over the field $F$ of rational functions in a packing indeterminate.
Packing preserves distinct messages and joint hits. For a nonempty
list mark $A$ hits per word and work over $K=F(X)$ on their jets
through order four. Write $t$ for total jet degree, $x$ for degree
in slots one through four, and use slot index as derivative weight.
Use caps $(W,v,c,C)$ on derivative weight, $t$, fourth exponent and
grade $3t+2x$, respectively. Discounted degree assigns weights one
to $X$ and $D-i$ to $Y_i$.

For the primary choose
$$
 (m,W,v,c,C)=(2539,1879,3399,342,11958),\qquad \ell=40.
$$
Consider the whole $F$-space of equations with this jet support,
free forward contact at least $m$ at every site, order at least
$\ell$ on every listed jet over $K$, and discounted degree below
$$
 L=\left\lfloor mA-\tfrac{65}{2}\gamma\right\rfloor=1829835791977 .
$$
The verifier counts its ambient jet support and enlarged local rank
by both [triangular contact](triangular-contact.md) and
[clipped rank](clipped-rank.md). With $P,U$ summing degrees and
weights the figures are
$$
 \begin{aligned}
 Z&=56018360386781,& R&=37792579331206020,\\
 P&=115337249611128632,& U&=82803474260075166,\\
 C_*&=DP-U+nR=102500687252911402174529066,\\
 (Z-1)L-C_*&=3713590685183166334994 .
 \end{aligned}
$$
The [Hermite rank inequality](hermite-trajectory-rank.md#the-matrix-and-the-local-ranks)
applies to this down-set. It gives rank over $K$ at least
$Z-\lfloor C_*/L\rfloor=2029466635$. The smaller projection cutoff
$1+\lfloor C_* /(Z-1)\rfloor=1829769499593$ exceeds $Dv$. We keep
the full cutoff $L$ for the rank and the subsequent choice of pair.

Let $G$ be the squarefree product of all irreducible factors over
$K$ involving $Y_4$ that occur with exponent at least 40 in every
nonzero member of the family. Use primitive polynomial representatives.
Division by $G^{40}$ is injective on the $K$-span. All jet degree
bounds on the multipliers follow by additivity of the gradings.

* At total degree of $G$ at least 81 the quotient has degree at most
  $3399-40\cdot81=159$. Its ambient dimension $\binom{164}5=929632032$
  contradicts the rank.
* At weight of $G$ at least 44 the degree is at least 11. The quotient
  then has weight at most 119 and total degree at most 2959.
  The four positive-slot exponents have 416695 possibilities, the
  coefficient of $z^{119}$ in
  $(1-z)^{-1}\prod_{i=1}^4(1-z^i)^{-1}$. Allowing 2960 ordinate
  exponents gives at most 1233417200 dimensions, again too few.

Hence the initial product has caps **$(80,43)$**. Choose one nonzero
member and, for each of its finitely many irreducible jet factors,
exclude from the second choice the subspace where its exponent
exceeds the family minimum. Also exclude the subspace of multiples
of the first by scalars in $K$. Each is a proper $F$-linear
subspace, and $F$ is infinite. Thus two independent members realize
the same product, as in [the common-factor argument](hermite-layers.md).
Gauss's lemma gives $40\Delta(G)<L$, so each individual factor
has discounted degree plus four below $p$.

Off this product, dividing by its factors to their actual common
powers preserves independence and the order 40 on the list there.
The reduced pair has no further common last-slot factor to that
power. Apply the [primary cylinder bound](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product)
with the original caps $(3399,1879)$ and compressed caps $(169,93)$.
The 5024 cofactor endpoint checks include repetitions. The smaller
initial-product caps are used only for the singular and deletion
charges on that product.

## The quadratic comparisons

Use the [signed comparison and price rule](repriced-half.md#signed-tests)
for the current primitive product, of exact degrees $(d,w,q,\mu)$
in total degree, weight, fourth exponent and grade. Its discounted
degree is $\Delta=dD-w+e$ with $e\ge0$. After reserving the initial
singular locus each regular solution has nonzero separant, so every
choice of $A$ hits has total forward contact at most $\Delta+\gamma$.
Each site order $g$ lies between zero and $d+w$ by primitivity.

Here are the physical parameters needed for the first 218 grades,
all at $q=2$. In the table put $u=\mu-3d$. Use the indicated list
of centres $j$ in increasing order of degree. At $w=9$ and
$10\le d\le12$ put $a=250400,253200,251900$ respectively.

| $w$ | $d$ | $(m,W,v,c,C)$ | $j$ |
|---:|---|---|---|
| 8 | 17 | $(360714,269285,485714,29142,1714285)$ | 13 |
| 9 | 3–9 | $(250400,168550,340000,20250,1198750)$ | 3,4,5,5,6,7,8 |
| 9 | 10–12 | $(a+100u,171000,340000,22000,1200000-2000u)$ | 8,8,9 |
| 10,11 | 3–6 | $(250400,168550,340000,20250,1198750)$ | 3,4,4,5 |

Select prices at $A_0=723120000$ and $e_0=0$, using the exact
enlarged ranks on the support and on the multiplier support with
caps reduced by $(w,d,2,\mu)$. With $Z,Z'$ the two jet counts,
the chosen price $\alpha$ and intercept $b=m+j\alpha$ obey
$$
 0<\alpha\le\left\lfloor Z'/(Z-Z')\right\rfloor,\qquad
 b>(\alpha+1)(d+w).
$$
For these fixed prices the signed surplus changes by exactly
$$
 (A-A_0)(b-\alpha)(Z-Z')+e\big[Z'-\alpha(Z-Z')\big].
$$
Indeed the global order sum on hits is bounded below by
$bA-\alpha(\Delta+\gamma)$ and the terminal multiple term contributes
$\Delta Z'$. The local rank difference at each possible contact is
independent of $A,e$. Thus the floor normalized by
$(b-\alpha)(Z-Z')$ at zero excess drops by 45000, and the same
estimate works at every larger excess. For the listed rows test
$\max(3d,15)\le\mu\le\min(5d,3d+2w)$, since $x\le t,w$ and
weight nine or more needs at least three positive slots. The
4064 integer contact checks have minimum normalized floor 27801
at $(d,w,\mu,g,\alpha,b)=(12,9,41,9,3973,288157)$.

## Complete schedule

Use [the weight-nine moment and additional comparisons](nine-moment-half.md)
at $A$ for the ordinary tests, the other 223 signed grades and the
weight-eight retained and covariance cases. Use
[the separate linear comparison](seventeen-linear.md) at $A$ for
degree seventeen. The following describes how these tests fit
together. All full-population comparisons may be used on a squarefree
product. By the [signed quotient argument](signed-half.md#one-comparison-for-an-entire-excess-interval)
or the [ordinary quotient count](stopped-half.md#shared-parameters-and-width-count),
the resulting auxiliary misses some factor. Delete it and restart.
When cutting subpopulations separately we use irreducibility of the
remaining factor.

* At $w\ge12$ use Light, with lower degrees $(3,12,2,15)$ for
  $q\ge2$ and $(4,12,1,12)$ otherwise. Indeed $w\le3d+q$ and at
  least three positive slots are required. Below weight twelve,
  $4q\le w$ implies $q\le2$.
* For $q=2$ and weights nine, ten and eleven use ordinary Middle
  starting at degrees 15, 9 and 7 respectively. The signed table
  above and additional rows at degrees 13–14 for weight nine and
  7–8 for weight ten cover all smaller degrees from three.
  The ordinary weight-ten row uses the adjusted Middle cap and
  slope $9/26$ with $26\gamma-9D=9468219$. Its floor is 299.
* For $(w,q)=(8,2)$ use the [frequency bound](split-covariance-half.md#setup-and-first-comparisons)
  when the leading coefficient has ordinate degree at most nine.
  Otherwise take ordinary Adaptive at $d\ge20$ and signed Adaptive
  for $17\le d\le19$. The remaining $d\le16$ have leading ordinate
  degree between ten and fourteen. For a split product the two
  weight-four charges fit one allowance. On an irreducible product
  use the five separate covariance comparisons, each with two
  full Adaptive cuts.
* For $q=1$ take Middle at $d\ge40$. Ordinary Linear starts at
  degrees $24,21,16,10,6$ for weights seven through eleven.
  At weight ten use signed Linear also for degrees seven through
  nine. At weight nine the coefficient-moment comparison and its
  large-excess alternative cover degrees ten through fifteen.
* At weight eight with $q=1$ use signed Linear for degrees 18–20
  and degree 16 with $e\ge10^9$. Below this excess at degree 16
  use the retained comparison. At degree 17 the verifier checks
  the separate 303 partition duals with minimum floor 676828.
  At $e<600000000$ the non-tight and weighted floors are
  $23663,25542$ and $17039,14206$ for the two grade bounds.
  At larger excess the minimum signed floor is 18390.

This leaves isolated degrees bounded by $39,39,39,23,16,9,6,5$
at weights four through eleven. As in [the previous accounting](repriced-half.md#exhausting-the-cases),
Low contact with allowance four covers the low-contact portions of
solved factors. Above that threshold use [saturated contact](saturated-contact.md)
for independent Taylor gradients. The weight-nine and degree-seventeen
deletions already include every regular word on their factors.

## Counting all words

Use the [deletion charges](half-cuts.md#charges) with
$B=kn/A$, $K_2=1+2B+4B^2$, and the Light, Middle, Adaptive and
Linear degree and weight allowances of [the preceding schedule](repriced-half.md#ordinary-tests).
The common contribution is
$$
 C_3(80,43)+44n^2+J_{\rm Light}(80,43)
 +V_4(3399,1879)K_2+C_3(169,93)+J_{\rm Middle}(80,11).
$$
This covers the original singular locus, exception reserve, Light,
outside population and Middle. There are at most 43 deletions by
positive weight. The reserve covers frequency exceptions and the
coefficient roots excluded in the covariance case. Light includes
Low contact on separate factors. All Middle comparisons start at
weight at most eleven. Their actual auxiliary degrees and weights
fit Middle even when their last caps differ. The sum of charges
on disjoint deleted factors fits the aggregate caps by linearity.

For an Adaptive or Linear deletion, empty remainder or weight-four
case add
$$
 2J_{\rm Adaptive}(80,8)+
 \max\{J_{\rm Linear}(39,11),\ \text{single weight-four allowance}\}.
$$
A deletion from weight eight with $q=2$ leaves at most weight four,
or two proper cuts on the same irreducible product finish it. A
Linear deletion removes the only remaining factor. The two small
cuts and exceptions cost at most $5154097570922994809328544500449280012$
in the weight-nine branch or $4256121536016157611667414901888778254$
at degree seventeen. Each fits the single Linear allowance
$23986409021578639319305904974158888960$. The total ceiling for
this alternative is **31912666063178456116238080836550555888**.

For a final isolated factor add the maximum over the
[same 166 degree and weight cases](repriced-half.md#population-and-arithmetic),
including the retained degree-sixteen high-contact allowance
$601901635468271523908032247173255026$. The maximum occurs at
$(15,8)$. Including the common terms gives the larger ceiling
**151272619841715553374433366561324141258**, leaving
$2822567780243103054388787965577383227$ below the minimum budget.

The [primary conditions](isolated-half.md#inputs-and-primary-interpolation)
use the Hermite rank proof for multiplicity, with power parameter
47, $40^3\le54(40-3)^2$, $0<A-D<n/4$, $n^2-14\ge n(A-D)$ and
$150A+300kn<n^2A$. All interpolation indices, power-map exponents
and $L+W+5$ are below the characteristic. For
[differential cuts](differential-cuts.md#the-count), $6A\ge n$,
$10(A-k)\ge n$, the initial levels including doubled primary caps
are at most $6897440<k-2600$, and the three-dimensional charges
with cut multipliers are below $p$. The isolated estimates use
their separate four-section argument.

Run the combined verifier with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/paired_prices_half.py
