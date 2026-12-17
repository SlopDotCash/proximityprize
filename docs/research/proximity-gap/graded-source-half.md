# Half-rate joint LIST safety through 351,463,824 errors

For length $n=2^{30}$, dimension $k=2^{29}$, a prime field with
$p$ at least the BLS12-381 scalar prime, any injective evaluation
grid, and any positive finite interleaving width, every received word
has at most $\lfloor p/2^{128}\rfloor$ messages with at least
**722,278,000 joint agreements**. The first LIST failure is at least
**351,463,825 errors**. This adds 1,157 safe errors to
[the high-contact comparison](contact-high-sites.md) and 3,590 to
[the content bound](content-reserve-half.md).

A separate [retained-coefficient comparison](retained-boundary-list.md)
reaches 351,491,824 safe errors, 28,000 higher.

This written proof uses exact arithmetic and the previous geometric
reduction. It concerns joint LIST, leaving the nonjoint MCA question
open. No failure example is assumed at the lower bound.

## Common inputs

Set $D=k-1$, $A=722278000$ and $\gamma=A-D+4=185407093$.
Under overflow, pack the interleaving using powers of a transcendental
and use 722 million of each trajectory's hits for
[residual synthesis](residual-synthesis.md). This gives one primitive
irreducible equation $H$ among 268 possible triples $(q,w,d)$ of
last degree, derivative weight and jet degree, and at least

$$R=146759943553630590310599705471681762236$$

regular trajectories on it. They retain all $A$ available hits.
Use the separant, independent tail differentials, proper-section
bounds and marked comparisons of [switching contact](switching-contact.md).
For each comparison choose one marking per trajectory and hold the
marks fixed throughout its ranges. The marks can differ between
trajectories. All case splits on $H$ concern the same whole
population, so the charge for alternatives is their maximum.

Let $t$ denote monomial jet degree, $x$ positive-slot length and
$\mu=\max_H(3t+2x)$. Write $\delta=dD-w$ and $\Delta(H)=\delta+e$
with $e\ge0$. A source with degree, weight, last exponent and grade
caps $(V,W,c,C)$ has multiplier caps reduced by $(d,w,q,\mu)$.
For the primary and moment arguments, lower bounds on any of these
shifts give upper bounds on the quotient masses. The signed
comparisons use the actual shifts.

## The weight-eleven boundary

At degree 25 keep the [weighted grade test](degree25-weighted.md)
on all 46 pairs $(q,\mu)$, replacing six supports. Write $Z,Y$ for
source and multiplier counts, $z=Z-Y$, $\sigma=Y-\rho z$, and
$C_g$ for the difference of triangular ranks at orders $b-\rho g$
and $b-(\rho+1)g$ on the respective supports. The caps in the next
table impose $3t+2x\le C$. The final column is the least agreement
count certified by the selected price in this row.

| $q$ | $\mu$ | $W$ | $V$ | $c$ | $C$ | $b$ | $\rho$ | Agreements |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1|87|579060|979569|116644|3448417|907876|9548|722277327|
|1|88|579933|981212|116827|3437412|909201|9553|722276811|
|2|86|580471|980494|111996|3435336|908404|9543|722277987|
|2|87|580471|980494|111996|3435336|908404|9539|722276255|
|2|88|580471|980494|111996|3435336|908404|9533|722274180|
|2|89|580471|980494|111996|3435336|908404|9487|722273302|

For each row let $M_0=\max C_g$ and
$M_\lambda=\max(C_g-\lambda g)$ over **all** $0\le g\le36$.
With source and multiplier moments $(Z,T,U)$ and $(Y,T',U')$ and
$B=\delta+\gamma$, the replay verifies $0\le\lambda\le\sigma$ and

$$
(Ab-\rho B)z-D(T-T')+U-U'+\delta Y
>(n-A)M_0+A M_\lambda+\lambda B.
$$

This is the marked histogram inequality. The two maxima need not be
attained at the same contact. In the limiting row $q=2,\mu=86$
the priced contacts are 18 and 19 and the integer margin is 13.
Trying just these contacts would be insufficient. The calculation
also checks every other contact. Projection to $\nu=\max_H(t+x)$
uses $\max(75,3\nu-11)\le\mu\le2\nu+25$, even if two different
monomials realize the grades.

[ListMarkedPrices.lean](../../../ArkLib/Research/ProximityGap/Frontier/ListMarkedPrices.lean)
checks this part of the calculation for **all 46 rows**. It clears
the single denominator 12, checks all 1,702 contact costs against
the two intercepts and sums over arbitrary sets of marked and
unmarked sites. The only contact hypothesis in the sum is
$\sum_{\rm marked} g\le B+e$, with $e\ge0$ arbitrary.
The excess has nonnegative coefficient since $\lambda\le\sigma$.
The comparison holds for 722,278,000 marks and also 722,277,987.
At the latter value the limiting row is positive and one mark lower
its fixed price fails. This last statement concerns only this comparison.
The additional 13 errors are outside the full schedule certified here.
The audit compares every transcribed input with the rank report.
The derivation of the moments, ranks and marked contact bound remains
outside these Lean theorems.

The former weight-eleven degree-31 primary test also needs a change.
Use its support at the cut $(11,32)$ with grade shift 96 and
height slope $1/3$. For actual $(11,31)$ use the ungraded
[affine comparison](initial-degree-bridge.md) for both $q=1,2$.
Take $(m,W,V,c)=(140000,120492,188109,24727)$,
$\rho=\lfloor98Y/(100z)\rfloor$, $b=m+23\rho$. For $w\ge12$ at
degree 31 use the primary cut $(12,28)$. The replay stores a single
upper bound for these alternatives to preserve the original census.
The other primary cuts retain their previous supports.

## Higher grades at weight twelve

Use [the weight-twelve loss bands](twelve-weight-specific.md) and
the same source and shifted mass as there. Let $r$ be the length of
a shortest positive-slot monomial of weight twelve and $B(X,Y_0)$
its nonzero coefficient. Remove ordinate-degree-one multiplicity
groups for the moment test and call the retained partition $\pi$.
Every retained multiplicity occurs at least twice. Put
$d_0=r+\sum\pi$. Then $\mu\ge\max(3d,3d_0+2r)$.

Use the same primary support as in the content bound and shift by
the indicated grade cut with slope $1/3$. For each retained pattern
whose lower grade is below the cut, the replay verifies the moment
test with its own lower grade or applies one of the exceptions below.
All entries count patterns before splitting by $q$.

| $d$ | Cut | Primary margin | Moment patterns | Compressed states | Max sections | Exceptions |
|---:|---:|---:|---:|---:|---:|---:|
|25|96|281522|1735|675817|3|2|
|26|95|464242|2046|898299|3|1|
|27|90|144506|1829|786067|2|0|

There are 19, 62 and 260 additional moment patterns respectively.
The moment comparison retains a strict variance overlap of at least
10,000 in each noninitial range. Charge the product of the required
proper sections using the sum of their caps, with the previous
$2d$ exception allowance. The primary charge is larger in each row.

### Sixteen simple roots

At $d=25,26$ with $r=9$, $\pi=1^{16}$, the omitted degree is at most
one. A discarded group would have a new multiplicity at least two.
Hence $B$ has ordinate degree exactly 16. Actual grades range from
93 up to the cut minus one. Write $L=(d-25)D$.
As in [the content argument](content-reserve-half.md), write $h_a$
for the content orders and $E_1$ for the primitive group's height
excess. Then $\sum h_a+E_1\le L+e$. The ordered-pair charges satisfy
$\sum C_a\le240D+30E_1$.

At degree 25 take $E=900000000$ and at 26 take $E=\lfloor2D/3\rfloor$.
For $e\ge E$ the primary comparison with grade shift 93 uses respective
height slopes 2 and 1. Indeed the height condition is
$sD\le\gamma+E$ for slope $s$. The resulting margins are 368157 and
368331. Otherwise at least $n-L-E$ sites have $h_a=0$, hence $g_a\le16$.
Use the same signed source and prices $M=10^9$, $v=32207204$ and
the two intercepts $b,b_0$ computed at each actual degree, grade and
last degree. With $F_0$ as in the content argument, replacing $26D-12$
by $dD-12$, the checked inequality is

$$
 MF_0>Y\big(240Dv+ML+nb-(n-L-E)(b-b_0)\big).
$$

The independent replay expands all Newton packets and checks the
smaller intercept at every zero-content state. The minimum corrected
floor over the ten rows is 75,051,540.

### A degree-fifteen coefficient

The second exception at $d=25$ has $r=10$ and $\pi=1^{11}2^2$.
Here $d_0=25$ forces $\mu=95$ below the cut. The degree of $B$ in
$Y_0$ is exactly 15. Its leading coefficient $P(X)$ is nonzero
with $\deg P\le\Delta(H)-25D+12=e$. At any grid site with
$P(a)\ne0$, the translated polynomial $B(a,y_a+Z)$ has a nonzero
$Z^{15}$ term. The length-ten loss band at offset zero is 10, so
$g_a\le15+10-10=15$ there. This argument includes unmarked sites.

For $e\ge E=\lfloor D/2\rfloor$ the primary test with grade shift
95 and slope $5/6$ has margin 51281. For smaller excess use the
ungraded affine source from the degree-31 test, this time with the
actual shifts $(25,12,q)$ and $b=m+19\rho$. Write
$\ell=\max_g C_g-\max_{g\le15}C_g$. The raw affine surplus $F$ charges
the largest debit at every site and omits the nonnegative height
and separant terms. At least $n-E$ sites save $\ell$. In order of
$q=1,2$, the two values of $F+(n-E)\ell$ are

    617180446474258352515858801942
    614220863015883780534748078936

Both raw surpluses are negative. The saving follows from the
coefficient and the loss band, without assuming a prescribed
distribution of contacts.

## Low weights and assembly

Keep the [low-weight supports and curvature estimates](fibre-low-weight.md)
with the following changes.

* At weight eight and actual degrees 21 and 22, group the moment
  patterns by $\eta=\max(3d,3d_0+2r)$ and shift the source mass by
  $(d,8,1,\eta)$. The inequality $\mu\ge\eta$ follows from the
  nonzero coefficient of positive-slot length $r$ with ordinate degree
  at least $\sum\pi$, and separately from actual degree $d$. It does
  not require one monomial to realize both maxima. Use the same source
  $(321000,237675,430090,43950,1513450)$ and schedule reserve 2,000.
  The 790 and 984 moment patterns now need at most seven and six
  sections respectively. At degree 22 the excess cutoff is 534,660,304.
  Each pattern uses its own valid schedule. The longest length gives a
  common charge because $H$ fixes the pattern.
* For the weight-ten moment pattern $r=6$, $\pi=1^{19}$ at degree
  25, use $(320000,237343,429370,44154,1502283)$ with conservative
  shift $(25,9,1,87)$. Keep the previous quadratic price vector
  $(8335538506,-20166666667,29000000000,27777773,0)$ and reserve
  1,000. The 14 sections have minimum normalized surplus 11.
  The independent quadratic check covers 7,945 states.
  For $r=6$, $\pi=1^{11}2^3$ the two-price switch uses steps
  $(2057,3574,6396,11644)/10^7$ after the uniform section.
* At weight ten and degree 24, $r=8$ and $\pi=1^8 2^4$, take
  $(m,W,V,c)=(200000,168052,271976,33928)$ ungraded. This fits
  inside the existing caps. For both last degrees and grades 88
  through 92 retain the old local prices. All ten margins are at
  least 914,885.

All 1,208 weight-nine and weight-ten moment patterns pass with at most 14 sections.
In the remaining weight-eleven degrees, the grade-34 correction of
switching contact at degree 26 and the old comparisons at degrees
27 and 28 have least integer markings 722265293, 722217895 and
722196638 respectively. The degree-31 affine margins are 297002
and 298475. The unchanged higher-weight comparisons requiring only
722 million hits still apply.

The 200 initial and 68 terminal cases cover the inventory exactly.
The maximum terminal charge is 7794655686616785648850542644710067248.
The overall maximum 135716351763242027709850028243660800000 is below
$R$, contradicting the extracted population.

## Reproduction

Run the [full replay](../../../scripts/probes/fourth_order_lists/graded_source_replay.py)
and the [arithmetic audit](../../../scripts/probes/fourth_order_lists/graded_source_audit.py)
from the repository root. Use Python 3.12 with assertions enabled.
The component checks used Python 3.12.14 and the standard library.
Only the sibling source modules and checked-in price tables are needed.
Allow tens of minutes for the replay with three workers on a busy host.
The JSON is a temporary output.

    python3 -B -m scripts.probes.fourth_order_lists.graded_source_replay --jobs 3 --report /tmp/graded-source-half.json
    python3 -B -m scripts.probes.fourth_order_lists.graded_source_audit /tmp/graded-source-half.json

The [boundary calculations](../../../scripts/probes/fourth_order_lists/graded_source_half.py)
and [low-weight schedules](../../../scripts/probes/fourth_order_lists/graded_source_low.py)
are separate modules. The audit reconstructs the partition counts by
generating functions, expands the two simple-root Newton cases,
checks the changed range and contact inequalities, and reassembles
the 268 charges. It shares the monomial counting engine, trusts the
reported ranks and relies on the written geometry. The numerical
checks do not constitute a Lean proof of the LIST theorem.
