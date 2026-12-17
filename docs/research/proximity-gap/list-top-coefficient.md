# Half-rate list safety through 351,505,564 errors

Let $n=2^{30}$, $k=2^{29}$ and $D=k-1$. On any injective grid of length
$n$ over a prime field of characteristic at least the BLS12-381 scalar
prime, every received word has at most $\lfloor p/2^{128}\rfloor$ messages
with **722,236,260 joint agreements**, for every positive finite interleaving
width. Thus the first failing error count is at least **351,505,565**.
This adds **13,740** safe errors to the
[retained coefficient comparison](retained-boundary-list.md).

This is a written bound using exact finite calculations. Lean checks
the coefficient estimate under local hypotheses and the new price tables.
The full interpolation, incidence geometry and conversion to a theorem
about the list size are still written. The argument gives neither an MCA
threshold nor a matching list failure.

## What changes in the proof

Use the same scalar packing, separant, independent Taylor tails and
[residual synthesis](residual-synthesis.md) as in the preceding proof.
Write $A=722236260$. Since $A\ge722000000$, overflow still produces at
least
$$
 R=146759943553630590310599705471681762236
$$
regular trajectories at one primitive irreducible factor. Keep $A$ joint
hits for each trajectory. Its triple $(q,w,d)$ records last-variable
degree, derivative weight and total jet degree. For that factor let
$\Delta(H)=dD-w+e$, $e\ge0$. For monomials of jet degree $t$ and positive
length $x$, the grade is the **maximum** of $3t+2x$ unless specified
otherwise. All alternatives concerning a fixed factor use the same
population. Take the largest of their charges. Within one alternative
the sections are charged together as in the preceding proof.

Two changes are decisive. A coefficient of full jet degree has at most
$e$ roots on the grid. At every other site, even outside the marked
sites, it rules out the most expensive contacts. At low weight the
support places a second restriction on the actual grade. Charging
an unattainable grade would make the comparison fail.

For the following calculations $Z,T,U$ are the source count and the
sums of total degrees and derivative weights. $Y,T',U'$ are the same
quantities on the shifted multiplier support. Write $z=Z-Y$ and
$B=(d-1)D+A-w+4$. With source order $b$ and shift $\rho$, the
constant on the left in the signed comparison is
$$
 L=(Ab-\rho B)z-D(T-T')+U-U'+(dD-w)Y.
$$
The [marked comparison](joint-boundary-list.md) gives the necessary
inequality $L+(Y-\rho z)e\le\sum_a C_{g_a}$ if it fails to supply a
proper section. Here $g_a$ is local contact, at most $d+w$, and $C_g$
is the difference of the two triangular ranks at orders $b-\rho g$
and $b-(\rho+1)g$. The interpolation and characteristic conditions
are checked at each chosen support.

## A leading coefficient at degree 25

Choose a shortest positive monomial of maximum derivative weight $w$,
of length $r$, and write its coefficient as $B(X,Y_0)$. If the full
multiplicity partition $\pi$ has $r+\sum\pi=25$, its ordinate degree
is exactly $j=25-r$. The same conclusion holds if a retained partition
alone reaches that sum. In particular, for $r=9$, $\pi=1^{16}$, we have
$j=16$ at both weights eleven and twelve.

The leading coefficient $P(X)$ of $Y_0^j$ in $B$ is nonzero. Its degree is at most
$\Delta(H)-25D+w=e$. At a grid site $a$ where $P(a)\ne0$, the translated
coefficient $B(a,y_a+Z)$ has a nonzero $Z^j$ term. The translated row-span
inequality for the shortest length gives $g_a\le j+r-L_r(0)=j$.
This uses the zero-offset entry of the appropriate weight-eleven or
weight-twelve loss band. In particular $g_a\le j$ holds at at least $n-e$
sites, including sites outside the chosen marking. No grade maximizer
has to realize the same monomial as $P$.

One can also check the contact bound directly in the homogeneous
part of degree 25. Use $Y_0=y_a+TU_0$ and $Y_i=U_{i-1}+TU_i$ for
$1\le i\le4$. At a site where $P(a)\ne0$, choose the largest length
$x\ge r$ of a degree-25 monomial of weight $w$ with surviving scalar
coefficient. Assign $U_i$ weight $i$. Inspect order $25-x$ in $T$
and weight $w-x$ in the homogeneous part. A contributing monomial
of length $x'$ and weight $u\le w$ taking $\ell$ of the second terms
and coefficient Taylor order $i$ satisfies
$$
 25-x'+\ell+i=25-x,\qquad u-x'+\ell=w-x .
$$
Thus $u-i=w$, forcing $i=0$ and $u=w$. Maximality gives $x'\le x$,
so $x'=x$ and $\ell=0$. Distinct positive exponent vectors $\beta$
give distinct terms $U_0^{25-x}\prod_{i=1}^4U_{i-1}^{\beta_i}$.
The chosen term cannot cancel. This proves $g_a\le25-x\le25-r$.

[The Lean calculation](../../../ArkLib/Research/ProximityGap/Frontier/ListTopChart.lean)
proves uniqueness and nonvanishing in this binomial expansion. Its
finite set of terms includes the unraised term of order zero in the
scalar coefficient for each original monomial. This holds by including
zero coefficients as well. Passing from the interpolant to this
expansion is part of the written argument.

Take the graded source $(W,V,c,b,H)=(577460,980545,118635,907750,3420000)$,
with $3t+2x\le H$ and multiplier caps reduced by the actual weight,
degree, last degree and grade. Set $z=Z-Y$, $\rho=\lfloor99Y/(100z)\rfloor$,
$\sigma=Y-\rho z$ and $C_g$ equal to the difference of the two local ranks
at orders $b-\rho g$ and $b-(\rho+1)g$. Let
$$
 M=\max_{0\le g\le25+w}C_g,\quad M_j=\max_{0\le g\le j}C_g,
 \qquad p_0=\min(\sigma,M-M_j).
$$
The signed comparison has raw surplus $F=L-nM$. Its actual
surplus is at least
$$F+\sigma e+\sum_a(M-C_{g_a})\ge F+\sigma e+p_0(n-e)\ge F+np_0.$$
This remains valid for $e>n$ and uses no second price on the same excess.
The strict test $F+np_0>0$ buys one proper section for the whole population.
Its charge is included in the maximum over alternative branches.

At weight twelve, $r=9$, $\pi=1^{16}$, the new grades give the following
least agreement counts for these specific comparisons.

| $q$ | Grade | $\rho$ | Agreements |
|---:|---:|---:|---:|
|1|93|8853|722173614|
|2|93|8838|722177941|
|1|94|8835|722169778|
|2|94|8821|722173935|

In all four cases $p_0=\sigma$. The largest charge from these comparisons
is 1954618004660515006212509703060657494.

At weight eleven, use the 2,219-pattern inventory and candidate prices
from [retained boundary](retained-boundary-list.md). At 722,236,260 hits
there are 2,178 moment patterns, 797,764 moment states, 400 successful
ordinary signed comparisons and 2,596,988 signed states. Minimum positive
moment and signed floors are 1,000 and 54,553. The four remaining restored
partition and grade combinations are
$(8,1^{11}2^3,97)$ and $(9,1^{16},\mu)$ for $\mu=95,96,97$.
Each satisfies $r+\sum\pi=25$, hence the proof above supplies the eight
additional comparisons at both last degrees. Grade 96 is an overcount
at weight eleven since an even degree at most 24 would force length at
least twelve. The arithmetic checks this redundant case too. The largest
agreement requirement among the eight rows is 722,130,582.
The inherited four-section charge
2547351358166084910150952151395860530 dominates their individual charges.

### A maximizing monomial at weight twelve

In the independent direct comparison, the length $r$ is instead that of
a monomial maximizing $3t+2x$ with nonzero scalar coefficient $P(X)$.
At grade 95 the only shape is $(t,r)=(25,10)$. At grade 96 the only
shape is $(24,12)$. Put $j=t-r$ and $h=(25-t)D$. The discounted degree
gives $\deg P\le h+e$, since the monomial weight is at most twelve.

For this argument use the homogeneous part of degree $t$ in the free
chart $X=a+T$, $Y_0=y_a+TU_0$, $Y_i=U_{i-1}+TU_i$. A contributing
term has original jet degree at least $t$. Its positive-slot length
is at most $r$, with equality possible only at original degree $t$,
by maximality of the grade. Length less than $r$ would require more
than $j$ powers of $T$ from the ordinate alone. At order $j$ each
length-$r$ monomial with positive exponents $\beta$ thus contributes
its scalar coefficient evaluated at $a$ times
$U_0^j\prod_{i=1}^4 U_{i-1}^{\beta_i}$. The monomials are distinct.
This proves $g_a\le j$ whenever $P(a)\ne0$ without a shortest-length
hypothesis. The corrected surplus is now $F+(n-h)p_0$.

These are instances of the [common coefficient bound](coefficient-list.md).
We use this
replacement at grade 95 for both last degrees, with least agreement
counts 722,165,350 and 722,169,303 respectively. The inherited direct
test already works at grade 96. The maximum over the other 108 direct
weight-twelve tests is 722,235,803.

## Initial degree cuts

At the new marking the old weight-nine and weight-twelve cuts have margins −963757 and −502081. The repaired cuts cover 143 terminal triples.

| Weight | Degree | Grade | Margin |
|---:|---:|---:|---:|
|8|41|123|1153366|
|9|39|117|2093157|
|10|36|108|771745|
|11|33|99|663936|
|12|30|90|1914440|
|13|25|75|459233|

The three displaced triples use the ungraded joint marked comparison. Write `B=(d-1)D+A-w+4`, `rho=floor(98Y/(100(Z-Y)))` and `b=m+rho*round(B/A)`. At weights through eleven use `(m,W,V,c)=(140000,120492,188109,24727)`. At weight twelve use `(734000,577460,980545,118635)`. Each row is independently priced and charged at its actual support.

| q | w | d | Least agreements | Section charge |
|---:|---:|---:|---:|---:|
|1|9|38|720575095|281544333818745855964872153785958400|
|1|12|29|722223289|2283493859510822594392597833672139663|
|2|12|29|722224449|2283493859510822594392597833672139663|

The other 22 affine triples keep their formulas. The exact union of the old 146 primary and 22 affine triples equals that of the new 143 primary and 25 affine triples. Its largest section charge remains 135716351763242027709850028243660800000. All nine upper rows pass with 11005 patterns, 3262089 selected states and a maximum of two sections. Their 24 terminal triples remain unchanged.

## Weight twelve below the direct grade cutoffs

The only further failure in the ordinary moment scan is degree 26 with length 9 and fifteen simple roots. Use the same signed coefficient price as at degree 25 on support `(m,W,V,c,H)=(100000,78696,137768,15834,485330)`, with pair price 35714285 and `M=10^9`. The weighted coefficient has retained degree 24, forcing grade at least `3*24+2*9=90`. The direct comparison takes over at 92. The two missing degrees contribute `2DM` to the signed bill. In total the bill is `D(15*14*35714285+2M)+n*c0`, where `c0` covers the remaining local rank debit. The audit independently reconstructs the order-price envelope from 4038 rational valuation partitions. The margin floors at grades 90 and 91 are respectively 3704885 and 2151180 for q=1, and 3654073 and 2100366 for q=2.

At degree 25 the ten previous fifteen-root comparisons still pass. For sixteen roots the leading coefficient method covers the four cases at grades 93 and 94. Its charge of 1954618004660515006212509703060657494 dominates the ordinary two-section bill. These four alternative rows concern the same triple at each last degree, so the charge is a maximum. The inventory below counts the fifteen-root branches once per degree and records the sixteen-root branch separately. The state counts are those of the selected ordinary moments.

| Degree | Direct cutoff | Patterns | States | Sections | Least overlap | Charge |
|---:|---:|---:|---:|---:|---:|---:|
|25|95|1716|664281|2|10025|1954618004660515006212509703060657494|
|26|92|1881|794262|2|10002|1690411437981727461779177115382273418|
|27|88|1569|602232|2|10002|1757605856397996450945248389586660065|
|28|88|1569|602232|2|10011|1824800274814265440111319663791046712|

The final charge for each degree and last degree is the larger of the displayed charge and the separate direct grade charges.

## Low-weight comparisons at 722,236,260 joint hits

Keep the supports and coefficient prices in the retained boundary proof,
subject to three changes. As there, the low-weight replay checks 55
triples. The final assembly uses 48 of them. The other seven are covered
by the initial comparisons.

For weight eight at degree 22, consider the reserved pattern of positive
length eight with thirteen simple roots. The positive monomial is
necessarily $Y_1^8$. Its coefficient has ordinate degree exactly 13.
The omitted degree is at most one, and any omitted group would have
multiplicity at least two, since all roots of multiplicity one are already
in the retained group. Therefore the weighted grade $\max_H(2t+x)$
is at least 50. It is at most 51, since grade 52 requires the monomial
$Y_0^{14}Y_1^8$. The two possible grades give normalized direct margins
28,637,033 and 888,076. The retained moment comparisons at degrees 21 and
22 use at most ten and nine sections respectively.

For the moment comparison with $r=8$ and $\pi=1^{15}$, the retained degree
is 23 and the lower bound on $\max_H(3t+2x)$ is 85. Weight nine starts
at actual degree 24 in the residual inventory. At weight ten the actual
degree is at least 23 by the coefficient. Use the larger of the two
multiplier masses for shifts $(d,w,q,\mu)=(24,9,1,85)$ and
$(23,10,1,85)$, keeping the same source and prices. These masses are
20004281350188668478830573126 and 18976701666835154563963652773.
The resulting eight sections use successive variance steps
$(64,108,237,613,1710,4912,14246)/10^7$. The first four steps use
the first price, the next two use the second, and the last uses the
first. The smallest integer overlap is 10,021.

At weight ten, degree 25, $r=6$, $\pi=1^{11}2^4$, use the ungraded
source $(m,W,V,c)=(200000,168052,271976,33928)$. Retain content price
$10^9$ and zero full-fibre prices. The pair prices for last degrees one
and two are $(36286259,0,317859427)$ and $(36286245,0,317859368)$.
The corresponding normalized signed margins are 520,722 and 656,747
throughout grades 87 to 95. The enclosing support already pays for the
new source.

The two reserved cutoffs are 460,353,305 and 510,942,348. All 482 signed
comparisons pass. Across 1,208 retained moment patterns and 567,386
compressed states, the minimum normalized interpolation floor is 114.
The five refined schedules use 10, 7, 8, 55 and 11 sections in order of
retained degree and then positive length. The longest is retained degree
24 with $r=4$ and $\pi=4^5$. Charging the enclosing supports and actual
section counts gives the maximum low-weight bill
$24274503703628413371454881075214732850$ at $(q,w,d)=(2,10,25)$.

## Joint count

| Family | Distinct triples |
|---|---:|
| Initial comparisons | 143 |
| Extra affine comparisons | 25 |
| Weights 13 through 15 | 24 |
| Weight 12 at degrees 25 through 28 | 8 |
| Low weights | 48 |
| Weight 11 at degrees 22 through 24 | 6 |
| Weight 11 at degree 25 | 2 |
| Weight 11 at degree 26 | 2 |
| Weight 11 at degrees 27 and 28 | 4 |
| Weight 12 at degrees 22 through 24 | 6 |
| **Total** | **268** |

For weight eleven use the earlier comparisons at degrees 22–24 with
three, three and five sections. The weighted comparisons at degree 26
cover both last degrees and all 23 grades. They need at most 722,225,352
marks. At degrees 27 and 28 the corresponding requirements are
722,217,895 and 722,196,638. The remaining six weight-twelve cases
already work at 722,000,000.

The union of these families is the entire inherited inventory and no
triple is assigned twice. The largest population bound over all
triples is $135716351763242027709850028243660800000<R$. The last 68
triples have maximum $24274503703628413371454881075214732850<R$.
Thus the trajectories required by overflow cannot occur at any factor.
Monotonicity of the closed balls gives safety through $n-A$ errors.

## Reproduction and formal scope

Run these commands from the repository root with assertions enabled.

```sh
python3 -B -m scripts.probes.probe_top_coefficient --jobs 3 --report /tmp/top-coefficient.json
python3 -B -m scripts.probes.verify_top_coefficient /tmp/top-coefficient.json
```

The [replay](../../../scripts/probes/probe_top_coefficient.py) also
supports running one component at a time. Give each report its component
name with extension `.json` and supply their directory with `--assemble-dir`.
The assembled calculation uses the
[previous census](../../../scripts/probes/probe_retained_boundary.py),
[low-weight changes](../../../scripts/probes/top_coefficient_low.py)
and [degree-25 comparisons](../../../scripts/probes/probe_grade25_repair.py).
The [audit](../../../scripts/probes/verify_top_coefficient.py) independently
checks the changed prices, the 143/25 split, the 4,038 rational valuation
partitions and all 179 ordinary marked comparisons against supplied
rank tables. It checks the 14 new full-degree records against Lean
and repeats the two low-weight signed counts at two specializations.
Component reports alone are not a proof of the underlying rank formulas.

[The coefficient lemma](../../../ArkLib/Research/ProximityGap/Frontier/ListTopCoefficient.lean)
uses the polynomial root bound to pay for every exceptional site and
checks ordinary contact given the local chart identity. It also verifies
the restrictions on grades 52, 94, 95 and 96 under their degree and
weight assumptions. [The price theorem](../../../ArkLib/Research/ProximityGap/Frontier/ListTopPrices.lean)
combines the root bound with all 14 signed tables. All six weight-twelve
rows would fail without a saving. Identifying the coefficient and proving
the chart and moment hypotheses for the actual trajectories still require
the written arguments above.
