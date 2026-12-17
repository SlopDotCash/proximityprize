# A characteristic-free bound of 92 for sixteen-site cubic MCA

The [coupled Gram argument](sixteen-cubic-coupled-gram.md) strengthens the
unrestricted eight-error bound to **71**. The nine-error result below
uses a separate list census.

For **every field**, every sixteen distinct evaluation points, and every
received pair, there are at most **92 projective MCA-bad challenges at
eight errors** for polynomials of degree below four. In particular
`M₈≤92` on every smooth sixteen-site coset, in every characteristic and
over every extension. The count includes all decoders and weak heads.
There is no head-extraction hypothesis in this conclusion.

Combined with the [29-label construction](sixteen-cubic-double-extra.md),
this gives `29≤M₈≤92` on every smooth sixteen-site coset in characteristic
zero or above 113. The lower certificate also covers the other permitted
characteristics listed there; the upper bound has **no** characteristic
exceptions. The true maximum is still open. The earlier general
[shared-circuit bound](shared-circuit-price.md) at these parameters was
117, since `9·binom(16,5) / (binom(8,5) + 8·binom(7,4)) = 117`.
The proof refines the four-anchor charging method and
closes its rich-head cases with a new characteristic-free packing bound.

At nine errors there is a second improvement: `M₉≤266` whenever the
existing six-hit cubic list theorem applies, namely characteristic zero
or `p^b>2^160`, where `b=|⟨p,−1⟩ mod 16|`. In particular `p>2^80`
suffices. This lowers the earlier 280 bound.

Both profile bounds are **written unconditional theorems within their
stated field ranges**. The [exact verifier](../../../scripts/probes/probe_sixteen_cubic_all_directions.py)
checks the local prices, a complete packing stencil, the boundary
arithmetic and finite-field controls. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/SixteenCubicDirectionPrices.lean)
proves projective fresh-site packing, weighted support packing, the finite
stencil inequality, and the numerical implications. The proof of geometric extraction and the
connection to the MCA predicate are written. The nine-error result also
uses the existing written 21-head census.

## New threshold intervals at tolerance 2⁻¹²⁸

Put `B=floor(q/2^128)` and assume `16 | q−1`. On every supplied smooth
coset, at every positive interleaving width:

| Budget | First failing integer error count | Field condition |
|---|---:|---|
| 92–265 | 9 or 10 | Every eligible field |
| 266–279 | 10 | `p^b>2^160` |
| 266–279 | 9 or 10 | Without that guard |
| 280–503 | 10 | Every eligible field; already known |

The first row newly excludes failure at eight errors for budgets 92–116.
The second row adds fourteen exact budget values to the previous
280–503 interval. For an exact first failure at ten, the safe nonnegative
real radii are precisely `δ<10/16=5/8`. For the bracket rows the safe
threshold supremum is either `9/16` or `10/16`; no exact choice is claimed.

In the entire budget window 266–503 the guard has a particularly explicit
meaning. Write `q=p^e`. It holds exactly for the following eligible types:

- prime fields (`e=1`, necessarily `p≡1 mod 16`);
- quadratic extensions with `p≡7 or 9 mod 16`;
- quartic extensions with `p≡3,5,11 or 13 mod 16`.

Indeed `2^136<q<2^137`. In these cases `b=2e`, so `p^b=q²>2^272`.
For every other eligible residue/degree type, `b≤e`, so `p^b≤q<2^137`.
For `e≥8` the latter follows from `b≤8`; the degrees below eight are
checked by residues modulo 16. Thus the exact new interval is not
silently extended to all small-characteristic fields. The characteristic-
free 92 bound and the bracket rows still cover them.

No named-prime production-length or BLS-to-256-bit production cutoff,
list-decoding threshold, or complete four-rate classification changes.

The width assertion uses generic scalarization: for width `w`, replace
each vector row by its dot product with `w` algebraically independent
indeterminates and work over the rational function field. Interpolation
on four sites commutes with this map. A scalarized joint fit on a larger
support would force every coefficient in the indeterminates to vanish,
so would already be a joint vector fit. Bad labels are therefore
preserved. The scalar upper proofs apply over this field; its
characteristic and primitive roots are unchanged. Repeating a scalar
example in every coordinate gives the lower bounds at every positive width.

## Heads, full supports and a simultaneous price

Work projectively, so a challenge is `[α:β]`. Choose one decoding cubic
`f` and its **full** agreement set `E` for every bad challenge. Its size
is at least eight. It remains nonjoint: a joint explanation on the full
set would restrict to one on the original witness. A head is a pair of
cubics `(A,B)`; its core is the full set where `(u,v)=(A,B)`.

Any four sites determine a unique head. If four sites of `E` interpolate
the two rows to `(A,B)`, uniqueness of a cubic on four points gives
`f=αA+βB`. Therefore that head's entire core lies in `E`. Its core is a
proper subset of `E`, since otherwise the witness would be joint.
Distinct heads have core intersections of size at most three.

For a fixed head with core size `c`, all selected witnesses using its
sections have disjoint fresh hit sets outside the core. At a nonzero
pair discrepancy, two transverse homogeneous challenges cannot both
annihilate it. Each such witness needs at least `max(1,8−c)` fresh hits.
Consequently its maximum selected multiplicity is

```
r(c) = floor((16−c)/max(1,8−c)).
```

For `c=4,…,15` these capacities are

```
3, 3, 5, 9, 8, 7, 6, 5, 4, 3, 2, 1.
```

The core size sixteen has no bad section. The proof works with homogeneous
coordinates, including the infinite direction. Lean's `head_capacity`
proves the stronger pre-division inequality directly from actual field
residual equations and disjoint fresh supports.

Charge `1/r(c)` to a selected witness at each of its four-subsets, where
`c` is the core size of the interpolated head. Each four-subset pays at
most one over **all directions simultaneously**. There are
`binom(16,4)=1820` four-subsets, so the total price is at most 1820.
We charge selected full supports, not arbitrary eight-subsets: enlarging
a local core outside a shortened support would invalidate the price.

## Weak heads cost more than seven-site heads

First let `|E|=8`. Four-subsets of `E` are partitioned by their heads.
A head with `c` hits contributes `binom(c,4)` such subsets.

- If a seven-core occurs, it is unique and every other local head has
  at most four hits. The price is at least `35/9+35/3=140/9`.
- If the largest core has six hits, it is unique; all other heads have
  at most five. The price is at least `15/5+55/3=64/3`.
- If every core has at most five hits, the price is at least `70/3`.

These uniqueness claims follow from the intersection cap three. For
example two six-subsets of an eight-set meet in at least four sites.
There is no assumed classification of the weak heads.

Every full support with **more** than eight hits costs at least `64/3`
as well. At nine hits, the three possibilities for the largest core
are eight, seven, or at most six. Their respective lower prices are

```
70/8+56/3 = 329/12,
35/9+91/3 = 308/9,
126/5.
```

For at least ten hits, the uniform capacity bound `r(c)≤9` gives
`binom(10,4)/9=70/3`, and the cost only increases thereafter.
This explicitly retains longer witnesses and cores of size eight or more.

Let `M` be the selected label count and `Q` the number of selected
**eight-hit** witnesses using a seven-core. The preceding charges give

```
(64/3)(M−Q)+(140/9)Q ≤ 1820,
192 M ≤ 16380+52 Q.                                      (1)
```

Let `H` count all seven-cores. Each contributes at most nine labels, so
`Q≤9H`. If `H≤3`, equation (1) proves `M≤92`. More precisely the bounds
for `H=0,1,2,3` are **85,87,90,92**, respectively. We next handle every
configuration with at least four seven-cores.

## Four noncollinear rich heads: a universal cap of 72

This section concerns four heads with cores of size at least seven,
not all collinear over `F(X)`. It improves the previous field-restricted
census into a weaker but **characteristic-free**, domain-independent
bound sufficient for the unrestricted theorem.

### Every triple is noncollinear

Each of the four triangle determinants has degree at most six. If the
received value equals `d` of the four head values at a site, the sum
of their root multiplicities in these determinants is at least
`0,0,2,5,8` for `d=0,1,2,3,4`. For example, a coincident triple gives
a double root in its own determinant and a simple root in each of the
other three. These statements use divisibility by the local linear
factor, not derivatives or a characteristic restriction.

The total degree is at most 24. The core incidences total at least 28
on sixteen sites, already requiring at least 24 units of that degree.
Equality follows throughout: all cores have size seven, cover the entire
domain, and no site belongs to three cores. There are twelve double
sites and four private sites.

A decoder outside all four head sections has at most three agreements
with each head on its core. Its core-weighted hit count is at most 12.
Eight or more hits have weight at least `2|E|−4≥12`, so equality forces
exactly eight hits, including **all four private sites**. Interpolating
both rows there puts every outside decoder on a single further head.
Every head has at most nine bad sections. The four old heads and this
one additional head therefore give at most **45** labels, with no finite
census or field transfer.

### A collinear triple and a transverse fourth

Subtract the first head and express the first three as `A_i(S,T)`
with `gcd(S,T)=1`, `A₀=0`, and `m=max(deg S,deg T)`. Their pairwise
core intersections have at most `3−m` sites, so the union `U` of their
three cores has size at least `12+3m`. The fourth head can meet their
line at at most `m+3` domain points: its nonzero determinant with `(S,T)`
has degree at most `m+3`. Its seven-core therefore gives

```
16 ≥ |U∪C₃| ≥ (12+3m)+7−(m+3)=16+2m.
```

Thus `m=0` and all bounds are equalities. A constant invertible change
of the two rows puts the three old heads at `(A_i,0)`. Their cores each
have size seven. Their union has twelve sites: three double sites on
each edge `AB,AC,BC`, and one private site for each of `A,B,C`.
No triple meeting occurs. The fourth head `(C,D)` meets `U` at exactly
three zeros of the nonzero cubic `D`, and agrees at all four sites off `U`.

Infinity contributes at most one label. Each of the three old scalar
cubics contributes at most four finite labels, since a bad section must
use a site off `U`. The fourth head contributes at most nine.

For every other finite decoder `f`, the nonzero cubic `f−C−γD` has at
most three hits off `U`, so `f` has at least five hits in `U`. On the
three old cores it has at most three hits each. Seven hits in `U` would
have weight at least `14−3=11`, exceeding nine. Thus it has exactly
five or six hits in `U`. A fixed such `f` can give at most one or two
labels respectively: it needs three or two of the four exterior sites,
and different labels require disjoint exterior hits.

Here is an exact packing bound for **all** these cubics. For a support
in `U`, write `a,b,c` for its populations on the three edges `AB,AC,BC`
and `p,q,r∈{0,1}` for its private-site indicators. They satisfy

```
a+b+p ≤ 3,  a+c+q ≤ 3,  b+c+r ≤ 3.
```

Give the four-subsets of `U` a nonnegative integer price. The sum of
the prices within a support with this population vector is

```
W = 5(a+b+c)pqr + 4(bcpq+acpr+abqr)
  + 2[binom(a,2)(b+c)r + binom(b,2)(a+c)q + binom(c,2)(a+b)p]
  + 3abc(p+q+r).
```

Equivalently, each displayed monomial counts four-subsets of its stated
type. The price histogram over all `binom(12,4)=495` four-subsets is

| Price | 0 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Number of four-subsets | 324 | 54 | 81 | 27 | 9 |

The total price is **504**. Every eligible five-set has price at least
10; every eligible six-set has price at least 20. Lean's `stencil_lower`
checks all bounded integer populations with the three intersection
inequalities. The Python replay separately checks the literal 252
eligible five-sets and 27 eligible six-sets and reconstructs their
prices by summing all contained four-subsets.

Two distinct scalar cubics cannot share four agreement sites. Thus the
whole outsider family spends at most 504 price units and supplies at
most `floor(504/10)=50` label units. Including the old three cubics,
fourth head, and infinity gives

```
50+12+9+1 = 72.
```

Lean's `weighted_support_packing` proves the finite-set implication
from pairwise intersection at most three, the per-support charge, and
the total 504 budget. Instantiating its abstract price by the displayed
population formula and the geometric extraction remains written.

Repeated decoders at different labels are accounted for by the one/two
label units per polynomial. This is not a count restricted to affine
head sections, nor an inference from small-prime samples.

## Four or more collinear seven-cores

If a family of seven-cores contains a noncollinear quartet, the preceding
72 bound applies immediately to the whole received pair. Otherwise, once
there are at least four, all their heads lie on one rational-function line.

For nonconstant reduced direction, the characteristic-free argument in
[the collinear quadratic note](sixteen-collinear-quadratics.md#saturation-forces-quadratics-and-four-private-sites)
forces four quadratic scalar heads, twelve double sites and four private
sites. Its four-anchor rational packing gives at most **19** labels on
any injective domain in any characteristic. The sharper smooth 16-count
and its characteristic guard are unnecessary here.

It remains to consider constant direction. After subtracting a head and
changing the rows, the second row is zero on the union `U` of all seven-
cores. Four such cores imply `|U|≥13`: for their positive site
multiplicities, `binom(d,2)≥2d−3`, while six cubic pairs have at most
18 coincidences. Hence `56≤3|U|+18`.

Let `h` be the number of seven-cores and `u=|U|`. Their incidences total
`7h` and their pair intersections total at most `3 binom(h,2)`. Cauchy
therefore gives

```
(49−3u)h ≤ 4u.
```

For `u=13,14,15,16`, the respective integer head caps are `5,8,15,64`.
Any finite head label must use one of the `16−u` exterior sites; infinity
is the only possible common label coming from inside `U`. In particular

```
Q ≤ (16−u)h+1 ≤ 17.
```

Equation (1) then gives `M≤89`. These cases exhaust every family of
seven-cores. Together with `H≤3` they prove the unconditional `M₈≤92`.
The weak-head case has been charged directly; it was not discarded or
assumed to yield a rich quartet.

## Three constant-direction rich heads also suffice

There is a further reduction beyond the proof of 92. Suppose the only
heads with at least seven joint hits are three seven-core heads on a
constant-direction line. Then **the entire bad-label count is at most
72**, without any characteristic or smooth-grid assumption.

Normalize these heads to `(A_i,0)`. Let `V` be the **full zero set of
the second received row**, not just the union of the three cores. This
distinction matters: only off `V` are the fresh hits of a fixed scalar
decoder disjoint across finite challenges. Put `v=|V|`. The three
seven-cores and their pairwise intersection cap three give `v≥12`.
Any other scalar cubic agrees with the first received row on at most
six sites of `V`: seven would create another rich head `(f,0)`.
Each old scalar cubic supplies at most `16−v` finite labels, and infinity
adds at most one.

* If `v=12`, all three core-intersection bounds saturate. The three
  edge sets have size three, and there are three private sites. A new
  finite decoder must have four, five, or six hits in `V`. Four hits
  require all four exterior sites, so these decoders are sections of
  the single head interpolated at those exterior sites, giving at most
  nine labels. The five/six-hit supports obey the stencil above and
  give at most 50. The total is `9+50+12+1=72`. This case does not
  actually need the absence of further rich heads.
* If `v=13`, six-hit scalar cubics contribute at most
  `floor((binom(13,4)−3 binom(7,4))/15)=40` labels. The subtraction
  reserves the four-subsets already used by the three old cubics;
  every other six-hit cubic uses fifteen disjoint four-subsets. Each
  can support only one label, since it needs two of the three exterior
  sites. Five-hit sections contribute at most thirteen labels by the
  affine-line argument below. The total is `40+13+9+1=63`.
* If `v=14`, every new scalar cubic needs exactly six zero-row hits,
  and hence both exterior sites. The same packing gives at most
  `floor((binom(14,4)−105)/15)=59` such cubics. Adding the old sections
  and infinity gives `59+6+1=66`.
* If `v=15`, a new finite decoder would need seven zero-row hits,
  contrary to the hypothesis. Only three old sections and infinity
  remain, giving four labels. If `v=16`, every finite fit is joint,
  leaving at most infinity.

Here is the simultaneous affine-line argument at `v=13`. Let `C,D` be
the degree-at-most-two interpolants of the two rows at the three
exterior sites, and let `Z` be their monic vanisher. A cubic section
meeting all three sites is uniquely

```
f = C + γD + tZ.
```

Each `x∈V` imposes the affine line
`t=(u(x)−C(x))/Z(x)−γ D(x)/Z(x)` in the `(γ,t)` plane. No such line
can occur at four sites: if its equation is `t=b+aγ`, then the head
`(C+bZ,D+aZ)` fits those four sites and all three exterior sites. It
would be another rich head. Its second polynomial is nonzero, because
it agrees with the nonzero second row at every exterior site, so it
cannot be any of the three old heads.

Thus line multiplicities are at most three. A five-hit section is a
point on five lines counted with multiplicity. At least six of the ten
pairs among these five incidences use distinct geometric lines: the
maximum number of same-line pairs is `binom(3,2)+binom(2,2)=4`.
Distinct affine lines meet in at most one point. Across all thirteen
site lines there are at most `binom(13,2)=78` site pairs, so there are
at most thirteen such points, and hence at most thirteen selected
challenge labels. This counts all directions in the finite chart at
once and remains valid in small characteristic. Infinity was counted
separately.

The exact verifier checks the pair-price partitions and all five
zero-set sizes on explicit three-head configurations over `F_65537`.
Lean checks the resulting 63 and 66 integer bounds; the affine-line
extraction and the preceding case split remain written.

## The adjacent nine-error bound

Now each witness has at least seven hits. The head capacities become
`r(c)=floor((16−c)/max(1,7−c))`; at cores `4,5,6,7` they are `4,5,10,9`.
For a full seven-hit witness:

- A six-core is unique and leaves only four-hit heads. Its cost is at
  least `15/10+20/4=13/2`.
- Without a six-core, there are at most three five-cores: their two-site
  complements in the seven-set are pairwise disjoint. The cost is at
  least `5n₅/5+(35−5n₅)/4≥8`.

Every longer witness costs at least eight. At eight hits use the cases
largest core seven, six, or at most five, which give respectively
`35/9+35/4`, `15/10+55/5`, and `70/5`. At nine or more hits the uniform
capacity ten suffices.

If `Q₆` counts selected seven-hit witnesses using a six-core, then

```
8M₉−(3/2)Q₆ ≤1820,  or  16M₉≤3640+3Q₆.
```

The existing [six-hit census](six-hit-census.md) bounds the number of
joint cubic heads with at least six hits by 21, also for pairs of rows
(by scalar packing over a rational function field). Each exact six-core
has at most ten labels. Thus `Q₆≤210`, proving `M₉≤266` under that
census's stated characteristic guard. This proof uses its upper theorem;
it does not infer the bound from the known 21-word example.

At ten errors, the [common-product construction](shared-circuit-price.md#proving-strict-failure-one-step-later)
gives 504 bad labels. Among the six-subsets of `μ₁₆`, the product fibers
have sizes 497 and 504 on even and odd exponent sums respectively:
`(binom(16,6)+binom(8,3))/16=504`. The exact verifier independently
counts all 8,008 subsets. A point outside the grid separating the 504
associated degree-at-most-four polynomials exists when
`q>16+4 binom(504,2)=507040`. Divided differences at that point are cubic
MCA decoders, and the reciprocal direction cannot jointly interpolate
on six sites. Every prize field in the budget window easily satisfies
this size inequality. Therefore `M₉≤266≤B<504≤M₁₀` proves the new exact
threshold interval, including its strict real-radius boundary.

## Validation and the remaining gap

```sh
ulimit -v 8388608
python3 -B scripts/probes/probe_sixteen_cubic_all_directions.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SixteenCubicDirectionPrices.lean
```

The new verifier uses exact integers and fractions, with no optimization
solver in its replay. It enumerates every four-anchor interpolant for
controls in characteristics 17, 19 and 97 on arbitrary distinct sites,
including nine-site joint cores. Additional collinear-triple quartets
in characteristics 17, 97 and 65537 exercise the transverse-fourth case,
including triple intersections with that fourth core. It also reconstructs the cyclotomic
29-label witness and checks its entire projective census and invoice.
These finite controls test the implementation; the characteristic-free
upper proof comes from the explicit arguments above. The reused 21-head
census has its own reproduction commands and was not rerun here.

All fourteen new Lean axiom audits use only `propext`, `Classical.choice`,
and `Quot.sound`. No admission or `native_decide` is used. The finite
stencil is kernel checked, but the geometric-to-MCA assembly is not.

The main unresolved step is now concrete. To improve the 92 bound one
must tighten the weak-head charge, or bound outsiders in configurations
with only one, two or three seven-cores. The three-head constant-direction
sector is now capped at 72 as well. The 29-label example has three
seven-cores and 27 selected eight-hit witnesses on them; it attains the
full allowance `Q=27`, so merely lowering that allowance is false.
Its total anchor invoice is only `1400/3`, far below 1820. The large gap
is in unused anchor capacity and compatibility between weak heads, not
in the four-rich-head sectors. Neither the exact value of `M₈` nor
budget 29 is resolved by this work.
