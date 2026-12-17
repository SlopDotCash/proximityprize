# A universal bound of 75 for cubic MCA on sixteen sites

The [coupled Gram argument](sixteen-cubic-coupled-gram.md) strengthens the
unrestricted eight-error bound to **71**. It uses the conditioning
argument and improves the saturation estimate below.

For **every field**, every injective sixteen-site domain, and every received
pair, there are at most **75 projective MCA-bad labels at eight errors** for
polynomials of degree below four. All decoders, longer agreement supports,
and the infinite challenge are included. Generic scalarization transfers
the bound to every positive interleaving width.

This improves the 84 bound. Together with the [29-label construction](sixteen-cubic-double-extra.md),
**29 ≤ M₈ ≤ 75** on smooth sixteen-site cosets in characteristic zero or
above 113, and in the construction's additional permitted characteristics.
The upper bound has no characteristic restriction. Exact M₈ and budget 29
remain open; this work does not supply a 30-label construction.

The key new result concerns a six-site joint head with five selected bad
sections. Its five fresh pairs partition the ten remaining sites. Five-site
overlaps with this group force balancing three-site overlaps, whose kernel
price is negative. Furthermore, **at most twelve six-site heads can be
saturated in this way**. This last statement follows from a discrete
incidence-moment obstruction, including the compatibility of the fresh pairs.

The theorem is written mathematics with exact certificates. The
[Lean module](../../../ArkLib/Research/ProximityGap/Frontier/SixteenCubicSaturatedOverlap.lean)
checks finite Gram Cauchy, the fresh-pair balance, the moment inequalities,
the numerical orbit certificates and their consequences. The geometric
extraction, incidence identities, orbit sums and global MCA assembly remain
written. The [replay](../../../scripts/probes/probe_sixteen_cubic_saturated_overlap.py)
uses exact integers and fractions, with no optimizer or floating point.

## 1. Full supports and the weak-family hypothesis

Select one decoding cubic and its **full** agreement support E for each bad
projective label. Every support has size at least eight and is nonjoint.
A pair of cubics interpolating both received rows on four sites is a head;
its full joint agreement set is its core. Distinct heads meet in at most
three core sites. Interpolating a head on four sites of a selected support
makes that decoder its section, so its full core lies inside the support.
Two selected supports meeting on at least four sites have intersection
exactly the full core obtained by solving their two independent homogeneous
section equations.

We first bound a **weak family**: every head obtained from four sites of
any of its selected full supports has core size at most six. This is the
whole family when there is no rich head (a head with at least seven sites).
It also applies to the outsider family after removing all selected sections
of rich heads. It does not require every head of the received pair to be weak.

For a head of core size c, distinct selected sections have disjoint fresh
hits outside the core. A selected support of size m has already used m-c
fresh sites. Thus, besides that support, a six-core has at most
`floor((16-m)/2)` sections and a five-core has at most
`floor((16-m)/3)` sections. This reservation of the longer support's fresh
sites is essential; the old capacity bound counted all sections uniformly.

## 2. Average eight-site marks, retaining longer decoders

Use the positive kernel

```
F(t) = 3(t-4)(t-2)(t-1)/16
     = 1+(177/26)g₁(t)+14g₂(t)+(126/13)g₃(t).
```

The three g kernels have the explicit ordered-disjoint-pair Gram realization
in [the overlap note](sixteen-cubic-overlap.md). Consequently F has Euclidean
feature vectors with a constant coordinate 1. Its nonzero relevant values are

```
F(0)=-3/2, F(3)=-3/8, F(5)=9/4, F(6)=15/2, F(8)=63/2.
```

For a full support E, average the feature vectors of **all** its eight-subsets.
Let H(E,E') be the resulting Gram product. If m=|E|, n=|E'| and r=|E∩E'|,
then, writing Δ for the forward difference,

```
H(E,E') = Σ_{j=0}³ ΔʲF(0) binom(r,j)
                         binom(8,j)/binom(m,j) · binom(8,j)/binom(n,j).
```

Indeed the expectation of `binom(|S∩T|,j)` is the indicated product for
independent uniform marks S⊂E and T⊂E'. The constant coordinate remains 1.
For M selected labels the total Gram energy therefore satisfies `M²≤energy`.

The diagonal H(E,E), by full size m=8,...,16, is exactly

| m | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| H(E,E) | 63/2 | 37/2 | 341/30 | 159/22 | 519/110 | 899/286 | 387/182 | 189/130 | 1 |

In particular every longer diagonal is at most 37/2. The replay independently
checks these values by hypergeometric intersection sums. No support is being
replaced by a shorter full support: its entire core and fresh-site costs
continue to be used in the following estimates.

## 3. Local positive charges after marking

Fix an eight-mark S of a full support E of size m. Only other marks with
intersection five or six have positive F-price. Their underlying full joint
cores have size five or six.

There is at most one six-core wholly inside S. Each other relevant core
meets S in five sites; the complementary triples in S meet pairwise in at
most one point. Such a triple packing on eight sites has at most eight
members: each point belongs to at most three triples. If an internal
six-core C exists, all these complementary triples lie in C, so there
are at most four. These are the same elementary triple-packing bounds as
in [the overlap argument](sixteen-cubic-overlap.md).

A six-core meeting S in five sites has a unique sixth site in E\S. Two
such cores using the same sixth site have complementary triples disjoint:
their marked five-sets must intersect in at most two sites. This supplies
the extra constraint needed for longer supports.

For m=9 or 10, six-cores have at most three other sections and five-cores
at most two. If there is no internal six-core, there are at most
`2(m-8)≤4` marked-five cores of size six, since each omitted site labels
at most two disjoint triples on eight sites. The total positive charge is
at most `36+(9/4)·4=45`.

If there is an internal six-core, its charge is at most `(15/2)·3=45/2`.
The remaining triples lie on its six sites. A packing there has at most
four triples. If two are disjoint, no third is possible; otherwise at
most one six-core uses each omitted site, giving at most two such cores.
The remaining charge is at most `(9/4)(3·2+2·2)=45/2`. Thus 45 still bounds
the full positive off-diagonal row. The replay exhausts all **271** triple
packings on six sites and their one- and two-site colorings.

For m≥11 the two remaining-section bounds are at most two and one.
An internal six-core plus four marked-five cores costs at most
`15+4·(9/2)=33`; with no internal six-core the cost is at most
`8·(9/2)=36`. Hence every longer row has diagonal plus positive charges
at most `37/2+45=127/2<72`. These estimates hold for every choice of all
other marks, and therefore after averaging.

For a full eight-support, if its six-core has at most four selected sections,
that core contributes at most `(15/2)·3`, and its at most four five-cores
contribute at most `(9/4)·8`. The row is at most 72. If there is no six-core,
the old sixteen-neighbor bound gives at most `63/2+36=135/2<72`.

The only remaining rows are those on saturated six-cores with **five**
selected sections. All five supports must have size exactly eight: a longer
one would spend at least three fresh sites, leaving insufficient room for
four further two-site fresh sets. Their supports are C∪P₁,...,C∪P₅, where
C has size six and the five disjoint pairs Pᵢ partition the other ten sites.
An eight-support cannot contain two different six-cores. Thus these groups
are disjoint as families of selected labels.

## 4. Saturation forces a negative overlap charge

Take any mark T of a selected label outside one saturated group. It meets
the group's six-core C in at most three sites. Otherwise its decoder would
be a section of that head, and it would have to be another group member;
the five sections have already exhausted the fresh sites.

Write c=|T∩C|≤3, and let n₀,n₁,n₂ count the fresh pairs meeting T in zero,
one and two sites. Then

```
n₀+n₁+n₂=5,       c+n₁+2n₂=8.
```

If c=3, these equations give n₀=n₂: every five-site intersection with a
group member is balanced by a three-site intersection. If c≤2, a five-site
intersection is impossible. Within the group all distinct intersections
are six. Hence, summed over all labels and all saturated groups,

```
N₃(toward saturated labels) ≥ N₅(toward saturated labels).
```

The same inequality holds for the averaged marks. Use these three-site
negative terms to reduce the coefficient of five-overlaps toward saturated
labels from 9/4 to **15/8**. A saturated row has four six-overlaps and at
most eight five-overlaps. The latter are from at most four local five-cores,
each having at most two other sections. Its charged row is at most

```
63/2 + (15/2)·4 + (15/8)·8 = 153/2.
```

All nonsaturated rows remain at most 72, including longer supports. If A is
the number of labels in saturated groups, we have proved

```
M² ≤ energy ≤ 72 M + (9/2) A ≤ (153/2) M.             (1)
```

This improves the old treatment that dropped every negative overlap price.
It uses compatibility across an entire saturated head, not merely a bound
on each label's overlap populations.

## 5. Thirteen saturated heads are impossible

Suppose thirteen saturated six-cores C₁,...,C₁₃ existed. Any two meet in
at most **two** sites. They already meet in at most three by cubic uniqueness.
If they met in three, choose a site of Cⱼ\Cᵢ and the fresh pair of Cᵢ
containing it. The corresponding eight-support meets Cⱼ in at least four
sites, so its decoder is also a section of head j. It must contain all of
Cⱼ, contradicting `|Cᵢ∪Cⱼ|=9>8`.

Let dₓ be the number of these thirteen cores containing site x and set
`e=Σ_{i<j}(2-|Cᵢ∩Cⱼ|)`. The two incidence moments are

```
Σ dₓ=78,          Σ dₓ²=390-2e.
```

Integer balancing on sixteen sites gives `Σdₓ²≥382` (fourteen fives and
two fours), hence e≤4. Also

```
Σ (dₓ-5)(dₓ-6)=12-2e.                               (2)
```

Every term is nonnegative for an integer degree. Call a site low when
its degree is at most four, and let L be the number of low sites. Then

```
L≤6-e,          Σ_{low} dₓ ≥ 5L-6+e.                (3)
```

Here a low site spends at least two units of (2), and more precisely
`(5-d)(6-d)≥2(5-d)`.

**Every pair contained in none of the thirteen cores has a low endpoint.**
To prove this, suppose two such sites have degrees a,b≥5. Let B be the
13-by-16 incidence matrix, and let x,y be their disjoint 0–1 incidence
columns. Put z=bx-ay. Then `Σz=0` and `Σz²=ab(a+b)`. The row Gram matrix
has diagonal six and off-diagonal `2-δᵢⱼ`, where δ≥0 and
`Σ_{i<j}δᵢⱼ=e`. Thus

```
||Bᵀz||² ≤ 4ab(a+b)+2ab e.
```

The two chosen coordinates of Bᵀz are ab and -ab, so its squared norm
is at least `2a²b²`. Consequently `ab≤2(a+b)+e`, impossible for a,b≥5
and e≤4, because `ab-2a-2b≥5`. All norms and squares here are of integer
incidence vectors; this is independent of the original field characteristic.

Call a core unaffected if it meets every other core in exactly two sites.
There are at least `13-2e≥5` unaffected cores. For such a core C, each of
its five fresh pairs is contained in **none** of the thirteen cores. Indeed
if another core contained both endpoints, its intersection with the
corresponding selected eight-support would have size four. Section
uniqueness would force its full six-core into that support, but its union
with C has ten sites. Therefore the five disjoint fresh pairs each require
a low endpoint. Every unaffected core omits at least five low sites.

There are now only three cases:

* If e≥2, (3) gives L≤4, contradicting five disjoint low endpoints.
* If e=1, L=5. All eleven unaffected cores avoid all five low sites.
  Every low degree is therefore at most two, so these five sites spend
  at least `5·12=60` units in (2), whose total is only ten.
* If e=0, all thirteen cores are unaffected. Thus
  `Σ_low dₓ≤13(L-5)`. Together with (3) this is impossible for 5≤L≤6:
  `5L-6>13(L-5)`.

This excludes thirteen saturated heads, including any thirteen chosen from
a larger family. Therefore A≤60. Inserting this in (1) gives

```
M² ≤ 72M+270,
```

and hence **M≤75** for every weak family. At M=76 the two sides are 5776
and 5742. The integer replay enumerates every degree histogram allowed by
the two moment equations: there are respectively 6,3,2,2,1 for e=0,...,4.
It independently checks the three contradictions. We do not assert that
twelve saturated heads are realizable; the argument is an exclusion above
that number.

## 6. One and two rich heads: exact conditional Gram tests

The rich-sector bounds already cover three or more rich heads by 72.
For exactly one or two, remove all selected rich sections; at most nine
labels per rich head have been removed. The remaining weak family meets
each marked seven-core in at most three sites.

Average F-features over the permutations within the cells cut out by the
marked cores. For cell sizes d and eight-set population types u,v, the orbit
kernel K(u,v) is the expectation of F of their intersection; in each cell
of size n with populations a,b the intersection distribution is
`binom(a,i)binom(n-a,b-i)/binom(n,b)`. Multiply these distributions over cells.
This formula is exact and makes no field assumption.

Choose a positive rational mixture x of orbit features, set
`a=min_u (Kx)_u` over all allowed types, and `b=xᵀKx`. Gram Cauchy implies
`energy ≥ (a²/b) M²`. The following literal mixtures give `a²/b≥23/20`
for one core and `a²/b≥4/3` for two. Type vectors are in binary cell-mask
order, with the outside cell first. Listed weights are normalized by their
sum; unlisted types have zero weight.

| Cells | Nonzero type weights |
|---|---|
| (9,7) | (5,3):991; (8,0):9 |
| (2,7,7,0) | (2,3,3,0):10000 |
| (3,6,6,1) | (2,3,3,0):8013; (3,2,2,1):1987 |
| (4,5,5,2) | (2,3,3,0):4081; (3,2,2,1):5775; (4,1,1,2):144 |
| (5,4,4,3) | (2,3,3,0):1163; (3,2,2,1):6924; (4,1,1,2):1740; (5,0,3,0):86; (5,3,0,0):87 |

The four two-core rows cover intersections zero through three. The numbers
of admissible types in the five rows are 4,1,4,10,20. The verifier computes
every relevant orbit entry by rational hypergeometric convolution and
independently by summing all literal eight-subsets of each used orbit.
The exact minima a and squared norms b are also recorded in the replay
output. Lean verifies the five final rational inequalities and the Cauchy
transfer implication; computing the orbit sums remains outside Lean.

Combining these energy floors with the universal ceiling in (1) gives
at most **66 outsiders** for one rich head and **57** for two. Adding the
removed rich sections gives at most **75 labels** in either case.

## 7. Global statement, threshold meaning, and checks

The final exhaustive sector bounds are:

| Number and geometry of rich heads | Label bound |
|---|---:|
| None | 75, new saturated-overlap proof |
| Exactly one | 66+9=75, new conditional Gram test |
| Exactly two | 57+18=75, new conditional Gram test |
| Three, noncollinear or nonconstant direction | 71 |
| Three, constant direction | 72 |
| At least four, noncollinear quartet | 72 |
| At least four, all collinear, nonconstant direction | 19 |
| At least four, all collinear, constant direction | 66 |

The results are in [the anchored-price note](sixteen-cubic-anchored-prices.md)
and its cited predecessors. Thus every field and every injective domain are
covered; no characteristic-zero transfer or small-prime extrapolation is used.
For vector rows, generic scalarization over a rational function field
preserves interpolation, jointness and bad labels, proving the bound at
every positive width. The scalar proof is valid over that field as well.

At tolerance 2⁻¹²⁸, budgets **75 through 83** are newly safe through eight
errors on every eligible smooth length-sixteen field. The 504-label
ten-error construction places their first failure in **{9,10}**. This is
an unconditional safety improvement, not an exact cutoff classification.
M₉≤266 and its arithmetic guard are unchanged. No length-2³⁰ named-prime,
BLS-to-256-bit production cutoff, or list-decoding endpoint is changed.

Run the following commands from the repository root.
```sh
ulimit -v 8388608
python3 -B scripts/probes/probe_sixteen_cubic_saturated_overlap.py
python3 -B scripts/probes/probe_sixteen_cubic_overlap.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SixteenCubicSaturatedOverlap.lean
```

The finite-field controls enumerate all four-anchor heads and all projective
residual labels in characteristics 17,19,97 and 65537. A constructed saturated
six-core has five fresh-pair sections. Further controls retain full agreement
sizes nine through fifteen and check the exact averaged Gram energy. These
are implementation controls, not proofs of the universal quantifiers. The
second command also replays the 29-label example and confirms its
seven-site rich heads; it is outside the weak-family hypothesis.
All fifteen new Lean theorem audits permit only `propext`, `Classical.choice`
and `Quot.sound`. No admission, new axiom or `native_decide` is used.

The surviving obstruction is more specific than before: many labels require
compatible weak cubic heads, and saturation cannot be treated as independent
local capacity. The twelve-head exclusion threshold is not an attainment
claim. The older 30-hyperplane abstract overlap family is still not a cubic
MCA witness. Neither it nor the local moment certificates settle budget 29.

## 8. A boundary test for proposed dense six-core arrangements

The sixteen translates of `q(x)=x₁x₂+x₃x₄=1` in the additive space `F₂⁴`
are six-subsets of sixteen sites, with every pair intersecting in exactly
two sites. This is a standard 2-(16,6,2) Menon design. It supplies a useful
countermodel to treating the pairwise root bound as the whole geometry.

For any chosen subfamily, draw an edge between two sites exactly when no
chosen core contains both. If all the chosen cores were saturated, the
complement of **each** core would have a perfect matching in this graph,
by the unaffected-core argument in section 5. An exact subset recursion
checks every complement matching: **all 11,440 seven-core subfamilies fail**.
The property is inherited by subfamilies, so larger choices fail as well.
Among the 8,008 six-core subfamilies, exactly **448** pass this necessary
test; one has translation indices `(0,1,2,4,8,15)` in binary order.

Thus at most six cores from this entire design can be simultaneously
saturated. Passing the matching test at six does not construct received
rows, decoding cubics or distinct challenge values. This is an exact
reusable obstruction to a dense incidence-design route, not a lower MCA
witness and not a universal six-head cap. The general cap proved above
remains twelve. The final replay independently enumerates all 945 perfect matchings of
each ten-site complement, records which blocks forbid each matching, and
compares both implementations on all 19,448 subfamilies. It uses neither a
matching solver nor floating point.
