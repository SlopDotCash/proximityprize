# A coupled Gram bound of 71 for cubic MCA on sixteen sites

For every field, every injective sixteen-site evaluation domain, and every
received pair, at most **71 projective MCA-bad labels** admit a nonjoint
polynomial decoder of degree below four at eight errors. All decoders and
full supports of sizes eight through sixteen are included. Generic
scalarization gives the same bound at every positive interleaving width.

This **written proof** improves the [saturation bound of 75](sixteen-cubic-saturated-overlap.md).
Together with the [29-label construction](sixteen-cubic-double-extra.md),
it gives **29 ≤ M₈ ≤ 71** on smooth
sixteen-site domains in characteristic zero or above 113 (and in the
construction's other permitted characteristics). The upper bound itself
has no characteristic or smoothness assumption.

The [exact verifier](../../../scripts/probes/probe_sixteen_cubic_coupled_gram.py)
uses rational arithmetic, exhaustive finite certificates and independent
literal-subset checks. The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/SixteenCubicCoupledGram.lean)
checks kernel algebra, the numerical incidence obstruction, negative-charge
accounting, conditional certificate inequalities and cutoff implications.
It does **not** formalize the full geometric extraction or global MCA theorem.

## 1. Full supports and the revised kernel

Use the head extraction and full-support convention of
[sixteen-cubic-saturated-overlap.md](sixteen-cubic-saturated-overlap.md).
Choose one decoder and its full agreement set E for each distinct projective
label. A head is a pair of cubics interpolating both received rows on four
sites; its full joint agreement set is its core. Distinct heads have core
intersection at most three. If two selected supports meet in at least four
sites, their intersection is the full core obtained by solving their two
independent section equations.

A weak family has no rich head (core size at least seven) obtained from four
sites of any selected support. This includes all outsiders after removing
sections of every rich head. We first prove a bound for any such family.

For eight-subsets S,T, put t=|S∩T| and

```
F(t) = 15(t-4)(t-1)(11t-18)/944
     = 1 + (10905/1534)g₁(t) + 14g₂(t) + (6930/767)g₃(t),
g₁(t) = (t-4)/4,
g₂(t) = (15t²-120t+224)/224,
g₃(t) = (t-4)(13t²-104t+168)/672.
```

The g kernels have the ordered-disjoint-pair Euclidean Gram realization
in the [overlap proof](sixteen-cubic-overlap.md). All coefficients
are positive, and the constant feature is one. Relevant values are

| t | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| F(t) | −135/118 | 0 | −15/118 | −225/472 | 0 | 555/236 | 450/59 | 3675/118 |

For a full support E, average the feature over all its eight-subsets. For
m=|E|, n=|E'|, r=|E∩E'|, its Gram product is

```
H(E,E') = Σ(j=0..3) ΔʲF(0) binom(r,j)
                         binom(8,j)/binom(m,j) · binom(8,j)/binom(n,j).
```

The energy of M such averaged vectors is at least M². All these features
and energies are rational combinatorial quantities, irrespective of the
characteristic of the original decoding field.

## 2. Two saturated groups force a double negative charge

A six-core with five selected sections is saturated. Its five full
supports are C∪Pᵢ, where the Pᵢ are disjoint pairs partitioning the ten
sites outside C. Different groups have disjoint labels. Every outsider
mark meets C in at most three sites, since four hits would force its decoder
to be a section of the head. If an outsider mark meets C in three sites,
its counts of empty and full fresh pairs are equal. Thus its three-overlaps
with this group are at least its five-overlaps.

There is a stronger inequality between **two saturated groups**:

```
number of three-overlaps ≥ 2 · number of five-overlaps.             (1)
```

Here all 25 pairs of supports, one from each group, are counted. Write
r=|C∩D|. Necessarily r≤2: if r=3, some fresh pair of C meets D\C, and
its eight-support would have to contain C∪D, which has nine sites.

* If r=0, an intersection of size five is impossible. For fresh pairs
  P,Q, write a=|P∩D|, b=|Q∩C| and q for their intersection outside C∪D.
  The support intersection is a+b+q. If a or b is two its pair has no
  exterior site; otherwise a,b≤1 and q≤2. In either case it is at most four.
* If r=1, let x and y count the fresh pairs lying wholly in the opposite
  core. There are also exactly x and y fresh pairs avoiding that core:
  five pairs contain five opposite-core sites. A five-overlap occurs
  exactly between two wholly contained pairs, giving xy such overlaps.
  A contained pair against an avoiding pair gives a three-overlap in
  each orientation, supplying 2xy distinct three-overlaps.
* If r=2, each fresh pair meets the opposite core at most once. Four
  pairs do so and one avoids it. Their four exterior singleton sites
  form four-subsets A,B of the six sites outside C∪D. Put k=|A∩B|,
  so 2≤k≤4. Exactly k intersections have size five. There are 2k
  three-overlaps from a singleton pair against the avoiding pair;
  the two avoiding pairs have intersection size k and add one more
  three-overlap when k=3.

The verifier independently enumerates all 6,030 pair-partition cases up
to the evident permutations of the base core, fresh pairs and pair endpoints.
The proof above does not rely on the enumeration.

Let A be the saturated labels and B all other labels. Write K for the
ordered five-overlap count within A, and L for the five-overlap count from
A to B (one orientation). Equation (1) gives at least 2K three-overlaps
inside A. The outside-mark identity gives at least L in each cross
orientation. Averaging preserves both statements for longer B supports.
Their contribution is therefore at most

```
F(5)(K+2L)+F(3)(2K+2L)
  = (F(5)+2F(3))(K+L) + F(5)L.                         (2)
```

Keep the final term in B's usual positive row invoice. Thus saturated rows
can be charged F(5)+2F(3)=165/118 per five-overlap. This uses both cross
orientations; dropping the negative terms on B would lose the improvement.

## 3. Row bounds, including mixed lengths

The local packing argument applies to the new positive prices.
A full eight-support has at most one six-core and, when it has one, at
most four five-cores, each with at most two other selected sections. With
no six-core it has at most sixteen five-overlap neighbors. A saturated
row has four six-overlap neighbors. Consequently, after (2),

```
U := F(8)+3F(6)+8F(5)
   = F(8)+4F(6)+8(F(5)+2F(3)) = 8595/118.
W := F(8)+16F(5) = 8115/118.
```

Every row is at most U; a short row with no six-core, or a six-core having
at most three selected sections, is at most W.

Longer rows reserve their actual fresh-site costs. For full length m=9,10,
the diagonal plus positive off-diagonal charge is at most

```
H(m,m,m) + max(3F(6)+10F(5), 20F(5)).
```

For m≥11 it is at most `H(m,m,m)+max(2F(6)+8F(5),16F(5))`.
The maximum over m≥9 is **23185/354 < 66**, attained by the displayed
upper invoice at m=9. These bounds use the marked-six-core coloring
argument in [the saturation proof](sixteen-cubic-saturated-overlap.md); all 271 triple packings and their colorings
are replayed with the revised prices.

A short row on a six-core with exactly four selected sections might have
a longer section among its three neighbors. This case must not be counted
as four short sections. The longer neighbor has size nine or ten, by fresh
site capacity. Its averaged six-overlap costs at most

```
H(8,9,6) = (2F(5)+F(6))/3,
```

and size ten costs less. The reduction from F(6) is at least **415/118**.
Thus this mixed short row is at most

```
V := U-415/118 = 8180/118.
```

In particular W<V<U. This explicit averaging is essential near the final
integer cutoff.

## 4. Twelve critical six-cores are impossible

Call a six-core critical if at least four of its selected supports have
full size **exactly eight**. Its four disjoint fresh pairs cover eight of
the ten outside sites. Any other six-core meets it in at most two sites:
if their intersection had size three, one of its remaining three sites
would belong to a covered fresh pair. The corresponding eight-support
would then have to contain both cores, a union of size nine.

Suppose twelve critical cores existed. Let e be their total pair deficit
`Σ(i<j)(2-|Cᵢ∩Cⱼ|)`, and D the number of deficient pairs (intersection
zero or one). For the sixteen site degrees dₓ,

```
Σ dₓ=72,          Σ dₓ²=336-2e ≥ 328.
```

The last inequality is integer balancing: eight fours and eight fives
minimize the squares. Hence D≤e≤4. Also

```
Σ (dₓ-4)(dₓ-5)=8-2e ≤ 8.
```

Each summand is a nonnegative integer. Every degree is at least two, and
two distinct sites cannot both have degree two. Therefore **dₓ+dᵧ≥5**
for every pair of distinct sites.

For each site pair let cₓᵧ be its codegree, the number of cores containing
both sites. Double counting gives

```
Σ cₓᵧ = 12·binom(6,2)=180,
Σ binom(cₓᵧ,2)=66-D.
```

Therefore

```
Σ (cₓᵧ-1)(cₓᵧ-2)/2 = 6-D.
```

Every term is nonnegative for an integer codegree. A zero-codegree pair
contributes one, so their number Z is at most 6-D.

At least 12-2D cores are unaffected, meeting every other core in two
sites. Each of their four fresh pairs has zero codegree: if another core
contained that pair, its intersection with the corresponding support
would be at least four, forcing a six-core into that eight-support along
with the original core. Their union has ten sites, a contradiction.

A zero-codegree pair is outside exactly `12-dₓ-dᵧ≤7` cores. Counting
incidences of unaffected cores and their fresh pairs now yields

```
4(12-2D) ≤ 7Z ≤ 7(6-D),
```

which implies D≥6, contradicting D≤4. Thus there are at most **eleven
critical cores**. Their short-support groups are label-disjoint, so their
total label mass C is at most **55**.

## 5. The weak-family cap is 71

If every support is short, noncritical rows have bound W, giving

```
118·energy ≤ 8115M+480C ≤ 8115M+26400.
```

If there are L≥1 longer supports, the noncritical short bound is V and
each long row is at most 66. Hence

```
118·energy ≤ 8180M+415C-392L ≤ 8180M+22825-392.
```

Both contradict `M²≤energy` when M≥72. At M=72, the right sides are
610680 and 611393, respectively, while `118M²=611712`; the separation
increases thereafter. Thus **every weak family has at most 71 labels**.
The simpler bound `energy≤(8595/118)M` remains useful for conditioning.

## 6. Rich heads and the global theorem

Use the orbit-test construction from [the saturation proof](sixteen-cubic-saturated-overlap.md), with
the new kernel. For a test mixture w, let a be its minimum inner product
against any eligible eight-mark and b its squared norm. Exact rational
Cauchy gives `energy≥(a²/b)M²`. Eligibility means meeting each marked
seven-core in at most three sites. Longer supports are averaged over
eligible eight-marks, so the same bound applies to them.

The first five mixtures are exactly the integer mixtures; only
the kernel changes. The following lower bounds pass both hypergeometric
and independent literal-subset replay:

| Marked cores / membership cells | a | b | Certified a²/b |
|---|---:|---:|---:|
| one: (9,7) | 179713/154875 | 2876334883/2478000000 | 29/25 |
| two, intersection 0 | 13089/5782 | 13089/5782 | 7/5 |
| two, intersection 1 | 11173637/7080000 | 89439666043/56640000000 | 7/5 |
| two, intersection 2 | 133931721/94400000 | 1339583904157/944000000000 | 7/5 |
| two, intersection 3 | 12686013/9440000 | 126935200743/94400000000 | 4/3 |
| constant triple: (4,1,1,3,1,3,3,0) | 37648495/23600472 | 7529870937895/4720188801888 | 159/100 |

The final mixture has seven nonzero integer weights, explicitly recorded
as `THREE` in the verifier. All 61 eligible population types are checked.

One rich head leaves at most 62 outsiders, plus at most nine head sections:
**71**. For two rich heads with marked intersection at most two, there are
at most 52 outsiders, plus eighteen sections: **70**. At intersection
three there are at most 54 outsiders. The two heads differ by a constant
vector times the common cubic vanisher; annihilating this vector gives
one common projective section. It agrees on the union of their cores,
which has at least eleven sites, so is counted in both heads' bad labels.
This common section is nonjoint: a joint fit on that union would agree
with both distinct heads on at least seven sites, forcing the heads equal.
Their union of sections therefore has at most seventeen labels: **71**.

Three noncollinear rich heads, or three collinear heads with nonconstant
reduced direction, already have cap **71** by the
[anchored-price proof](sixteen-cubic-anchored-prices.md).

For a constant-direction triple normalize the heads to `(Aᵢ,0)` and let
v be the full zero-set size of the second row. If all rich heads are on
this line and v≥13, the bound is at most **66**. At v=12 the three
cores necessarily have size seven: three double blocks of size three and
three private sites. They supply at most twelve finite labels and one
common infinite label, hence thirteen in all. There cannot be a fourth
rich head on the same line: a new scalar cubic with seven hits would have
core-weighted incidence at least `14-3=11`, but at most nine.

Any rich head off this line has a nonzero second cubic, hence at most
three hits among these twelve zero-row sites. It must contain all four
exterior sites and is unique by interpolation. Its core has exactly seven
sites and it supplies at most nine labels. Removing every rich section
thus leaves a weak family eligible for the final conditioner: at most
45 outsiders. This gives **58** without a transverse head and **67** with
one. The rigid collinear-triple/transverse-fourth configuration in the
four-head proof always has exactly this twelve-site zero set.

Finally, a noncollinear quartet with every triple noncollinear has
cap **45**. A noncollinear quartet with a collinear triple is the just-treated
constant triple and transverse head. Four or more collinear heads with
nonconstant reduced direction have cap **19**. These cases exhaust
all rich-head configurations and prove the unrestricted **M₈≤71**.

## 7. Checks, threshold meaning and remaining obstacles

Run the following commands from the repository root.
```sh
ulimit -v 8388608
python3 -B scripts/probes/probe_sixteen_cubic_coupled_gram.py
python3 -B scripts/probes/probe_sixteen_cubic_overlap.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SixteenCubicCoupledGram.lean
```

The new replay checks all pair partitions, local colorings, twelve-core
degree histograms and six conditional Gram certificates. Full four-anchor
censuses over characteristics 17,19,97,65537 check random received pairs,
five-section and four-section six-cores, and mixed full lengths `(8,8,9,9)`
and `(8,8,8,10)`. These finite-field controls are regression tests, not
characteristic transfer. The 29-label control is retained separately.
All eighteen new Lean theorem audits use only `propext`, `Classical.choice`,
and `Quot.sound`.

At tolerance 2⁻¹²⁸, eligible smooth-field budgets **71–74** are newly safe
through eight errors. The [504-label construction](sixteen-cubic-all-directions.md#the-adjacent-nine-error-bound) at ten errors
places their first failure in **{9,10}**; no exact classification is claimed.
The [conditional M₉≤266 result](sixteen-cubic-all-directions.md) and all prior exact first-failure statements are
unchanged. No named-prime production-length, BLS-to-256-bit production or
list-decoding endpoint changes.

The complete geometric extraction, ordered-pair Gram realization, orbit
sums, incidence double counts, scalarization and rich-head case split remain
written mathematics. Lean verifies the stated algebraic and numerical
components, not an end-to-end theorem about the actual MCA definition.
No 30-label construction was found. Exact M₈, budget 29 and the unrestricted
M₉ classification remain open. Further reduction needs stronger geometry
of the remaining four/five-section core families or an improved conditional
bound; the present row inequalities do not exclude 71 labels.
