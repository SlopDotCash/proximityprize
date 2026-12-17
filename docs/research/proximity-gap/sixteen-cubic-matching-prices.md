# A bound of 68 for cubic MCA on sixteen roots

The [minor ideals and ratio census](sixteen-cubic-rank-ideals.md)
extend the local seven-cubic bound to every characteristic except
three and the global 68 bound to every characteristic except
3, 7, 17 and 31. No extension-degree assumption is needed.

On every smooth sixteen-site coset in characteristic zero or characteristic
**p > 2^80**, at every positive interleaving width, at most **68 projective
MCA-bad labels** have a nonjoint decoder of degree below four at eight
errors. More generally the sufficient guard is **p^b > 2^160**, where
`b=|⟨p,−1⟩ in (Z/16Z)×|`. All decoders and full agreement supports of sizes
eight through sixteen are included. The field may be an arbitrary extension.

This **computer-assisted written theorem** improves the
[unrestricted bound of 71](sixteen-cubic-coupled-gram.md) in the stated
characteristic range. The old bound 71 remains valid on arbitrary injected
domains and in all characteristics. Together with the
[29-label construction](sixteen-cubic-double-extra.md), the new result gives
**29 ≤ M₈ ≤ 68** in the new theorem's range. The exact value remains open.

The [exact verifier](../../../scripts/probes/probe_sixteen_cubic_matching_prices.py)
checks complete finite rank and matching certificates, with independent
arithmetic implementations. The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/SixteenCubicMatchingPrices.lean)
proves the incidence-moment inequality, kernel algebra and numerical
cutoffs. The rank computation, characteristic transfer, geometric extraction
and global MCA assembly remain outside Lean.

## 1. Two local certificates and their characteristic transfer

Normalize the coset to μ₁₆ and write its generator as z. Subtracting a
cubic interpolant and taking an independent constant projection of the two
rows turns the local heads on a selected decoder's support into ordinary
scalar cubic interpolants. We retain the full-support convention from the
[overlap proof](sixteen-cubic-overlap.md): a head found on four sites of a
selected support has its entire joint core inside that support.

### Eight five-cores cannot fit in an eight-support

Distinct five-cores in an eight-set have intersection at most three.
Their complementary triples therefore meet pairwise in at most one site.
There are at most eight such triples, because each site has degree at most
three. If there are eight, every site has degree exactly three.

The verifier enumerates all **840** labeled eight-triple packings. The
recursion takes the least site whose degree is below three and chooses
all remaining triples through it; degree and pair restrictions are checked
before proceeding. Thus it exhausts every packing. An independent enumeration
of the 8! permutations of one resulting packing gives precisely the same
840 families.

For an ordered five-set T, cubic consistency is the equation

```
Σ(i in T) (-1)^position(i) Vandermonde(T\{i}) · w(i) = 0.
```

On an eight-set E, subtract the cubic through its first four sites. The
remaining four values are the only unknowns. For each packing the eight
consistency rows, restricted to those four columns, have rank four at
`P=65537`, with `z=3^4096`. There are **440** dihedral orbits of eight-sets,
covering all 12,870 eight-sets. All **369,600** rank tests pass. Gaussian
elimination selects four original rows; a separate 24-term determinant
expansion verifies their minor is nonzero. Rotation and inversion preserve
the consistency equations up to nonzero row and column factors, so this
orbit reduction loses no cases.

Here is a uniform transfer, rather than an extrapolation from P. Each
selected minor D is an algebraic integer in Z[z]/(z⁸+1) and is nonzero
because its reduction at P is nonzero. In every complex embedding a
four-root Vandermonde determinant has absolute value at most 16: its four
rows have Euclidean norm two. Hence each restricted consistency row has
norm at most 32, and Hadamard gives

```
|σ(D)| ≤ 32^4 = 2^20,       0 < |Norm(D)| ≤ 2^160.                 (1)
```

Inverting all roots multiplies a cofactor in column i of row T by
`z^(3i-3Σ(j in T)j)`. Consequently inversion multiplies D by a root-of-unity
unit, using separate row and column factors. If D vanished after reduction
at a primitive root in characteristic p, it would vanish at both that
root and its distinct inverse. The multiplication matrix of D on the
integral power basis has nullity at least two modulo p: after extending
the residue field it diagonalizes at the eight distinct roots of X⁸+1.
Smith normal form therefore gives `p² | Norm(D)`. This contradicts (1)
when p > 2^80. More generally Frobenius also preserves vanishing, so the
nullity is at least `b=|⟨p,−1⟩ mod 16|` and `p^b | Norm(D)`. This proves
the stated weaker guard. The argument covers roots lying outside the prime
subfield. In characteristic zero, the original nonzero minors already
suffice.

Thus eight five-cores force the received scalar values on E to be cubic,
contrary to its nonjointness. An eight-support with no six-core has at
most **seven five-cores**, hence at most **fourteen five-overlap neighbors**.

### Matching prices around a six-core

Fix a full six-core C and a short section E=C∪{a,b}. After subtracting
its head and projecting in an independent row direction, the received
values vanish on C and are nonzero at a,b. Any other local five-core is
`T∪{a,b}` for a triple T⊂C. Its cubic is a nonzero multiple of Z_T, so

```
Z_T(a)/Z_T(b) = w(a)/w(b).
```

Define the price of the fresh pair {a,b} as the largest multiplicity among
these twenty locator ratios. This bounds the number of local five-cores
on E. For s disjoint fresh pairs outside C, the exact bounds on the sums
of their prices are

| s | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Price sum | 4 | 7 | 10 | 13 | 15 |

The verifier checks all **280** dihedral six-core orbits, covering all
8,008 six-sets. A dynamic program for partial matchings and an independent
enumeration of all **945** perfect matchings of the ten exterior sites
agree for every core and every s. Every partial matching extends to a
perfect matching, so choosing its s largest edge prices gives the
independent check. The individual bounds are attained in this finite
relaxation; no received pair attaining them simultaneously is asserted.

These computations also transfer uniformly. A cross-multiplied equality
of two ratios is the vanishing of an integral difference of two products
of six chords. Its absolute value in each embedding is at most 128,
so its norm has absolute value at most **2^56**. Any inequality detected
at P proves this difference is nonzero in characteristic zero. Inversion
scales both six-chord products by the same root-of-unity unit: each has
denominator `a³b³·∏(x in T)x·∏(y in U)y`. Frobenius and inversion thus
force `p^b` to divide its norm if it vanishes in characteristic p. This is
impossible under the stated guard, and also whenever p>2^56. Actual ratio
fibers can therefore only split the reference fibers in our stated range.
This proof allows the reference calculation to have extra collisions;
it does not require their absence or a list of exceptional primes.

For geometric context, four compatible triples form a Pasch configuration.
Putting y_x=(x-a)/(x-b), equality of their four triple products forces the
three opposite pairs to have opposite y-values. Conjugating y↦−y gives
an involution that swaps the six core sites and fixes a,b. The established
[dyadic projectivity theorem](six-dyadic-projective-matches.md) makes this
a reciprocal reflection, with b=−a. Two different such fresh pairs would
make a free four-element group act on six sites, which is impossible.
The matching certificate is stronger: it also controls sections with
three local five-cores. This interpretation is not needed to trust the
finite certificate or its norm transfer.

## 2. Eleven critical cores carry at most 48 short sections

This new incidence bound has **no field or smoothness restriction**.
A critical core has at least four selected full supports of size exactly
eight. Its fresh pairs are disjoint. The previous twelve-core exclusion
proves there are at most eleven critical cores and that any two meet
in at most two sites. Different critical groups have disjoint labels.

Suppose there are eleven. Write d_x for the site degrees and
`e=Σ(i<j)(2−|C_i∩C_j|)` for the total pair deficit. Then

```
Σ d_x=66,             Σ d_x²+2e=286.                              (2)
```

At a fixed site of degree d, the d cores through it leave five-site
traces on fifteen sites, with pairwise intersection at most one.
Cauchy gives `(5d)²≤15(d²+4d)`, hence d≤6.

Let c_xy be the number of cores containing the pair {x,y}. At a site
of degree d,

```
Σ(y≠x)c_xy=5d,       Σ(y≠x)binom(c_xy,2)≤binom(d,2).
```

Since `(c−1)(c−2)/2` is a nonnegative integer for every integer c≥0,
the number of zero-codegree neighbors of x is at most
`(d−5)(d−6)/2`. A degree-four site consequently has at most one such
neighbor; degree-five and degree-six sites have none.

Let n_i count sites of degree i, f=n_4 and
`a=11n_0+10n_1+9n_2+8n_3`. Let Z count uses of zero-codegree fresh
pairs across the eleven groups, and C count all their selected short
sections. A low-degree site x can occur in at most 11−d_x such uses,
since it is paired at most once in each core's exterior. Pairs between
two degree-four sites form a matching and are outside exactly three
cores. Counting a vertex cover, and then counting both endpoints, gives

```
2Z≤2a+3f,                    2Z≤a+7f.                           (3)
```

A fresh pair with nonzero codegree lies in another core D. That core
must meet its owner C in at most one site; otherwise four hits force
D⊂C∪P, whereas their union has at least ten sites. For a pair of cores
intersecting in one site, at most two fresh pairs per orientation lie in
the opposite core; for disjoint cores, at most three do. Charging each
nonzero-codegree fresh pair to at least one such incidence gives

```
C−Z≤4D₁+6D₀≤4e,             e=D₁+2D₀.                          (4)
```

A short exact dual finishes the count. Equations (2), the sixteen-site
count and the definition of a give

```
97/2 − (15a/16+7f/4+4e)
  = (615/16)n₀+(173/8)n₁+(141/16)n₂+(9/4)n₆ ≥0.
```

Combining seven eighths of the first bound in (3) with one eighth of the
second, then (4), proves **C≤48**. Lean checks this dual directly;
an independent replay also checks all 27 degree histograms. If there
are at most ten critical cores, their mass is at most fifty. Thus in
all cases the **total critical short-label mass is at most 50**, improving
55 without a characteristic assumption.

## 3. Averaged Gram energy, including every long support

Use the same positive kernels g₁,g₂,g₃ and averaged feature vectors as
in the [coupled Gram proof](sixteen-cubic-coupled-gram.md). The new price is

```
F(t)=(t−4)(t−1)(8t−11)/48
    =1+(1139/156)g₁(t)+14g₂(t)+(112/13)g₃(t).
```

All coefficients are positive. The values at t=0,1,2,3,4,5,6,8 are
`−11/12,0,−5/24,−13/24,0,29/12,185/24,371/12`.
A full support E is represented by the average over **all** its
uniform eight-site marks. Thus M²≤energy for M selected labels, with
no shortening of a full support or loss of its local cores.

Retain the previous double negative charge between saturated five-section
six-core groups. Their five-overlaps cost F(5)+2F(3)=4/3 after accounting
for both cross orientations. Applying the new matching price sums gives

```
four short sections: F(8)+3F(6)+(26/4)F(5)=279/4,
five short sections: F(8)+4F(6)+(30/5)(F(5)+2F(3))=279/4.           (5)
```

These are group-average row bounds. Every five-core has at most two
other selected sections, explaining the factor two on the matching prices.
A short row with no six-core costs at most F(8)+14F(5). A short row whose
six-core has at most three selected sections costs at most
F(8)+2F(6)+8F(5). Both are at most **533/8**.

A four-section six-core that has a longer section has either three short
sections or two. There cannot be just one: three fresh triples and one
fresh pair would already require eleven exterior sites. Each longer
neighbor reduces the six-overlap charge by at least

```
F(6)−H(8,9,6) = (2/3)(F(6)−F(5)) = 127/36.
```

A length-ten neighbor saves more. The matching bounds for three and two
short sections give the respective group-average bounds

```
F(8)+3F(6)+(20/3)F(5)−127/36 = 533/8,
F(8)+3F(6)+7F(5)−2·127/36 < 533/8.                              (6)
```

For longer rows we tighten the old marked-core count only at length nine.
Without an internal six-core, at most two marked-five cores can extend
through the one omitted site, so the positive invoice is at most 18F(5).
With an internal six-core the complementary triples lie on its six sites.
If a pair of triples is disjoint, there are at most two triples altogether;
otherwise only one can use the omitted site. The invoice is therefore
at most 3F(6)+9F(5). At length ten retain the old bound
`max(3F(6)+10F(5),20F(5))`; at greater lengths retain
`max(2F(6)+8F(5),16F(5))`. After adding the actual averaged diagonal,
every longer row costs **less than 64**. The verifier replays all 271
triple packings and the permitted colorings, and all lengths 9 through 16.

Let C be the critical short-label mass. All other rows and short mixed
groups are covered by (6) and the bounds above. Hence

```
8·energy ≤ 533M+25C ≤ 533M+1250.
```

At M=69 this is at most 38,027, whereas 8M²=38,088. The separation
increases for larger M. Thus every weak family has **at most 68 labels**.
The uniform bound `energy≤(279/4)M` also follows from C≤M.

## 4. Rich heads and the global bound

Remove selected sections of all heads with core size at least seven.
The remaining family is weak. Its eight-marks meet every marked rich
seven-core in at most three sites. Reuse the orbit mixtures of the
coupled proof with the new kernel. Their certified lower energy factors
are 5813/5000 for one core, 7/5 for two cores meeting in at most two sites,
and 269/200 for two cores meeting in three sites. The uniform bound above
then gives respectively **59,49,51 outsiders**.

One rich head has at most nine bad sections, giving 68 total. Two rich
heads meeting in at most two marked sites give at most 67. At marked
intersection three their full cores meet exactly there. Their difference
is a constant vector times the common cubic vanisher. The annihilating
projective label is a common nonjoint bad section on their union, so their
union of bad labels has at most seventeen elements. This gives 51+17=68.
This union count is about all bad labels, and does not require the common
section to be the selected decoder for that label.

For three noncollinear heads, use the thirteen existing population types
and their anchor-stencil bounds. Each edge with core intersection three
supplies a common bad label. One such edge saves one from the naive 27;
two or three edges save at least two, even if their common label is the
same. After these savings, only the pattern
`(1,4,4,0,3,1,1,2)` could exceed 68, with 44 outsiders and 25 rich labels.
For that pattern the new six-term orbit mixture in the verifier has
minimum inner product and squared norm

```
a=151127/87264,       b=307842091/177742224,       a²/b≥17/10.
```

It bounds its outsiders by 41. All thirteen total bounds, in the old table's
order, are independently recomputed by the verifier and are at most 68.
The collinear, nonconstant-direction triple is a subset of those population
types. The frozen constant-direction triple/transverse-fourth bound is 67;
the other frozen rich sectors have bounds 66,45 or 19. These cases exhaust
all configurations and prove the global **M₈≤68**.

All six orbit certificates have two exact checks: hypergeometric population
sums and independent literal eight-subset averages. Their rational
inequalities and numerical outsider cutoffs are also checked in Lean.

## 5. Reproduction, budgets and limitations

Run from the repository root:

```sh
ulimit -v 8388608
python3 -B scripts/probes/probe_sixteen_cubic_matching_prices.py
python3 -B scripts/probes/probe_sixteen_cubic_overlap.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SixteenCubicMatchingPrices.lean
lake env lean -DautoImplicit=false -Dpp.fullNames=true ArkLib/Research/ProximityGap/Frontier/SixteenCubicMatchingPrices.lean
```

The second command replays the 29-label control. All eighteen new
Lean component audits use only `propext`, `Classical.choice`, and
`Quot.sound`. The final verifier uses integer and rational arithmetic,
without a numerical optimizer or untrusted Lean computation.

For `B=floor(q/2^128)`, budgets **68–70** are newly certified safe through
eight errors whenever `p^b>2^160`. Their first failure is still only known
to be **9 or 10**. In this budget interval the guard holds exactly for
eligible prime fields, quadratic extensions with p congruent to 7 or 9
modulo 16, and quartic extensions with p congruent to 3,5,11 or 13 modulo
16. Indeed `2^134<q<2^135`. In these cases b is twice the extension degree
and `p^b=q²>2^268`. Every other eligible residue/degree pair has b at most
the extension degree, hence `p^b≤q<2^135`. The verifier checks the finite
residue cases. Degrees at least eight follow from b≤8. For those other
extensions the old characteristic-free 71 bound is unchanged.

Generic scalarization into a rational function field preserves every bad
label and every failed joint interpolation, and preserves the characteristic
and the sixteen roots. This gives the upper bound at every positive width.
The lower construction embeds by repeating its scalar entries.

The interval concerns smooth sixteen-site domains under the specified
guard. The production-length thresholds remain unchanged. The incidence
estimate C≤50 holds on arbitrary sixteen-site domains in every characteristic.
