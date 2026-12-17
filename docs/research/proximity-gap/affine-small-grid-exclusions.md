# Universal small-plane exclusions from affine grids

The remaining small geometric exclusions used in
[affine direction prices](affine-direction-prices.md) now have kernel proofs.
The results apply both to arbitrary projective point sets and directly to
full simultaneous agreement sets of arbitrary received pairs on injective
Reed–Solomon evaluation grids. They assume no coplanarity of the received
pairs and no maximum size for the other full lines.

| Sites | Conclusion | Field hypothesis |
|---:|---|---|
| 12 | Nine full four-lines exclude every full three-line | `3 ≠ 0` |
| 13 | At most ten full four-lines | `3 ≠ 0` |
| 14 | At most twelve full four-lines | `2 ≠ 0`, `3 ≠ 0` |
| 16 | At most seventeen full four-lines | Characteristic zero or greater than seven |
| 16, all covered | `E44 ≤ 2(4b−16)+12` | Characteristic zero or greater than seven |

Here a full line means its **whole** intersection with the selected sites.
`b` is the number of selected full four-lines. The quantity `E44` counts unordered pairs
of distinct selected lines intersecting at a selected site. The last row
requires every one of the sixteen sites to lie on a selected four-line.
The other rows allow uncovered sites and longer full lines.

The fourteen-site graph theorem and four-element difference theorem were
already published. They are imported unchanged. This work supplies the
nine- and twelve-point affine obstructions, their incidence counts, the
thirteen- and sixteen-site received-pair applications, the twelve-site
exclusion, and an explicit projective chart covering all four site counts.
The hypotheses at twelve and thirteen are weaker than those in the original
written argument.

The geometry also extends the complete operational Lean interval from
**budgets 705–1127 to 704–1127**. First MCA failure is 28 errors and first
list failure is 31 errors on every smooth 32-site coset, at every positive
width, over every finite field. A new concrete budget-704 field is certified
below. The stronger [written result](affine-direction-prices.md) still
starts at budget 631. Its global charge, local plane certificate,
and equality assembly still have separate formalization obligations. The
production-length grand challenges remain open.

## The affine obstructions

[AffineSmallGrids.lean](../../../ArkLib/Research/ProximityGap/Frontier/AffineSmallGrids.lean)
uses actual finite subsets of `F × F`. `TripleClasses S f k` means that
there are `k` distinct values of `f`, each with at least three preimages
in `S`. When `|S| ≤ 3k`, those fibers exhaust the points and the image has
exactly `k` values.

For `k=3`, take two directions as the axes. The nine points form a full
three-by-three grid. Two complete rows project in a third direction
`x−my` to translates of the same three-element set. If the total image
had only three values, those translates would coincide. Summing their
elements gives `3m(y−z)=0`, impossible when `3 ≠ 0`. The theorem
`no_three_triple_classes` assumes only at most nine points and the three
triple-rich classes.

For `k=4`, the axes partition twelve points into four triples each. Every
two rows have three intercepts in a common set of at most four values,
so they share at least two intercepts. Thus `m(y−z)` is a repeated directed
difference of the full abscissa set. Swap the axes and use slope `m⁻¹`.
For every abscissa difference `a−b`, the column argument supplies ordinates
`y,z` with `y−z=m⁻¹(a−b)`. The row argument therefore makes **every**
nonzero abscissa difference repeat. This contradicts the published
[FourPointDifferences.lean](../../../ArkLib/Research/ProximityGap/Frontier/FourPointDifferences.lean)
unique-difference theorem for four-element sets.

The theorem `no_three_four_triple_classes_of_char` is universal over fields
of characteristic zero or greater than seven, including extension fields.
It does not take difference-set containment, a prescribed pattern of holes,
or a grid completion as an extra hypothesis. The existing four-point proof
normalizes to `{0,1,x,y}` and kernel-checks an algebraic case certificate.

## Incidence counts and the twelve-site exclusion

[SmallFourLineIncidence.lean](../../../ArkLib/Research/ProximityGap/Frontier/SmallFourLineIncidence.lean)
proves the counts for arbitrary finite families of four-element blocks with
at most one block through any two distinct sites. If a point has degree
`d`, its incident blocks use `3d` distinct other points. Equality with the
number of available points implies that this point is joined to every
other site.

On thirteen sites the maximum degree is four. Let `H` be the degree-four
sites and `h=|H|`. The affine obstruction says that each selected line
contains at most two members of `H`. Hence

```
4b ≤ 39+h,    b ≤ 13,    h(h−1) ≤ 2b.
```

If `b ≥ 11`, these force `b=11,h=5`. Every selected line must contain a
high site. Otherwise any point on that line has degree at most three,
and its other at most two lines can meet at most four of the five high
sites. But each high site must be joined to that point.

Writing `s_K=|K∩H|`, every line now has `s_K` equal to one or two. The
high-site flags total `4h=20`. Covering all ordered high-site pairs would
require

```
20 = h(h−1) ≤ Σ s_K(s_K−1) = 2Σ s_K−2b = 18,
```

a contradiction. This avoids the original argument's separate count of
all intersecting and disjoint line pairs.

On sixteen sites the maximum degree is five. The same pair count bounds
the number of degree-five sites by six. Consequently `4b ≤ 64+6`, giving
`b ≤ 17`. At covered sites,

```
choose(d,2) ≤ 2(d−1)+2[d=5].
```

Summing gives the asserted `E44` bound. The module also proves the exact
intersection double count. The cardinality of the explicit ordered
intersecting-pair set is `Σ d(d−1)`.

For the twelve-site exclusion, nine four-lines force every site's degree
to equal three. Suppose a full three-line exists. Send it to infinity.
Each of its three points has three four-lines, so each of the three
resulting directions partitions the nine remaining points into triples.
The nine-point affine obstruction applies immediately. This proves the
published dual exclusion directly in the original plane, without assuming
or constructing a separate dual incidence geometry.

## From actual sites to the affine chart

[SmallGraphLines.lean](../../../ArkLib/Research/ProximityGap/Frontier/SmallGraphLines.lean)
uses the published `FourteenGraphLines` chart and proves the fiber counts
from actual full lines. The following results belong to the `SmallCoreBounds` namespace.

- `at_most_ten_cores_of_three_ne_zero`
- `at_most_seventeen_cores`
- `core_intersecting_pairs_bound`
- `twelve_no_three_core`.

The received rows can be arbitrary. The existing transcendental packing
`u+Tv` preserves **full simultaneous agreement**, including nonmembership,
by coefficient comparison. The downstream plane and label argument also checks
nonjointness for bad MCA labels. No smoothness,
finite-field size, or prime-field restriction is used by these core bounds.

[ProjectiveSmallLines.lean](../../../ArkLib/Research/ProximityGap/Frontier/ProjectiveSmallLines.lean)
removes the remaining projective coordinate-choice obligation. For a
nonzero homogeneous vector `v=(a,b,c)`, over `F(T)` set

```
D(v) = a+Tb+T²c,     N(v) = b+T³c,
chart(v) = (N(v)/D(v), c/D(v)).
```

`D(v)` is nonzero. For two representatives `v,w`, the coefficients of
`N(v)D(w)−N(w)D(v)` at degrees zero, two, and three are their three
projective minors. Equality of the first chart coordinates therefore
forces equality of the projective points. This works even in
characteristics two and three.

A nonzero line equation `αa+βb+γc=0` becomes

```
R Y + U X + α = 0,
U = β−αT,
R = γ−αT²−βT³+αT⁴.
```

The polynomial `R` is nonzero because its coefficients at degrees zero, three, and four recover
`γ,−β,α`. The transformed line is nonvertical, and the equation holds
exactly at the original incident sites. The full-line property is preserved.

`ofProjective` constructs the homogeneous model from any injective family
of Mathlib `Projectivization F (Fin 3 → F)` points. It proves separation
using the quotient's scalar-multiple characterization. Thus the projective
theorems impose no unproved realizability or generic-position hypothesis.
The final names are `thirteen_bound`, `fourteen_bound`, `sixteen_bound`,
`sixteen_pair_bound`, and `twelve_no_three_line` in
`ProximityGap.ProjectiveSmallLines`.

## An end-to-end operational improvement at budget 704

[AffineNonternaryMcaBound.lean](../../../ArkLib/Research/ProximityGap/Frontier/AffineNonternaryMcaBound.lean)
uses the thirteen-site core exclusion in the existing full-plane resource
argument. If `N` counts ordered intersecting four-core pairs and `T` counts
nonjoint triples in one plane, the new local certificate is

```
136 + 25N ≤ 17T.
```

It applies when `N>0`. The usual exceptional-plane term supplies the
zero-edge case. All inputs come from actual full cores. The final theorem
`AffineNonternaryMcaBound.mca_five_count` proves at most **704** literal
nonjoint bad labels at five agreements on every injective 32-site grid
when `3 ≠ 0`, improving the old kernel cap of 705. The finite local
certificate is a Lean proof over the integer counts of sites and cores.

Characteristic three causes no gap in the operational budget interval.
A field in that characteristic has cardinality `3^e`. The exact comparisons

```
3^86 < 704·2^128 < 705·2^128 < 3^87
```

rule out budget 704. At larger budgets the preexisting characteristic-free
705 cap applies. `AffineSmallGridOperational.positive_width_iff` therefore
proves without a characteristic restriction that good MCA radii are
**exactly** `δ<28/32` at budgets 704–1127 on all smooth 32-site cosets and
all positive finite widths. `threshold` gives supremum `7/8`, and
`list_iff` gives the independent exact list endpoint `δ<31/32`. The lower
MCA witness and its nonjointness use the existing universal common-product
construction unchanged.

The same module certifies

```
P = 180271·2^120 + 1
  = 239621260028142569324242202563797997060097,
P−1 = 2^120·7²·13·283,
root = 12886696528258569212875921644798894722234.
```

The prime proof uses a full Lucas order certificate with base 3. The element `root`
has order 32. `AffineSmallGridEndpoint.certified_mca` and `certified_list`
state the literal positive-width cutoffs on its smooth subgroup. This is
a concrete 138-bit field at the new kernel budget endpoint.

## Verification and limits

The axiom audit of the five new modules reports only
`{propext, Classical.choice, Quot.sound}`. The new modules contain no proof
admissions or native evaluation.

Run these checks from a warm checkout.

```sh
scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ProjectiveSmallLines ArkLib.Research.ProximityGap.Frontier.AffineNonternaryMcaBound
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AffineSmallGrids.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SmallFourLineIncidence.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SmallGraphLines.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ProjectiveSmallLines.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AffineNonternaryMcaBound.lean
python3 -B scripts/probes/probe_affine_small_grids.py
python3 -OB scripts/probes/probe_affine_small_grids.py
```

The independent standard-library verifier checks 362,097 four-element
sets over the ten primes from 11 through 43, 106,320 specified normalized
punctured grids, 4,337 degree profiles, and exact polynomial identities
on projective planes over fields of orders 2, 3, 5, 7, and 11. The normalized
grid enumeration uses slope one. Lean proves the universal slope statement.
The verifier additionally checks 585,238 local price profiles, the global integer
optimization giving 704, the characteristic-three budget exclusion, and
the new endpoint's full Lucas certificate and root order. Both ordinary
and optimized Python retain every validation through explicit exceptions.

Characteristic controls include the three-by-three grid over `F3`, the
four-by-four nonzero grid over `F5` with its diagonal removed, and
four-element sets without a unique difference in characteristics five
and seven. `PG(2,3)` has thirteen full four-lines on thirteen sites.
Removing one point leaves nine full four-lines and four full three-lines.
The dual Hesse configuration over `F13` supplies a positive twelve-site
example with nine four-lines and no three-line. The seventeen-line cap in
characteristics five and seven is left open by these controls.
