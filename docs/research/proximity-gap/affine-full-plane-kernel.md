# Full operational Lean proofs for two affine budget intervals

For length 32 and dimension 2, put `B=floor(q/2^128)`. The following are now
unconditional kernel theorems, including every positive interleaving width.

| Evaluation grid | Budget | First MCA failure | First list failure |
|---|---:|---:|---:|
| Every smooth 32-site coset over every finite field | 705–1127 | 28 | 31 |
| Every injective 32-site grid over every finite field | 1419–4959 | 29 | 31 |

The good real MCA radii are exactly `[0,28/32)` and `[0,29/32)`, respectively.
Both endpoints fail. The first supremum is exactly `7/8`. Affine
interpolation gives the list endpoint independently. No characteristic restriction is used in either upper bound.

The [operational module](../../../ArkLib/Research/ProximityGap/Frontier/AffineCoreOperational.lean)
proves `AffineCoreOperational.positive_width_iff`,
`three_agreement_iff`, `threshold`, `list_iff`, `certified_five` and
`certified_four`. The theorem `ThirtyTwoAffineOperational.list_iff` also
supplies the second row's list conclusion without smoothness.

These results prove the full chain from the received words to the good
radii in Lean. The [four-line](affine-four-core-defect.md) and
[three-line](affine-plane-defect.md) arguments already gave the two
numerical bounds on paper. The proof below uses a shorter local estimate.
The stronger written [five-agreement cap of 642](mixed-line-pair-prices.md)
and the odd-characteristic improvement to the four-agreement cap are
outside this formal proof. The intervals are specific to length 32.

## Full planes and literal nonjointness

Represent a received site by `(x,u(x),v(x))`. A full plane is the complete set
satisfying `a*u+b*v=f(x)`, with `(a,b)` nonzero and `f` affine, provided the
whole support has no simultaneous affine explanation for both rows. This
includes the vertical chart `v=f(x)`.

`AffineFullPlanes.lean` gives three consequences of Reed–Solomon membership.

- Two hits from a full joint core force the entire core into a full plane.
- A nonjoint triple belongs to at most one full plane.
- Intersecting distinct full cores span a full nonjoint plane.

`AffinePlanePartition.lean` therefore assigns every received-site intersection
of two full cores to exactly one plane, including planes not selected as MCA
witnesses. All those planes spend disjoint nonjoint triples. Full r-site cores
spend `choose(r,3)` triples before any plane is charged.

`AffinePlaneCoreExclusion.lean` proves the exterior-site charge on **all** planes.
For a full r-site core K, if R_K counts full (r+1)-site planes through it and
N_K counts neighboring full r-cores, then

    r R_K + (r-1) N_K <= r(32-r).

The proof removes the exterior sites of exceptional planes. None can be used by
a neighboring core. Each remaining site belongs to at most r neighbors, one
per anchor on K. No local geometric inequality is assumed.

Finally `AffinePlaneSurplus.mca_count_le_planes` injects the actual `mcaEvent`
labels into these full planes. The chosen decoder is extended to its **full**
hit set. Jointness on that larger set would contradict the original nonjoint
witness. Two distinct labels with the same support would give a direction fit,
again contradicting nonjointness.

## A shorter local surplus proof

Fix a plane with s sites, l full r-site cores, T nonjoint triples and N **ordered**
intersecting core pairs. Three elementary bounds avoid the written proof's
largest-line-size case split.

`AffineCoreTriangleCharge.lean` proves

    (r-1)^2 N <= 6T.

An ordered core pair supplies `(r-1)^2` triangles using its received intersection
as anchor. A nonjoint triple admits at most six ordered anchors. The proof is
an explicit injection, including recovery of both full cores from their pairs.
When N>0, the two-core union supplies at least 8 triples for r=3 and 27 for r=4.

`AffineCoreFlagBounds.lean` proves the independent pair-flag estimate

    r(r-1)(s-r)l <= 6T.

An ordered pair on a full core and one exterior site form a nonjoint triple.
Each triple has six ordered pair flags, and a pair uniquely determines its core.
The same file proves, with `m=floor((s-1)/(r-1))`,

    rl <= sm,    N <= rl(m-1),    N <= l(l-1).

Cores through one site use disjoint remaining sites, giving the local degree
cap. The last inequality just counts ordered distinct core pairs. On five sites,
there are at most two full three-cores, by the already checked triple-packing
lemma.

For `s<=32`, these necessary integer inequalities imply

    28 + 4N <= 7T                  (r=3, N>0),
    624 + 113N <= 78T              (r=4, N>0).

`AffineLocalPriceCertificates.lean` checks 2,679 small `(s,l)` cases with kernel
arithmetic. N and T remain arbitrary naturals. It does not enumerate field
values or receiver assignments. The respective equality profiles are
`(s,l,N,T)=(7,7,42,28)` and `(13,13,156,234)`, matching the Fano plane and the
projective plane of order 3. Thus the certificate deliberately allows the
small-characteristic configurations.

When N=0, the ordinary circuit density and full exceptional-core test supply
the base charge. Writing e for the number of full r-cores in an exceptional
(r+1)-site plane, `AffineGeometricMcaBound.lean` obtains on every relevant plane

    28 + 4N <= 7T + 7e,
    624 + 113N <= 78T + 156e.

Summing the actual partition, resource and exclusion identities gives at most
**1419** four-rich nonjoint planes and **705** five-rich nonjoint planes. Integer
supporting lines for the site-degree function eliminate the global core count.
These are the full geometric upper theorems, not conditional numerical lemmas.

## Matching failures and certified fields

The support-fiber proof gives 1128 quadratic messages
at four agreements on every smooth 32-site coset. DEEP transfer yields 1128
distinct **nonjoint affine MCA** labels. The boundary theorem supplies 4960
labels at three agreements in the relevant field range. The field-size room
conditions are automatic at the positive 128-bit budgets above. Existing
interleaving equality transfers both scalar endpoints to every positive width.

`AffineLowerEndpointFields.lean` certifies concrete 138-bit and 139-bit primes by full
Lucas order certificates:

    P705  = 180717 * 2^120 + 1
          = 240214095714262641803557300512683030740993,
    P1419 = 363295 * 2^120 + 1
          = 482901884728681012046588585964547782737921.

The Lucas bases are 7 and 3. The odd factors needed are respectively
`3*59*1021` and `5*113*643`. Each field has a certified primitive 32nd root
and smooth subgroup. `certified_five` and `certified_four` state the literal
positive-width operational iff on those grids with no remaining field premise.

## Source paths and reproduction

The following files in `ArkLib/Research/ProximityGap/Frontier/` give the geometric argument.

1. `AffineFiveHitBound.lean` — the intermediate 760 count and local five-site lemma.
2. `AffineFullPlanes.lean`.
3. `AffineCoreTriangleCharge.lean`.
4. `AffinePlanePartition.lean`.
5. `AffinePlaneCoreExclusion.lean`.
6. `AffinePlaneSurplus.lean` — intermediate 714/1453 bounds and actual MCA injection.
7. `AffineCoreFlagBounds.lean`.
8. `AffineLocalPriceCertificates.lean`.
9. `AffineGeometricMcaBound.lean` — final 705/1419 bounds.
10. `AffineLowerEndpointFields.lean`.
11. `AffineCoreOperational.lean` — final real-radius statements.

The supporting modules are `AffineCoreExclusion.lean`,
`AffineCoreDegreeCharge.lean`, `AffineFourHitBound.lean`,
`CommonProductWitness.lean`, `FourSubsetProductFiber.lean`,
`SmoothFourSubsetWitness.lean`, `AffineBudgetPrime.lean`, and
`ThirtyTwoAffineOperational.lean`.

After warming the checkout, run these checks.

```sh
scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.AffineGeometricMcaBound ArkLib.Research.ProximityGap.Frontier.AffineLowerEndpointFields
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AffineCoreOperational.lean
python3 -B scripts/probes/probe_affine_full_plane_kernel.py
python3 -O -B scripts/probes/probe_affine_full_plane_kernel.py
```

Every final printed theorem depends only on `propext`, `Classical.choice`, and
`Quot.sound`. The arithmetic certificates need only `propext` and `Quot.sound`.
There are no admissions, added axioms, native evaluation, or external services.

The independent standard-library verifier checks 3,666,303 local integer profiles,
the exact global optimizations, actual core/plane identities on five 32-site
received-pair configurations, both large-field Lucas certificates, all 1128
four-hit witnesses at anchor 2 over P705, and 4960 distinct three-hit witnesses
over P1419. Explicit exceptions remain enabled with optimized Python. These
checks complement the universal kernel proof.
