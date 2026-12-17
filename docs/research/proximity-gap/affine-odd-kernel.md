# The 1413 odd-characteristic bound is now a full kernel theorem

For every field with `2 != 0`, every injective 32-site grid, and every pair
of scalar received rows for the degree-less-than-two Reed–Solomon code,
there are at most **1413 nonjoint full planes with at least four hits**.
Consequently there are at most 1413 literal nonjoint finite MCA labels.
The proof has no finite-incidence hypothesis and no characteristic-zero
transfer assumption.

This lowers the universal Lean bound from 1419 to 1413 in odd
characteristic. On smooth grids the [written proof](plane-site-debits.md)
gives 1371. The exact four-hit maximum remains open.

## The geometric gap that is now closed

The previously checked global argument already reduced the problem to the
local surplus `108+17N <= 27T`, where N counts **ordered** intersections of
full three-site cores and T counts nonjoint triples in a plane with at least
five sites. The old characteristic-free price was weaker because it allowed
the Fano configuration.

`AffineFanoRowsKernel.lean` proves the exclusion from actual received rows:

1. Seven full three-cores on seven sites spend all 21 pairs. Their pair
   sets are disjoint by uniqueness of affine interpolation on two sites.
2. Choose one core, an exterior site, and the third sites on two connector
   cores. These six sites are distinct. The remaining seventh site gives
   an explicit injective `Fin 7` indexing. Pair ownership forces exactly
   the seven triples `013,024,125,056,146,236,345`.
3. Reed–Solomon membership turns each joint triple into the scalar affine
   collinearity equation for both received rows. Subtract the affine fit
   on sites 0 and 1. Three residuals vanish. The other six collinearity
   equations, by explicit polynomial identities, force the residual on
   site 2 to vanish whenever 2 is invertible; the other residuals then vanish.
4. Both received rows therefore have simultaneous affine explanations on
   all seven sites, contrary to nonjointness of the full plane.

The algebra is the projective triangle obstruction from `FanoMaskRigidity`,
now connected through coordinate normalization and the incidence extraction
to actual rows. There is no imported classification of Steiner systems.
The independent checker enumerates all 30 labelled seven-point Steiner
systems as a regression check; Lean proves the extraction universally.

A second small obstruction removes a permissive nine-site profile.
Ten three-cores have total degree 30, with each site degree at most four.
If their ordered edge count were 90, equality in `d(d-1)<=3d` would force
all degrees to be 0 or 4, making the degree total divisible by four.
The total 30 is not. The edge count is even, hence at most 88. (The
independent degree dynamic program gives 86; only 88 is needed and claimed
by this Lean lemma.)

## Exact local and global prices

For a plane with s sites, l three-cores, N ordered edges and T nonjoint
triples, the checked certificate uses

    3l <= s floor((s-1)/2),
    N <= l(l-1),               N <= 3l(floor((s-1)/2)-1),
    (s-3)l <= T,               2N <= 3T,
    choose(s-1,2) <= T,        T >= 8,       2 divides N,
    s=5 => l<=2,              s=7 => l<=6,
    s=9 and l=10 => N<=88.

For `5<=s<=32` these imply `108+17N<=27T`. The only equality profile in
the replay is `(s,l,N,T)=(9,12,108,72)`, realized by the affine plane of
order three. Every input is supplied by a geometric lemma on actual rows.
For four-site exceptional planes the previous full-support lemma gives
`108+17N<=27(T+e)`, where e is the exceptional-core indicator.

Summing over **all** full planes retains the vertical chart and the forced
planes not selected by MCA labels. The existing exact partitions and
exterior-core exclusions give

    sum T + L <= 4960,
    3 sum e + 2N <= 87L,
    18L <= N+384,              24L <= N+640.

Together with the local price they imply `M<=1413` by integer arithmetic.
`AffineOddMcaKernel.four_plane_count` and `mca_four_count` prove the complete
row-level statements; their only field restriction is `(2:F)!=0`.

## Full operational interval

For every injective 32-site grid in odd characteristic, every positive
finite width, and every budget

    1413 <= floor(q/2^128) <= 4959,

the first MCA failure is **29 errors**, with good real radii `[0,29/32)`.
The first list failure is independently **31 errors**, with good radii
`[0,31/32)`. The MCA supremum is 29/32, and the endpoint itself fails.

On every smooth 32-site coset the characteristic restriction is automatic:
the subgroup order divides q-1, so q is odd. The smooth operational theorem
therefore has **no remaining characteristic hypothesis**.

The new concrete endpoint field is

    p = 1447227 * 2^118 + 1
      = 480923661163954110998739495107085559922689.

Lean proves primality by the complete Lucas certificate with base 13 and
`p-1=2^118*3^4*17*1051`, and certifies budget 1413, p<2^256, and the order-32
generator `213025260915691205169672950937979167928145`. The exact verifier
constructs 4960 distinct finite three-hit labels over this field, checks
each full hit set, and checks a nonzero direction minor on every witness.

## Reproduction and limits

The proof in `ArkLib/Research/ProximityGap/Frontier/` uses five modules,
`AffineFanoRowsKernel.lean`, `AffineOddLocalKernel.lean`,
`AffineOddMcaKernel.lean`, `AffineOddEndpointField.lean`, and
`AffineOddOperationalKernel.lean`.

```sh
scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.AffineFanoRowsKernel ArkLib.Research.ProximityGap.Frontier.AffineOddLocalKernel ArkLib.Research.ProximityGap.Frontier.AffineOddMcaKernel ArkLib.Research.ProximityGap.Frontier.AffineOddEndpointField
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AffineOddOperationalKernel.lean
python3 -B scripts/probes/probe_affine_odd_kernel.py
python3 -O -B scripts/probes/probe_affine_odd_kernel.py
```

All printed Lean axioms are among `propext`, `Classical.choice`, and
`Quot.sound`. The self-contained standard-library verifier uses exact
arithmetic and explicit errors. Both modes pass 1,540,187 local profiles,
all 30 Steiner systems, five actual 32-site coordinate controls, the
characteristic-two Fano negative control, the characteristic-three equality
control, the endpoint field certificate, and all 4960 boundary witnesses.

The companion [five-agreement theorem](affine-pencil-kernel.md) gives
686 in every characteristic, and 672 outside characteristic three.
