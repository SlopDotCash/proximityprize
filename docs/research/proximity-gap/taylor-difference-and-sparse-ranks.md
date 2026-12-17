# Difference parents and arbitrary sparse Taylor ranks

This note proves a second forced factor for homogeneous second-order Taylor
kernels, and an exact rank formula for deleting their forced independent columns.
It also supplies an exact BLS-field certificate excluding **every deletion subset**
of the entire admissible positive-jet triangle at the half-rate
predecessor of the shifted cubic profile, using the shifted-height exception charge. There is no new
operational MCA or LIST cutoff.

## A complementary forced factor

Write

$$
T(P)=P(V-B+E,V,B),\qquad \operatorname{wt}(V,B,E)=(0,1,2).
$$

Over **every field**, let `P(u,v,w)` be homogeneous of total degree `t`, with
`deg_w P <= e`. If all monomials of `T(P)` have weight at least `m`, then

$$
 (u-v)^{\max(m-2e,0)}\mid P.
$$

There is no derivative-strip hypothesis. This complements the earlier
[strip filtration](taylor-strip-filtration.md), which forces a power of `w`
from a narrow derivative-weight strip. Neither result assumes large
characteristic or ordinary derivative identities.

The proof uses the source involution

$$
 A(u,v,w)=(v+w,v,u-v)
$$

and the output involution `(V,B,E) -> (V,E-B,E)`. They commute with `T`.
The latter preserves weighted contact; the former turns the original top-jet
cap into `deg_u A(P) <= e`. The existing triangular coefficient argument then
forces `w^(m-2e)` to divide `A(P)`. Applying `A` again gives the claim.

The bound is sharp in every characteristic. For all natural `s,e`,

$$
 P_{s,e}=(u-v)^s(u-v+w)^e,\qquad
 T(P_{s,e})=(E-B)^sE^e.
$$

Its top-jet degree is `e`, its contact is exactly `s+2e`, and it is not divisible
by `(u-v)^(s+1)`. These statements, including failure of the next contact order,
are kernel-checked in
[TaylorDifferenceFiltration.lean](../../../ArkLib/Research/ProximityGap/Frontier/TaylorDifferenceFiltration.lean).
The proof extends the earlier strip filtration; the involution and resulting
difference-factor theorem are the new step.

## Exact rank peeling with gaps

For a finite monomial support `S`, let `R(S,c)` be the rank of the actual
truncated image `T(P)` below weight `c`, with `P` supported in `S`. Suppose all
source monomials have total degree `t` and derivative weight `a+2b` in `[L,W]`.
Put `s=max(c-2(W-L),0)` and partition `S` into `S_low={b<s}` and `S_high={b>=s}`.
Then, over every field,

$$
 R(S,c)=|S_{\rm low}|+R(S_{\rm high},c).
$$

The low columns are independent even modulo the span of all retained columns.
More generally, deleting any subset of those columns subtracts exactly its
cardinality from the rank. `S` may have arbitrary first-jet gaps; it need not be
`positiveSet` or a downset.

[TaylorSparseRank.lean](../../../ArkLib/Research/ProximityGap/Frontier/TaylorSparseRank.lean)
proves this equality and transfers the upper bound to the actual normalized
constraint matrix. Its parent theorem retains the **actual sparse residual rank**:
if a nonzero parent `Q` has contact at least `s` and `Q` times every residual
monomial in `U` stays inside `S`, then

$$
 R(S,c)+|U|\le |S|+R(U,c-s).
$$

`recursive_parent_strip` applies exact peeling inside this residual. These are
rank theorems, not an assembled production interpolation certificate.

## A certificate covering every admissible half-rate support

The fixed parameters are those of the `ShiftedCubicMca` half-rate
profile (main commit `7810c24d`), while the allowed positive support is enlarged
to the entire triangle `b<=8`, `a+2b<=19`:

| Quantity | Value |
|---|---:|
| Length, dimension | `2^30`, `2^29` |
| Multiplicity, derivative-weight ceiling | `45`, `19` |
| Top-jet cap | `8` |
| Admissible first-jet caps by top class | `19,17,15,13,11,9,7,5,3` |
| All total-degree caps | `61` |
| Incidence cut | `547008121` |
| Published agreement, safe errors | `739064229`, `334677595` |
| Tested next agreement, height | `739064228`, `1080` |

There are 108 admissible positive-jet exponent pairs. Allow **any subset of
those pairs**, keeping the other parameters and the current exception formula
that charges scalar height `H-z` after `z` top-jet derivatives. The published
support omits `(3,8)`; this obstruction includes it.
For a retained pair `(a,b)` its number of scalar coefficient variables at height
`H>=61` is

$$
 d_{a,b}(H)=\sum_{t=a+b}^{61}(H+1-t)
       [45A+a+2b-(2^{29}-1)t].
$$

Let `r_j(S)` be the actual rank of normalized block `j` after retaining a subset
`S`, and let its grade be `t_j`. An independent column set `B` gives
`r_j(S) >= |S intersect B|`. A collection of such sets with positive natural
weights `w_z` and total weight `D` gives a simultaneous obstruction whenever

$$
 Dd_i(H)\le 2^{30}\sum_z w_z\sum_j(H+1-t_j)1_{i\in B_{z,j}}
 \quad\text{for every source class }i.
$$

Summing over **any** subset `S` proves that its variables cannot exceed its
block-rank constraint cost. This implication is formalized as `linear_barrier`
in [SparseSupportRankBarrier.lean](../../../ArkLib/Research/ProximityGap/Frontier/SparseSupportRankBarrier.lean).
The finite BLS instantiation is a separately replayed exact certificate,
**not a Lean instantiation of that theorem**.

The certificate contains 107 weighted choices, with `D=10^15`. The verifier
checks **65,243 distinct independent-column sets over the actual BLS scalar
prime**, using exact modular determinants. It checks all 1,974 nonempty blocks,
including 871 blocks with dependent columns, and reproduces the total rank
75,223 on the original 107-class support. It checks all 107 coverage inequalities.
The remaining pair `(3,8)` increases the rank by one in 661 blocks. In each such
block it extends every checked basis; in the other blocks the old basis is
retained. This includes the newly nonempty block `(t,z)=(11,0)`, which
must not be skipped when the old source support is empty. Its separate
coverage margins are `2355477468720` at height 61 and `1627844246309` at
height 1080, both strictly positive.
Thus the certificate covers the full 108-class triangle, whose total rank is
75,884. Their minimum integer
slacks, before division by `D`, are:

- At `H=61`: `436730856715861194442276864`.
- At `H=1080`: `1003383385996797411328`.

Both sides are affine in `H`, so the same certificate works throughout
`61 <= H <= 1080`. It covers all
`2^108 = 324518553658426726783156020576256` subsets simultaneously. At height
1081 the fixed exception charge is

`154128042857907198720366545656293577759`,

strictly above the BLS budget

`154095187621958656428822154526901524485`.

The charge is nondecreasing in height. Thus arbitrary holes anywhere in the admissible triangle, simultaneous class
shifts obtained by deletions, and even replacing the block ceilings by their
actual ranks cannot produce one more error through this **fixed independent-block
interpolation template**. This does not exclude larger weight/top-jet supports, changed
multiplicity, degree caps or incidence cut, correlations between blocks or sites,
a different exception argument, or certificates specialized to particular
received words. If deletion permits a smaller top-jet or total-degree cap and
a cheaper exception charge, that is a different profile and is not excluded. It is not global optimality of second-order interpolation.

An initial check of 1,028 interval/strip deletions found no gain. That finite
search is superseded here by the all-subsets certificate. Floating-point
optimization helped discover its natural-number weights and column choices;
the shipped verifier uses no floating-point arithmetic, SciPy, or optimization.
The compressed certificate is lossless explicit integer data, inspectable with
`--dump-certificate`. The small-prime search witnesses are rechecked over BLS;
no inference from a small prime to BLS is made.

## Checks and scope

The [filtration replay](../../../scripts/probes/probe_taylor_difference_filtration.py)
checks 84 independent integer expansion controls, 5,332 small kernel/rank cases,
19,710 kernel vectors and 280 sharp parents in characteristics 2, 3, 5 and 101.
Its production mode reproduces the frozen cubic rank totals
`75223 / 92004 / 112034 / 138743`, across 8,907 nonempty blocks and 495,979 kernel
vectors. Of those vectors, 1,880 have a positive forced difference exponent and
pass its direct coefficient test. Empty source/output blocks are skipped.
Those production diagnostics use exact arithmetic modulo `2^61-1`; the universal
factor and rank-peeling statements are supplied by Lean, not by extrapolation.

The [half-rate barrier replay](../../../scripts/probes/probe_half_sparse_rank_barrier.py)
also checks 384 exhaustive small subset cases with a second elimination
implementation. The large certificate is checked over BLS itself.

Run the following commands from the repository root.
```bash
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TaylorDifferenceFiltration.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TaylorSparseRank.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SparseSupportRankBarrier.lean
python3 scripts/probes/probe_taylor_difference_filtration.py --production
python3 scripts/probes/probe_half_sparse_rank_barrier.py
```

All new Lean theorem axiom reports are subsets of `propext`, `Classical.choice`,
and `Quot.sound`. If the pre-existing strip module is missing from the cache,
only its targeted import build is needed:

```bash
scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.TaylorStripKernel
```

The BLS obstruction concerns the common BLS-to-256-bit production programme;
it is not a claim about the smaller named prime benchmarks. The independent-set
certificate is checked at BLS, not asserted to hold at every other production
prime. Failure of this template at BLS already obstructs a uniform certificate
covering that entire regime. The [improved half-rate
profile](grade-dependent-half-mca.md) changes the available support by
degree and escapes this fixed-support obstruction.
