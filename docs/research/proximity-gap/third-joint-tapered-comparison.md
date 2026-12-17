# Joint-product ranks on the four actual tapered schedules

This compares the four supports in
[`replay_graded_layers.py`](../../../scripts/probes/replay_graded_layers.py).
The product saving **cannot be added again** to their triangular elimination:
on the unchanged source it is the same saving. Restricting the joint high-jet
support does improve all four complete interpolation-and-list certificates.
The improvements are **4,533 / 15,678 / 4,542 / 5,268 errors over those schedules**.
The stronger [written component bounds](grand-list-experiments.md)
still give the best list thresholds. The [column count](joint-column-count.md)
is checked in Lean for all four rates. [The prefix and terminal identities](third-joint-prefix-evaluation.md)
reduce the separate rank calculation.

The comparison and charge obstructions are Lean theorems. The production sums
and the quarter-rate optimization have exact independent executable checks;
their large numerical evaluations are not Lean theorems. The canonical map
and complete list consumer are the previously verified
[`ThirdJointInterpolationRank`](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointInterpolationRank.lean)
and [`ThirdJointProfileList`](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointProfileList.lean).
No geometric assumption or missing singular charge is used in the four
written specializations below.

## Why the savings do not add

Write a source jet as `(s,i,j,l)`, of degree `t=s+i+j+l`, derivative weight
`I=i+2j+3l`, and joint high-jet degree `j+l`. At weight ceiling `W` and joint
ceiling `K`, set `z=W-I` and `q=K-j-l`, requiring both to be nonnegative.
The new product gain is

$$
g=\min(3s,3z,z+i+j,\lfloor(6z+3i)/4\rfloor,
 s+2q,z+2q,z+q+\lfloor i/2\rfloor).
$$

The replay already uses
`g0=min(3s,3z,z+i+j,floor((6z+3i)/4))`.
If `K>=floor(W/2)`, every source jet satisfies the joint cap. Moreover
`z+i<=2q+1`, and the seven-term minimum equals `g0`.
[`ThirdJointTriangularComparison`](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointTriangularComparison.lean)
proves this equality, equality of the actual band sums for arbitrary tapered
profiles, and that **every product of the seven parents, of any length**, has
gain at most `g0`. This last statement is not restricted to the searched
parameters. It does not claim that the seven products generate every kernel.

Consequently substituting the product count on the full source gives exactly
the old rank, not an additional rebate. With a smaller `K`, both source count
and rank must be recomputed, using the joint slack in the gain.

There is also an existing written exactness result, separate from the new
Lean upper-bound comparison. The [interval rank proof](taylor-intervals.md#local-taylor-image)
and [all-order change of basis](all-order-taylor.md#5-from-a-single-band-to-the-full-local-rank)
compute the exact local image when all scalar powers are allowed. They
apply grade by grade, so a ceiling varying with total degree causes no
mixing at the translated origin. In these four finite sources the minimum
scalar widths are 329041092 / 133020946 / 84804810 / 42660877, respectively,
all greater than m. Thus they already contain scalar powers 0 through m-1
for every allowed jet. Every higher scalar power reduces to these modulo
`T^m`; translation of the scalar and received value preserves the enlarged
profile in both directions. The finite source therefore has the full local
image. Under that existing written exact-rank theorem, additional local
relations on these same sources cannot reduce the rank further. This does
not exclude dependencies between different sites or a different source.
The general lower-bound/equality theorem is **not** newly formalized here.

For an actual coefficient map `f:S→T`, let `U,V` be two subspaces of `ker f`.
The correct combination is

$$
 \operatorname{rank}f+\dim U+\dim V
 \le \dim S+\dim(U\cap V).
$$

[`ContactKernelCombination`](../../../ArkLib/Research/ProximityGap/Frontier/ContactKernelCombination.lean)
proves this statement, its subtraction form, the disjoint case, the contained
case, and a direct matrix interface. Thus an additional relation must survive
modulo the relations already used. The bridge applies at any Taylor order;
it does not supply that independence for a hypothetical new family.

There is a field-uniform sharp counterexample to doubling the gain. Use all
jets of total degree at most one and derivative weight at most three, and
scalar powers `0<=a<m`. In the physical chart, the value jet is
`T(V-TB+T²C-T³E)`. Modulo `T^m`, its image together with `1,V,B,C` has basis

- `T^a`, `T^a V`, `T^a B`, `T^a C`, for `0<=a<m`;
- `T^a E`, for `4<=a<m`.

The first four families are source columns. Subtracting their terms from
`T^a` times the value jet gives `-T^(a+4)E`. Conversely every source image is
in the displayed span. Distinct monomials prove independence over every
field, including characteristics two and three. The exact rank is
`4m+(m-4)_+`. Doubling the contact gain predicts `4m+(m-7)_+`, falsely giving
20 instead of 21 at `m=5`. This is an all-field family, not an inference from
small-field ranks. The replay independently checks that boundary over
Q, F2, F3 and F65537.

## Complete charged refinements

Keep each original `m,V,u,b,J,W(t)` exactly as published, and impose the
constant joint cap in the table. Let `C` be the jet count, `T` its total-degree
moment, and `R=sum(m-s-g)_+` the local rank upper bound. Every selected profile
is downward closed. The scalar source has exactly
`S=m*A*C-(k-1)*T`, since every scalar width is positive. The strict surplus
`S-nR` gives an actual interpolation certificate by the existing canonical
bridge. Its caps feed the existing full regular-plus-singular list estimate.
Here `n=2^30`, `k=n/d`, and the budget is `floor(P_BLS/2^128)`.

| Rate | Joint cap | Agreement A | First failure at least | Gain over supplied schedule |
|---|---:|---:|---:|---:|
| 1/2 | 152 | 725954410 | 347787415 | 4533 |
| 1/4 | 194 | 479063281 | 594678544 | 15678 |
| 1/8 | 231 | 316711252 | 757030573 | 4542 |
| 1/16 | 271 | 210466114 | 863275711 | 5268 |

These are safety certificates, not witnesses of failure at the next error.
The last safe error count is one less than the displayed first-failure lower
bound. The scalar theorem and the established scalar-projection argument
apply on every injective domain and at every positive interleaving width in
the BLS-and-larger prime regime. No smoothness restriction is needed.

| Rate | C | T | R | Strict surplus |
|---|---:|---:|---:|---:|
| 1/2 | 801785833 | 384758715847 | 131780834200 | 7501308321763523 |
| 1/4 | 1808953903 | 1047589140159 | 174736946236 | 181101725154 |
| 1/8 | 4118706006 | 3053607908795 | 262140585147 | 33861255639844267 |
| 1/16 | 9566367039 | 9228102637095 | 409401473708 | 167385638441614219 |

The exact replay checks all original uncapped moments and ranks, both new
sums in independent orders, antitonicity, affine grade, last-degree bound,
characteristic, multiplicity, positive scalar widths and every charge guard.
It includes both regular and singular terms. For comparison the stronger
written bounds on first failure already reach at least 351,459,877,
599,662,225, 763,069,706 and 869,444,372, respectively.

## Optimality within this fixed family

The full charge depends on `A,V,c,J,u,b`, where `c=floor(W(0)/3)`. Keeping
these fixed, it is nonincreasing in positive agreement A.
[`TaperedContactChargeBarrier`](../../../ArkLib/Research/ProximityGap/Frontier/TaperedContactChargeBarrier.lean)
proves the exact agreement thresholds at which this full charge fits:

| Rate | Minimum A allowed by the unchanged charge | Maximum possible gain from rank alone |
|---|---:|---:|
| 1/2 | 725954410 | 4533 |
| 1/4 | 479059666 | 19293 |
| 1/8 | 316711252 | 4542 |
| 1/16 | 210466114 | 5268 |

Lean checks both adjacent rational comparisons and monotonicity, so this is
not a finite sample claim. Three selected profiles attain their absolute
price floors. At quarter rate the rank still binds, 3615 agreements above
the price floor.

For quarter rate, the probe optimizes **every nonincreasing joint-cap
schedule** `K(t)` using the seven-parent count on the fixed original `W(t)`.
Caps above 218 are redundant and may be clipped to 218 without changing
source or count. There are 966 grades and 219 cap states. At agreement A
put `score(t,K)=C(t,K)*(541*A-(2^28-1)*t)-2^30*R(t,K)`.
For a prefix ending at cap K, the exact recurrence is

`best(t,K)=score(t,K)+max_{j>=K} best(t-1,j)`,

with zero score before grade zero. Induction proves that this considers
precisely all nonincreasing prefixes. A suffix-maximum scan evaluates each
row. Every returned path is replayed directly. The maximum surpluses are:

| A | Maximum surplus |
|---:|---:|
| 479059666 | -3537617180680491 |
| 479063280 | -797542336369 |
| 479063281 | 181101725154 |

Each maximizer is effectively the constant cap 194: the returned cap is 218
through degree 194, when every allowed joint degree is already at most 194,
and 194 thereafter. Thus 479063281 is the exact minimum agreement for this
whole cap family under the stated rank test. At smaller A every source
width only decreases, so the predecessor failure excludes them too. This
is a bound on the certificate family, not an upper bound on actual safety
or on what a stronger rank theorem could prove.

The all-cap table is computed without a cap loop per source jet. For fixed
`s,i,j,l`, put `a=max(0,m-s-g0)`, `b=max(m-2s,m-s-z)` and
`c=m-s-z-floor(i/2)`. Its deficit for `q=K-j-l>=0` is exactly
`max(a,b-2q,c-q)`. The first line `b-2q` dominates through
`q=min(b-c,floor((b-a)/2))`, when this is nonnegative. The second dominates
through `q=c-a`; thereafter the constant dominates. Clipping these
intervals gives the difference-array update in the C++ evaluator.
The table routine is checked cell by cell on small direct cases. At
production it generates 211554 cells and checks every cap's total rank,
population and degree moment using the independent interval enumeration. It also checks the dynamic program against
exhaustive small monotone paths. It does not treat a modular rank as an upper
bound over Q.

## Higher-order constraints

Longer products of the existing parents cannot improve the unrestricted
triangular allowance, by the universal Lean theorem above. Raising the actual
Taylor order to four while retaining these same affine grades is also
insufficient: its regular charge alone exceeds the BLS budget **even at
A=n**, by factors greater than 41177633405 / 7337715759 / 1267416131 /
222855896. Lean verifies the four inequalities and their extension to every
positive `A<=n`. No singular estimate can repair that particular charge.

This does not exclude smaller fourth-order auxiliaries, different supports,
or component arguments that charge a new equation only to the first power.
Those are precisely the kinds of argument used by the stronger written
bounds already on main. A major advance needs an improvement in that
component comparison or its terminal population estimate. Reusing the local
product savings a second time cannot provide it. No new component cut,
MCA gain, named-prime improvement or full-prize closure is claimed.

## Reproduction and formal boundary

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointTriangularComparison.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ContactKernelCombination.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TaperedContactChargeBarrier.lean
python3 -B scripts/probes/probe_third_joint_tapered.py
```

The three Lean modules print only permitted axioms. No admissions or
`native_decide` occur. The verifier compiles its C++ helper in `/tmp`; it
uses exact integers and rational arithmetic, with bounded 64-bit counts and
Python integers for the production surplus. Published inputs are guarded by
`m<=1000,V<=2000,W<=700`; no floating-point evidence or external solver is
used. The all-cap optimality calculation and large source/rank literals
remain executable written mathematics, not kernel-evaluated production
endpoints.
