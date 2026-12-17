# Finite fibres without a multiplicity guard

The weighted Taylor incidence argument does not need the number of sheets
of the lift to be at most its incidence price. It suffices that each
coordinate polynomial of the lift has degree at most that price. For the
usual affine Taylor weights this follows automatically from **r < k**.
The geometric statements and this implication are proved in Lean. No
new numerical LIST or MCA cutoff is claimed.

Let F be algebraically closed, P a prime in a polynomial ring with
finitely many variables, d its affine dimension, and D its affine degree.
Suppose a polynomial map f has finite fibres and each coordinate has
degree at most a nonnegative rational R. Then every finite subset S of
V(P) contained in one fibre satisfies

    |S| ≤ D R^d.

Indeed, if d > 0, some coordinate equation f_i-y_i is outside P.
Otherwise V(P) would be contained in a finite fibre, forcing dimension
zero. Cut by that equation, retain its irreducible components, and apply
induction. The component degrees sum to at most D times the cut degree.
The dimension-zero step is the existing degree bound on rational points.
There is no separability, uniformity or constant-cardinality hypothesis.

For R ≥ 1, suppose each point has at least A incidences and the existing
`LocalCuts` tests are available on every subfamily with two distinct
images under f. The same induction gives |S| ≤ D R^d by using the usual
incidence double count on such a subfamily and the fibre estimate on a
subfamily with one image. A nonzero hypersurface g in m variables thus
carries at most deg(g) R^(m-1) selected points. This also handles zero
variables, empty families and rational R.

[The geometric module](../../../ArkLib/Research/ProximityGap/Frontier/FiberCutIncidence.lean)
exports `card_fiber_le`, `card_le_of_finite_map` and
`hypersurface_of_finite_map`, all in `ProximityGap.LocalIncidence`.
The intermediate `card_le_of_fiber_bound` exposes the induction for other
geometric charts. Its fibre estimate is an explicit hypothesis. The
polynomial and rational specializations prove that hypothesis.

## Affine Taylor weights

Use the definitions from [the weighted Taylor proof](weighted-pinned-taylor.md):

    w_i = u + b i, J = uν + bW,
    δ = max(0, J-u-br), C = max(u,b+2δ), R = knC/A.

For i ≤ r < k and k ≤ A ≤ n,

    w_i ≤ (i+1)C ≤ kC ≤ R.

[The pricing module](../../../ArkLib/Research/ProximityGap/Frontier/WeightedFiberPricing.lean)
proves this as `weight_le_rate`. It also supplies the coordinate degree,
evaluation and finite-fibre facts for the existing shifted power lift.
The new [regular-solution theorem](../../../ArkLib/Research/ProximityGap/Frontier/WeightedPinnedFiniteMap.lean)
implements the replacement. Here `regular_finite_map` is the arbitrary-field
version, and `regular_closed_finite_map` is the algebraically closed version.
Both retain the actual weighted degree of the equation in the numerator.

Precisely, let Q have differential order r, total jet degree at most ν and
index-weighted degree at most W. Assume u>0, u≤b+δ, r<k≤A≤n, each w_i is
nonzero in F, and each binomial coefficient choose(j,r) is nonzero in F
for r<j<k. For any injective n-site grid and any received word, every finite
family S of degree-<k polynomials solving Q, with nonzero specialization of
its top separant and at least A agreements, satisfies

    |S| ≤ weightedDegree(Q, jetWeight(u,b)) R^r / ∏w_i.

The proof constructs the whole shifted-power lift, applies the finite-map
incidence theorem, divides by the proved exact number of sheets, and descends
from the algebraic closure. There is no assumed incidence or list-count
inequality in this theorem. It removes the `hM` premise of
`WeightedPinnedCount.regular` in the range r<k. The local Taylor hypothesis
u≤b+δ, characteristic conditions and regularity hypothesis remain.
Interpolation, singular-factor counting and production profiles are separate.

For example, r=3, k=A=4, n=8, ν=1, W=3, u=b=100 gives weights
(100,200,300,400), product 2,400,000,000 and price 800. Every coordinate
fits the price although the old product guard fails by a factor of three
million. Scaling both u and b by any positive integer t scales J and R
by t and the product by t^(r+1). `affinePrice_scale` proves exact
invariance of J R^r / ∏w_i, including truncated loss zero. Clearing a
common denominator in rational affine weights therefore has no arithmetic
penalty. Exact sheet counting in positive characteristic still requires
each resulting integer weight to be nonzero in F. Scaling by a multiple
of the characteristic does not preserve that condition.

## Rational and projective charts

On the open set q≠0, use coordinates f_i/q. If every fibre on this open
set is finite and the numerator and denominator degrees are at most R,
then the fibre equations f_i-y_i q have degree at most R. The preceding
bound and incidence theorem hold unchanged. Finiteness of a principal
open subset of a positive-dimensional prime is impossible when q is
nonzero modulo that prime. This supplies the proper cut. Retained
components remove the denominator boundary during induction.

[The rational module](../../../ArkLib/Research/ProximityGap/Frontier/RationalFiberIncidence.lean)
proves `card_rational_fiber_le`, `card_le_of_rational_map` and
`hypersurface_of_rational_map`. There is no extra multiplicative factor
for deg(q). These statements apply to affine charts of projective maps
once finite fibres and the degree bounds have been established. They do
not assert that arbitrary rational maps have finite fibres, nor count
points on q=0. A homogeneous affine cone retains a scaling orbit and
cannot replace the projective chart without addressing that orbit.

The checked example [1:x:z] ↦ [x:1:z], on x≠0, has affine coordinates
(1/x,z/x). Both numerator and denominator degrees are at most one, its
fibres have at most one point, and the geometric theorem gives that bound.

## Boundaries and verification

The coordinate degree condition is essential. On the line z=0, the
map (x,z) ↦ (x^3,z) has a fibre with three distinct points over an
algebraically closed field of characteristic different from three.
At R=2, the false guard-free claim would bound this by 2. In contrast,
equal positive power weights m on d coordinates give a fibre of m^d
points, attaining R^d at R=m. Large fibre multiplicity alone causes
no failure. The [formal boundary module](../../../ArkLib/Research/ProximityGap/Frontier/FiniteMapDegreeBoundary.lean)
proves this sharpness in every dimension whenever m is nonzero in the field.
It also constructs, for every natural B over every algebraically closed
characteristic-zero field, a finite polynomial map on the affine line with
more than B points in one fibre. All local tests restricted to subfamilies
with two distinct images hold vacuously on this family, so removing the
degree bound from the incidence theorem would be false even for B≥1.

The same module proves two infinite-fibre obstructions over every algebraically
closed field: x₁/x₀ has an infinite scaling fibre on the affine cone, and the
cleared identity map (x₀²,x₀x₁)/x₀ acquires an infinite base locus when x₀≠0
is omitted. These are general theorems, not small-field extrapolations.

The [Lean clients](../../../ArkLib/Research/ProximityGap/Frontier/FiberCutIncidenceChecks.lean)
check the large-weight example, scaling, weights (2,3), branch-independent
finiteness, the empty coordinate type and the projective coordinate
permutation. Every public theorem in the six new modules has an axiom
report using only `propext`, `Classical.choice` and `Quot.sound`.

The [exact probe](../../../scripts/probes/probe_fiber_cut_incidence.py)
checks 5,760 price/scaling profiles, 675 finite-field fibres, 9,315 curve
intersections and 1,134 rational-chart fibres. It also checks the degree
boundary, denominator base locus and homogeneous scaling obstruction.
Root enumeration is checked independently by both a cyclic-group formula
and FLINT polynomial gcd degrees, including inseparable equations. Prices
have a separate integer cross-multiplication check. These finite-field
examples are regression tests, not a transfer argument
or evidence of production thresholds.

Replay from the repository root:

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.FiberCutIncidence ArkLib.Research.ProximityGap.Frontier.WeightedFiberPricing ArkLib.Research.ProximityGap.Frontier.RationalFiberIncidence
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FiberCutIncidence.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/WeightedFiberPricing.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/RationalFiberIncidence.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FiberCutIncidenceChecks.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.WeightedPinnedCount
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/WeightedPinnedFiniteMap.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FiniteMapDegreeBoundary.lean
python3 -B scripts/probes/probe_fiber_cut_incidence.py
```

The rational chart extension does not itself relax the degree assumptions
in the Taylor recurrence or construct improved interpolation certificates.
The weighted regular-solution application is now proved. Singular-factor
control, complete list assembly and production optimization remain separate.
Neither named-prime benchmarks nor the BLS-to-256-bit regime receive a new cutoff here.
