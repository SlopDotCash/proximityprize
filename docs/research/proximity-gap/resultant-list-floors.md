# Operational list floors from singular-jet elimination

Lean now proves these unconditional lower bounds on the **first failing
integer error count**, at length `2^30` and tolerance `2^-128`:

| Rate | New floor | Previous checked floor | Gain |
|---|---:|---:|---:|
| 1/2 | 346,557,504 | 345,008,792 | 1,548,712 |
| 1/4 | 593,120,906 | 591,291,769 | 1,829,137 |
| 1/8 | 755,056,943 | 753,993,936 | 1,063,007 |
| 1/16 | 861,034,112 | 860,761,853 | 272,259 |

For every prime `P_BLS ≤ p < 2^256`, every smooth injected domain of
length `2^30`, and every positive interleaving width, each `bracket`
theorem proves existence of `RankReview.listAnswer = some e`, the stated
lower bound, and the inherited upper bound. The `safe` theorems apply
on every injected domain, including nonsmooth ones, for every width and
prime `p ≥ P_BLS`, through one error fewer than the listed floor.

- [Half rate](../../../ArkLib/Research/ProximityGap/Frontier/ResultantBlsHalf.lean)
- [Quarter rate](../../../ArkLib/Research/ProximityGap/Frontier/ResultantBlsQuarter.lean)
- [Eighth rate](../../../ArkLib/Research/ProximityGap/Frontier/ResultantBlsEighth.lean)
- [Sixteenth rate](../../../ArkLib/Research/ProximityGap/Frontier/ResultantBlsSixteenth.lean)

The gains compare against the [half-rate flag bound](flag-bls-half104.md),
[quarter-rate exchange](lower-rate-exchange.md) and [two lower-rate flag
bounds](flag-lower-rates.md). All four exceed the previous guarantees for
larger primes, including the half-rate adaptive floor.

## The algebraic improvement

Previously, each successive separant in the highest jet paid a cubic
regular-solution charge. Instead, factor the interpolation equation.
For an irreducible factor `g`, separate its highest variable `Y3` and form
`Res_Y3(g, ∂g/∂Y3)`. This is a nonzero equation in `X,Y0,Y1,Y2` when the
highest degree is nonzero in the field. Every polynomial solution of `g`
whose separant vanishes identically satisfies this lower-order equation.
Thus each factor pays **one cubic charge**, plus a quadratic-order charge
for its singular solutions.

[JetSeparantElimination](../../../ArkLib/Research/ProximityGap/Frontier/JetSeparantElimination.lean)
proves the coordinate equivalence, coefficient degree bounds, compatibility
with Hasse specialization, nonvanishing, and the solution split for every
order. It generalizes the order-zero presentation in the canonical library.
[WeightedJetResultant](../../../ArkLib/Research/ProximityGap/Frontier/WeightedJetResultant.lean)
proves the multivariable weighted Sylvester estimate

`deg_w Res(P,Q;m,n) ≤ n*A + m*B - m*n*d`

when each nonzero coefficient of index `j` has weight plus `d*j` bounded
by `A` or `B`. Arbitrary nonnegative weights, including a zero weight for
`X`, are allowed. The proof adapts the existing univariate coefficient-degree
and weighted Sylvester arguments.
[JetResultantDegree](../../../ArkLib/Research/ProximityGap/Frontier/JetResultantDegree.lean)
applies it to the separant. If `b` is the highest-jet degree and `μ` the
total jet degree, the bound is

`(b-1)*μ + b*(μ-1) - b*(b-1)`.

For positive `b ≤ μ`, this is `b*(2*μ-b-1)`. The counting theorem uses the
simpler monotone envelope `2*c*μ` for `b ≤ c`.

[ResultantListCounting.card_le](../../../ArkLib/Research/ProximityGap/Frontier/ResultantListCounting.lean)
handles factorization internally. It bounds every finite family of degree
`< k` polynomials with at least `A` agreements that solve **any nonzero**
third-order equation of total jet degree at most `ν` and highest degree
at most `c > 0`. Put

`R = 2*c*ν`, and `P_j = ∏_{i=1}^j (n-k+i)/(A-k+i)`.

For `3 < K`, `k ≤ K`, `k ≤ A ≤ n`, and characteristic zero or
`max(K-1,R) < char(F)`, the cardinality is at most

`ν*P_3*(1+2*K*(ν-1))^3 + R^2*P_2*(1+2*K*(R-1))^2`.

The total jet degrees of distinct factors sum to at most `ν`; factors
without `Y3` already have an order-two charge. This removes the
irreducibility assumption from the final count. `close_list_le` applies
it to an actual received-curve certificate.
[ResultantStaircaseList](../../../ArkLib/Research/ProximityGap/Frontier/ResultantStaircaseList.lean)
then combines the existing triangular interpolation rank with the new
charge and the canonical rational-function transfer to all widths.

## Exact certificates

| Rate | Agreements | Multiplicity | Weight | Total jet degree | Highest cap | Local rank upper bound |
|---|---:|---:|---:|---:|---:|---:|
| 1/2 | 727184321 | 203 | 119 | 272 | 39 | 627205993 |
| 1/4 | 480620919 | 180 | 145 | 320 | 48 | 752835495 |
| 1/8 | 318684882 | 136 | 134 | 320 | 44 | 311694677 |
| 1/16 | 212707713 | 102 | 122 | 320 | 40 | 123696384 |

All four use constant height and top-exponent caps. Each has a strictly
positive source surplus. Each fixed support fails the sufficient source
dimension test at one fewer agreement. Each fits the BLS list budget
with the new charge, while the previous separant-chain charge on that
same support exceeds the budget.

## Validation and scope

Every module was checked with `scripts/pg-iterate.sh` and explicit
`#print axioms`; only `propext`, `Classical.choice`, and `Quot.sound` occur.
Build missing imports with `scripts/lake-locked.sh build <module>`.
The following commands build the four endpoints with their dependencies
and run the independent arithmetic checks.

```sh
./scripts/lake-locked.sh build \
  ArkLib.Research.ProximityGap.Frontier.ResultantBlsHalf \
  ArkLib.Research.ProximityGap.Frontier.ResultantBlsQuarter \
  ArkLib.Research.ProximityGap.Frontier.ResultantBlsEighth \
  ArkLib.Research.ProximityGap.Frontier.ResultantBlsSixteenth
python3 -B scripts/probes/replay_resultant_list_floors.py
```

It compares direct contact sums with arithmetic-progression evaluation,
counts source monomials in two orders, clears the rational charge in a
second way, and checks the fixed-support predecessor. Exact symbolic
controls include an irreducible equation with both regular and singular
polynomial solutions, a repeated factor with zero resultant, the failure
of nonvanishing in characteristic two, and weight-zero independent
variables. Small controls do not substitute for the field-uniform Lean proof.

The exact thresholds remain open. Failing the fixed-support test supplies
no failure witness. The two smaller named primes, MCA and the upper
endpoints remain separate. The [written half-rate bound](full-prize-review.md)
uses additional geometric arguments. The three lower rates reach the
degree-320 limit of this source evaluator with budget to spare.
