# Displacement-dependent covers improve all four formal MCA bounds

[`PositiveJetCoverMca.production`](../../../ArkLib/Research/ProximityGap/Frontier/PositiveJetCoverMca.lean)
proves the following unconditional operational brackets at length `2^30`
and tolerance `2^-128`. For every prime `P_BLS ≤ p < 2^256`, every smooth
injective domain `D : Fin (2^30) ↪ ZMod p`, and each prize rate, the
`RankReview.mcaAnswer` is `some e` in the indicated interval.

| Rate | Closed safe errors | First failure at least | First failure at most | Gain over PositiveJetMca |
|---|---:|---:|---:|---:|
| 1/2 | 334,447,656 | 334,447,657 | 520,093,680 | 94,436 |
| 1/4 | 576,430,941 | 576,430,942 | 792,723,457 | 125,464 |
| 1/8 | 739,320,306 | 739,320,307 | 926,941,185 | 41,265 |
| 1/16 | 847,967,370 | 847,967,371 | 1,000,341,505 | 59,424 |

The `safety` and `all_width` theorems hold on every injective grid over
every prime `p ≥ P_BLS`, at every positive interleaving width. They need
neither smoothness nor an upper bound on `p`. The operational ceiling uses
the existing failure constructions and therefore has the additional
hypotheses above. The two smaller named benchmark primes are outside this
range.

The baseline is the [published shaped-support theorem](positive-jet-mca.md).
Its half-rate predecessor is the independently checked
[`HalfGradedMca.safety`](../../../ArkLib/Research/ProximityGap/Frontier/HalfGradedMca.lean),
which proves safety through 334,067,928 errors. The new half-rate theorem
improves that bound by 379,728 errors in total. All these are formal safety
statements, separate from the stronger written results.

## Structural rank correction

At fixed total jet degree `t`, write a source monomial as
`X^x Y₀^(t-a-b) Y₁^a Y₂^b`. After local substitution its positive factors
are `V^a B^b`. Hence a nonzero coefficient in row `V^(t-B-E) B^B E^E`
requires

```
a ≤ t-B-E,    b ≤ B.
```

[`PositiveJetCoverRank.positive_le`](../../../ArkLib/Research/ProximityGap/Frontier/PositiveJetCoverRank.lean)
proves this over every commutative ring directly from polynomial
coefficients. In a displacement block `z`, choose any thresholds `(α,β)`.
Cover source columns with `a < α` or `b < β`, together with output rows
satisfying `t-B-E ≥ α` and `B ≥ β`. Every nonzero entry is covered.
The rank is bounded by the number of these rows plus these columns.

Let `T(t,lo,hi)` count pairs `(B,E)` with `B+E ≤ t` and
`lo ≤ B+2E < hi`. The high-row count is exactly

```
T(t-α-β, lo-β, hi-β)       if α+β ≤ t,
0                         otherwise,
```

with natural-number subtraction. `card_high` proves the formula, including
empty and reversed intervals, by an explicit equivalence of finite sets.
`rank_grade` sums these covers over displacement, allowing a different
pair of thresholds for every `t,z`. The existing positive-support
translation theorem transfers the origin bound to every evaluation site.

[`PositiveJetCoverCertificate`](../../../ArkLib/Research/ProximityGap/Frontier/PositiveJetCoverCertificate.lean)
then constructs a primitive interpolation kernel, charging each retained
row of grade `t` only `H+1-t` scalar equations.
[`PositiveJetCoverSlots`](../../../ArkLib/Research/ProximityGap/Frontier/PositiveJetCoverSlots.lean)
retains exact location slots and class-dependent source caps. Its
`low_count` theorem evaluates the selected low columns, including an empty
cut. The production proof uses the existing `ClassCapMixedChain` estimate.
No rank, interpolation, or geometric premise is left to discharge in the
four-rate safety theorem.

The explicit profiles need only `α=0`. Their sparse corrections use
17, 32, 29 and 83 displacement blocks, respectively. Elsewhere they choose
all rows or all columns. These corrections are selected inside the
interpolation rank proof; they are not an adjustment to the final
exceptional-set arithmetic.

## Exact tests and contribution of the new bound

The profiles `(m,W,e,ν,H)` are `(44,18,8,60,1141)`,
`(42,26,11,77,1361)`, `(40,33,12,98,1937)` and
`(39,39,14,129,2293)`. Complete positive supports, total caps, incidence
cuts and integer charges appear in the Lean module and the independent
[standard-library replay](../../../scripts/probes/probe_positive_jet_covers.py).

| Rate | Per-site cover rank | Saving over blockwise min(rows,columns), same profile | Shifted scalar surplus | Required H without covers |
|---|---:|---:|---:|---:|
| 1/2 | 66,036 | 29 | 89,552,269 | 1,283 |
| 1/4 | 100,008 | 82 | 445,234,962 | 1,530 |
| 1/8 | 111,434 | 62 | 756,642,185 | 2,064 |
| 1/16 | 137,477 | 136 | 339,647,741 | 2,497 |

At each new agreement cutoff, reverting to the previous rank bound violates the
exceptional-set budget at its least feasible integer height. Thus the new
profiles require the structural correction. The profiles also change
multiplicities, positive supports and total caps; the safe-count gains
should not be attributed entirely to applying the cover to unchanged
shaped-support profiles.

The replay checks all 26,453 blocks by literal row/column enumeration.
For each block it independently verifies a matching and the rectangular
cover with equal cardinality. Together with
[`SupportMatchingObstruction`](../../../ArkLib/Research/ProximityGap/Frontier/SupportMatchingObstruction.lean),
this shows that no bound using only these fixed zero patterns can improve
their ranks. The witness calculation is external to Lean. It is not a
lower bound on the actual Taylor ranks: relations between nonzero
coefficients can still improve them.

Additional controls exhaust small rectangle counts, including impossible
cuts and reversed intervals; check the polynomial coefficient expansion;
exhaust small bipartite matching problems; count source slots directly;
verify that `H-1` fails interpolation; and verify that `A-1` fails the
exceptional-set test with the other parameters fixed. These last tests
establish only fixed-profile boundaries, not optimality of MCA safety.

## Validation and limits

Build the new dependencies once, then run the individual theorem and replay.

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.PositiveJetCoverSlots
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PositiveJetCoverMca.lean
python3 -B scripts/probes/probe_positive_jet_covers.py
```

All printed theorem axiom sets are subsets of `propext`,
`Classical.choice` and `Quot.sound`. Lean checks the four upper bounds
on rank directly. The matching optimality test runs separately.

The [projection theorem](../../../ArkLib/Research/ProximityGap/Frontier/McaProjectionProduction.lean)
uses these safe counts to prove equality of the complete scalar and
positive-width list maxima through 435,659,284, 690,868,655, 839,422,201
and 927,300,165 errors respectively. This equality can apply even if
the common maximum exceeds the prize budget. The exact production
thresholds, stronger written bounds and smaller benchmark primes are
separate questions. See the [current review](full-prize-review.md).

The high-order exceptional-set charge remains the limiting stage. The
entire lower-order charge is below one billionth of the allowed budget on
all four profiles. Improving only the zero-pattern bound is now exhausted
for these profiles. Further substantial progress requires coefficient
relations, a different interpolation support, or a sharper high-order
exceptional-set theorem. Abstract rank identities and arithmetic tests in
`TaylorHilbert` do not supply the missing geometric rank bound.
