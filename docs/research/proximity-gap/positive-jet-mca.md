# Shaped positive-jet supports: four production MCA floors

The new
[`PositiveJetMca.production`](../../../ArkLib/Research/ProximityGap/Frontier/PositiveJetMca.lean)
raises all four end-to-end Lean floors at length `2^30`. The construction
uses primitive interpolation and the existing separant chain, with a
support-sensitive origin-rank bound. No geometric or rank hypothesis remains
in the production statement.

For every prime `P_BLS ≤ p < 2^256` and every supplied smooth injective domain
`D : Fin (2^30) ↪ ZMod p`, the scalar operational answer
`RankReview.mcaAnswer D prizeThreshold (prizeDimension j)` is `some e` with:

| Rate | Previous closed safe count | New closed safe count | First failure at least | Formal first-failure ceiling | Safe-count gain |
|---|---:|---:|---:|---:|---:|
| 1/2 | 334,067,928 | 334,353,220 | 334,353,221 | 520,093,680 | 285,292 |
| 1/4 | 575,795,696 | 576,305,477 | 576,305,478 | 792,723,457 | 509,781 |
| 1/8 | 738,374,265 | 739,279,041 | 739,279,042 | 926,941,185 | 904,776 |
| 1/16 | 846,719,714 | 847,907,946 | 847,907,947 | 1,000,341,505 | 1,188,232 |

The half-rate baseline is the newly published
[`HalfGradedMca.safety`, `.all_width`, and `.production`](../../../ArkLib/Research/ProximityGap/Frontier/HalfGradedMca.lean),
checked independently with its exact replay. The lower-rate baselines
are [`ClassCapColumnMca`](../../../ArkLib/Research/ProximityGap/Frontier/ClassCapColumnMca.lean).
The half-rate ceiling uses `McaPoleFailure.production_all`. The other
ceilings use `SponsorPaddedDeepMca.production`.

The new `safety` and `all_width` theorems require only `P_BLS ≤ p` and
injectivity. They prove safety at tolerance `2^-128`, at every positive
interleaving width. Smoothness and `p < 2^256` enter the operational bracket
through the failure constructions. The two smaller named benchmark primes lie below this field range.

## The rank and interpolation argument

Write a source monomial as `X^x Y₀^(t-a-b) Y₁^a Y₂^b`. Translation changes
`X,Y₀` and fixes `Y₁,Y₂`. The joint grading by `(a,b)` therefore preserves
any finite positive-jet support, including one with holes. This is proved
in [`PositiveJetRank.translate_positive`](../../../ArkLib/Research/ProximityGap/Frontier/PositiveJetRank.lean)
over arbitrary commutative rings.

For a prescribed finite set `P` of positive pairs, one origin block has rank
at most the minimum of its row count and

```
#{(a,b) ∈ P : a+b ≤ t, W-z ≤ a+2b < W+1}.
```

Summing over the displacement blocks gives `PositiveJetRank.rank_grade`.
The translation argument allows arbitrary selected rows of a fixed total
jet grade and arbitrary selected source columns.
[`PositiveJetCertificate`](../../../ArkLib/Research/ProximityGap/Frontier/PositiveJetCertificate.lean)
applies this rank bound separately at each site and grade. A selected row
of grade `t` costs only `H+1-t` scalar coefficients. Its primitive kernel
retains the shifted scalar-height bound.

[`PositiveJetSlots`](../../../ArkLib/Research/ProximityGap/Frontier/PositiveJetSlots.lean)
specializes to `b ≤ e`, `a ≤ f(b)`, `t ≤ C(b)`. The location range is exactly
`0 ≤ x < mA+a+2b-(k-1)t`; the last retained monomial has specialization
weight `mA-1`. The closed count covers empty slices and reversed interval
endpoints. The total caps `C` are nonincreasing for the separant-chain
invariant; the positive caps `f` need not be.

The independent top cutoff and shaped first-jet caps reduce the containing
origin ranks and the number of second-order separants. The final chain
charge uses the previously checked `ClassCapMixedChain.chain_bound`. None
of the previously handed-off modules is changed.

## Exact profiles and validation

The profiles use `(m,W,e,ν,H)` equal to `(45,19,8,61,1082)`,
`(41,26,11,75,1477)`, `(40,33,12,98,1938)`, and `(39,39,14,129,2296)`.
Their complete caps, incidence cuts and charges appear in `PositiveJetMca`
and independently in
[`probe_positive_jet_mca.py`](../../../scripts/probes/probe_positive_jet_mca.py).

| Rate | Source dimension | Origin rank bound per site | Shifted scalar surplus |
|---|---:|---:|---:|
| 1/2 | 79,207,952,074,946 | 73,469 | 129,927,705 |
| 1/4 | 99,938,685,530,112 | 92,484 | 529,849,184 |
| 1/8 | 120,853,639,483,199 | 111,569 | 990,911,832 |
| 1/16 | 149,010,669,239,601 | 137,144 | 2,060,742,589 |

The allowed exceptional-set size is
`floor(P_BLS/2^128) = 154095187621958656428822154526901524485`.
All four rounded charges are strictly below it. The replay uses integers
and `Fraction`, counts source monomials directly, checks every shaped block
independently, and tests small nonmonotone supports, empty slices and
reversed intervals. Reducing `A` by one with every other parameter fixed
fails the charge test at all four rates. This excludes only those fixed
certificates; it does not establish optimal MCA thresholds.

Changing the final eighth-rate first-jet cap from four to three adds
42 safe errors to the initial profile. Reoptimizing the incidence cut
reduces charges but gives no further safe-count gain in these profiles.
All searches used exact rational comparisons.

## Reproduction

Run the following commands from the repository root.

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.PositiveJetMca
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PositiveJetRank.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PositiveJetCertificate.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PositiveJetSlots.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PositiveJetMca.lean
python3 scripts/probes/probe_positive_jet_mca.py
python3 scripts/probes/probe_half_graded_mca.py
```

The principal theorem axiom reports contain only `propext`,
`Classical.choice` and `Quot.sound`.

## Consequences and remaining gap

The [projection theorem](../../../ArkLib/Research/ProximityGap/Frontier/McaProjectionProduction.lean)
now gives equality of the maximum scalar and interleaved list sizes through
435,612,066, 690,805,923, 839,401,569 and 927,270,453 errors in rate order.
The common size can exceed the list budget. The [written MCA
bounds](full-prize-review.md) use additional geometric arguments which
still need formalization.

The [complete support-matching experiment](positive-jet-support-obstruction.md)
certifies that all rank refinements using only the existing block zero
patterns can add at most 100,049 errors on these fixed profiles and at the
fixed incidence cuts. Coefficient identities, such as line/conic relations,
are not covered by that obstruction. Removing the entire lower-order chain
charge costs less than one billionth of the budget in every profile, also
checked exactly. A stronger coefficient-sensitive rank argument or a
sharper high-order exception count remains the substantive next step.
The exact production thresholds and the full prize remain open.
