# Constant positive-factor flags at the lower rates

The new unconditional operational floors at length `2^30` and tolerance
`2^-128` are **753,993,936** at rate `1/8` and **860,761,853** at rate `1/16`.
These improve the corresponding `LowerRateExchange` BLS-band records by
676 and 442 errors. Both apply to every prime `P_BLS ≤ p < 2^256`, every
smooth injected domain, and every positive interleaving width.

[FlagBlsEighth](../../../ArkLib/Research/ProximityGap/Frontier/FlagBlsEighth.lean)
and [FlagBlsSixteenth](../../../ArkLib/Research/ProximityGap/Frontier/FlagBlsSixteenth.lean)
prove existence of `RankReview.listAnswer = some e` with these lower bounds
and the inherited upper endpoint. Their `safe` theorems require only an
injected domain and `p ≥ P_BLS`; they include width zero and prove safety
through one error fewer than the stated floor. The stronger existing floors
at and above `2^255` remain available separately.

The support caps the number of positive-order jet factors at 91 and 105,
respectively. The field-uniform rank theorem from `FlagTriangularRank`
controls every received point. The source and separant height checks feed
`FlagStaircaseLists.OutputSound.all_width`, so these are actual list theorems.

| Rate | Agreements | Contact | Weight | Total degree | Local rank bound | Source surplus |
|---|---:|---:|---:|---:|---:|---:|
| 1/8 | 319747889 | 97 | 95 | 230 | 58973141 | 257179426 |
| 1/16 | 212979972 | 93 | 110 | 294 | 76631054 | 615818083 |

[ConstantFlagRank](../../../ArkLib/Research/ProximityGap/Frontier/ConstantFlagRank.lean)
proves a symbolic evaluator identity for every natural multiplicity,
weight, positive-factor cap, and degree. For a triple `(i,j,a)` with
`x=i+j+a ≤ X`, its contribution is the sum over `b < V+1-x` of
`max(0,m-b-min(3*b,d))`, where
`d=min(3*(X-x), allowance W i j a)`. Splitting at `ceil(d/3)` gives two
truncated arithmetic progressions. This removes the degree loop from
concrete kernel reductions. This identity evaluates a rank upper bound.
The actual rank of an individual matrix can be smaller.

## Validation

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ConstantFlagRank.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ConstantFlagRank ArkLib.Research.ProximityGap.Frontier.LowerRateExchange
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FlagBlsEighth.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FlagBlsSixteenth.lean
python3 -B scripts/probes/replay_flag_lower_rates.py
```

All three Lean modules pass with axioms contained in `propext`,
`Classical.choice`, and `Quot.sound`. The operational modules took 15 and
22 seconds, with peak resident memory below 10 GiB. The independent exact
replay checks rank and source in different summation orders, two rational
charge expressions, the fixed-shape predecessor, and 4536 small evaluator
boundary cases. No floating-point or finite-field sampling evidence is used.

The predecessor check only says that one fewer agreement fails this fixed
source dimension test. It supplies no unsafe list or optimality theorem.
Neither the two named smaller benchmark primes, MCA, the quarter rate,
nor any upper endpoint is improved here. The exact thresholds remain open.
