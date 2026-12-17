# Half-rate MCA from graded scalar rows

At `n=2^30`, dimension `k=2^29`, and tolerance `2^-128`,
[HalfGradedMca.lean](../../../ArkLib/Research/ProximityGap/Frontier/HalfGradedMca.lean)
proves **334,067,928 safe errors** on every injective grid over a prime field
`p ≥ P_BLS`. This improves the exact-degree-slot result by
**1,103,618 errors**. The bound holds at every positive interleaving width.

For every supplied smooth domain in the sponsor regime
`P_BLS ≤ p < 2^256`, `HalfGradedMca.production` proves

```
RankReview.mcaAnswer D prizeThreshold 536870912 = some e
334067929 ≤ e.val ≤ 520093680.
```

The upper bound uses `McaPoleFailure.production_all`. The exact operational answer remains open. The named small-prime benchmarks
are outside this field range. The written two-product first-failure lower
bound **344,548,886** remains a different proof status.

## What changed

This application uses the new `GradedColumnRank`, `GradedColumnCertificate`,
and `ClassCapColumnSlots` proofs described in
[graded-classcap-mca.md](graded-classcap-mca.md). A selected local row of jet
grade `t` costs `H+1-t` scalar coefficients. Previously a total-rank estimate
charged every selected row `H+1`. The source retains the exact location
range `m*A-(k-1)*t+a+2*b` for jet exponents `(t-a-b,a,b)`.
The existing mixed-degree geometric estimate then supplies exact
correlated-pair recovery, with no new geometric hypothesis.

The half-rate profile uses a constant class cap. The class-dependent API
supplies the exact location ranges for this choice.

| Parameter | Value |
|---|---:|
| Agreement A | 739,673,896 |
| Multiplicity m | 42 |
| Derivative-index cap W | 17 |
| Total jet degree / all class caps | 57 |
| Scalar-plus-jet height H | 1,357 |
| Incidence cut L | 546,290,274 |
| Origin rank bound | 56,110 |
| Origin rank first moment | 1,132,094 |
| Source columns | 60,430,620,324,435 |
| Scalar source slots | 80,600,737,278,769,449 |
| Scalar row bound | 80,600,737,108,721,664 |
| Strict surplus | **170,047,785** |

The rounded coefficient bounds are

```
C3 = 25938
C2 = 85265108669836
B  = 33921318956233571261591.
```

The complete exceptional-scalar charge, including the primitive-height
exception, is

```
154004538116636977346293002320919134560.
```

It is below `floor(P_BLS/2^128)` by
`90649505321679082529152205982389925`. Lean checks the slot surplus,
rational coefficient bounds, charge, characteristic condition, tolerance
comparison, interleaving transfer, and operational-answer bracket.

## Checks and search limits

```sh
# Only if the new imports are missing:
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ClassCapColumnMca
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/HalfGradedMca.lean
python3 -B scripts/probes/probe_half_graded_mca.py
```

The [exact replay](../../../scripts/probes/probe_half_graded_mca.py) independently
enumerates the jet slices for every grade and displacement block, checks the
location-weight boundary, and computes all charges with integers and rational
numbers. `H-1` fails the strict slot inequality. At `A-1`, the same shape needs
`H=1358`, and at the selected incidence cut its charge is
`154116137134065992064342562307830370385`, above budget. This excludes only
that fixed certificate at `A-1`.

The search tested rectangular degree truncations over multiplicities 30
through 65 and bands 10 through 32, then monotone single-coordinate cap
adjustments around multiplicities 38 through 46 and bands 14 through 21.
Incidence cuts were selected by exact rational comparisons. These searches
do not establish global optimality. They also do not bridge the stronger
written third-order or two-product geometric bounds.

All printed axioms are among `propext`, `Classical.choice`, and `Quot.sound`.
