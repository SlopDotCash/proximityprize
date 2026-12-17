# Swarm 2026-12-16 — ledger of results

What the lanes of this swarm proved in Lean and computed, as stated in their reports under
[`reports/`](reports/). Lanes 00 (repair, in progress), 18 and 19 were still running when this
file was written; their rows follow the report as merged into `claude/fable-swarm-2026-12-16`.
Lanes 22 and 24 have no report yet.

Targets: **(A)** MCA thresholds at `n = 2^30`, rates 1/2, 1/4, 1/8, 1/16, tolerance `2^-128`;
**(B)** list-decoding thresholds at list size `2^-128·|F|`; **(C)** square-root cancellation
for `μ_n ⊂ F_p^×` (Paley/BGK, the `DCEnergyBound` depth ladder). "Moves a bracket" means that
the result changes an endpoint of the length-`2^30` bracket table for the prime fields
`P_BLS ≤ p < 2^256` or for a named benchmark prime. **No row does.** One row (lane 21) gives
new kernel-checked ceilings for a single extension field, which is listed separately.

Every file below exists under `ArkLib/Research/ProximityGap/Frontier/` on the integration
branch. Every theorem name was checked by grep against its file. The theorems were not rebuilt
for this ledger; axiom reports are as stated by each lane (standard axioms only:
`propext`, `Classical.choice`, `Quot.sound`, or a subset).

## 1. Lean

| File | Headline theorems | Plain statement | Unconditional or conditional | Target | Moves a bracket |
|---|---|---|---|---|---|
| [`_FBGrandLDBox`](../../../ArkLib/Research/ProximityGap/Frontier/_FBGrandLDBox.lean) (lane 00, September result re-ported) | `codeLambda_interleave_eq`, `codeLambda_interleave_le`, `codeLambda_rs_interleave_le`, `codeLambda_prize_rate_half_budget` | Canonical `Code.Lambda` forms of the September list bounds; the interleaved RS list at relative radius `314491699/2^30` (rate 1/2) fits the `2^-128` budget for `|F| ≥ 2^158` | Unconditional | B | No: Johnson-radius floor, below the Lean floor 345,008,792 |
| [`_FBDepthFourSectorDischarge`](../../../ArkLib/Research/ProximityGap/Frontier/_FBDepthFourSectorDischarge.lean) (lane 00, re-ported) | `production_shallow_and_four_le_tenth_wick`, `production_dcEnergyBound_of_deep_centered_bounds` | Depths up to four use under a tenth of the Wick budget; the depth-110 bound follows from centred bounds at the deeper depths | First unconditional (closed arithmetic); second conditional on the deep centred bounds | C | No |
| [`_FBGaloisTransversalitySharpCeiling`](../../../ArkLib/Research/ProximityGap/Frontier/_FBGaloisTransversalitySharpCeiling.lean) (lane 00, re-ported) | `sharp_coverage_log_ceiling`, `sharpSingleRelationCap_eq_crtThreshold` | The Parseval-sharp single-relation coverage cap equals G82's CRT threshold | Unconditional | C | No |
| [`_S16L07NearSidonDepthFiveNoGo`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L07NearSidonDepthFiveNoGo.lean) | `depth5_nearSidon_pair_profile_no_go` | A set with pair concentration ≤ 64 and square-root-scale pair statistics still exceeds the depth-five budget | Unconditional (no-go) | C | No |
| [`_S16L07BilinearSzTDepthFiveConsumer`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L07BilinearSzTDepthFiveConsumer.lean) | `production_depth5_of_bilinearSzT`, `T5_eq_equalSumQuintMass`, `bilinear_chain_fails_at_hbk_scale` | Depth five holds if a weighted Szemerédi–Trotter bound with constant `C` holds and `C·T2 ≤ 2^74`, `sup r3 ≤ 2^53` | Conditional on `BilinearSzT Γ C` and the two numeric bounds; the last theorem is an unconditional no-go | C | No |
| [`_S16L07BilinearConstantCeiling`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L07BilinearConstantCeiling.lean) | `bilinear_chain_constant_ceiling`, `lewko_constant_energy_threshold`, `T2_ge_card_sq` | The bilinear chain fails for every `C ≥ 2^15` (exact ceiling `2^14.43`); with `C ≥ 27` every `T2 ≥ 2^70` fails | Unconditional (no-go) | C | No |
| [`_S16L08VinogradovSubgroupSystems`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L08VinogradovSubgroupSystems.lean) | `lewko_exponent_never_beats_trivial`, `rEnergy_le_card_pow_mul_vinoCount`, `vinoCount_eq_of_Icc_subset` | Vinogradov-system transfers never beat the trivial energy bound; the system is diagonal from degree `n − 1` | Unconditional | C | No |
| [`_S16L08ConstantOneCounterexample`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L08ConstantOneCounterexample.lean) | `not_dcEnergyBound_mu32_two` | `DCEnergyBound μ_32 2` is false in `F_449` | Unconditional (small field, `θ ≈ 0.57`) | C | No |
| [`_S16L08ConstantKPeriodBound`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L08ConstantKPeriodBound.lean) | `production_nearRamanujan_of_depth89`, `production_worstCase_depth7`, `…_depth20`, `…_depth89`, `production_depthFive_ceiling_of_depth20` | A constant-`K` energy bound at one depth gives the period bound with constant `2.05·K` (depth 89), and the depth-five ceiling's input at `K = 1400` (depth 20) | Conditional on `DCEnergyBoundWithConstant G r K` at one depth, `2^158 ≤ q ≤ 3·2^158` | C | No |
| [`_S16L08CubicTwistDepthTwo`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L08CubicTwistDepthTwo.lean) | `cubic_pair_classification`, `linear_pair_violates_cubic` | At depth two the `{1,3}` system has only diagonal solutions in every field with `3 ≠ 0` | Unconditional | C | No |
| [`_S16L10FunctionFieldSubfieldWall`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L10FunctionFieldSubfieldWall.lean) | `exists_subfield_period_eq_card`, `salem_constant_ge_of_subfield`, `two_pow_le_of_dvd_pow_sub_one`, `fixedDepth_moment_compatible_trivial` | With a proper subfield the wall fails (a period equals `|K| − 1`); fixed-depth moments are compatible with the trivial maximum | Unconditional (countermodels) | C | No |
| [`_S16L11TowerQuadraticRecursion`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L11TowerQuadraticRecursion.lean) | `child_quadratic`, `barrier_tight`, `barrier_inflation` | Exact cross-level recursion of the periods along the 2-power tower; the barrier estimate is an identity | Unconditional | C | No |
| [`_S16L11DilateProgressionOmega`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L11DilateProgressionOmega.lean) | `exists_period_sq_ge_half`, `exists_large_period_in_progression` | Every progression of `2n` dilates contains a period with `|η|² ≥ n/2` | Unconditional (lower bound) | C | No |
| [`_S16L11LowMomentKurtosis`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L11LowMomentKurtosis.lean) | `l1_floor_of_kurtosis` | Bounded kurtosis pins the first moment at the square-root scale | Unconditional | C | No |
| [`_S16L11TowerBarrierNoGo`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L11TowerBarrierNoGo.lean) | `barrier_optimal`, `iterated_local_bound_ge`, `saturated_model` | No local tower step lowers the bound; the identities hold in a model where every subgroup of `F_p` has maximal period in `F_{p²}` | Unconditional (no-go) | C | No |
| [`_S16L11SiblingMGFTelescoping`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L11SiblingMGFTelescoping.lean) | `telescoping`, `max_lt_of_siblingFactorization` | The leaf exponential moment is the base moment times sibling ratios; the maximum bound follows from sibling factorisation | `telescoping` unconditional; the second conditional on `SiblingMGFFactorization` | C | No |
| [`_S16L12PrizePrimePhiSidon`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L12PrizePrimePhiSidon.lean) | `phiWindowInjective_iff_additiveEnergy_eq`, `phiWindowInjective_congr`, `accidents_card_eq_zero_of_phiWindowInjective` | At each of the three moduli, `PhiWindowInjective` is equivalent to `E2(μ_{2^30}) = 3n² − 3n`, independent of the generator; it empties the rung-2 accident set | Equivalences unconditional; the accident statement conditional on `PhiWindowInjective` (established by computation, §2.1) | C | No |
| [`_S16L12Order16SpectrumExactBoundary`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L12Order16SpectrumExactBoundary.lean) | `exists_collision_iff`, `exceptional16`, `spectrumVal_injOn_of_not_mem` | For `p ≡ 1 (mod 16)` the order-16 weight-{1,3} spectrum map collides iff `p` is one of 34 primes (largest 4049) | Unconditional | C | No |
| [`_S16L13PullbackSyzygyGap`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L13PullbackSyzygyGap.lean) | `hasSyz_expand_iff`, `minSyz_expand`, `pullback_gap_scaling`, `middle_band_occupant_193` | Pullback under `X ↦ X^m` multiplies syzygy degree and gap by `m`; an explicit middle-band occupant over `F_193` | Unconditional | A (region-level, already-dead strip route) | No |
| [`_S16L13CurveBookkeepingNoGo`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L13CurveBookkeepingNoGo.lean) | `weil_error_exceeds_budget`, `split_pencil_delta_budget` | For `q < 2^258` the Hasse–Weil error of any positive-genus curve exceeds the whole budget | Unconditional (no-go) | A, B | No |
| [`_S16L14KTCosetGraphAbelian`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L14KTCosetGraphAbelian.lean) | `ktWalk_addChar`, `pair_gap_iff_period_bound`, `sum_ktEigen_pow` | The Kopparty–Tamo walk is diagonalised by additive characters; its spectral gap is the period bound; its trace is the relation count | Unconditional | C | No |
| [`_S16L17PsumFiberTorsionCoset`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L17PsumFiberTorsionCoset.lean) | `psumFiber_card_le_two_pow`, `asIsolatedBound_two_pow`, `cosetFamilyBound_two_pow` | Every power-sum class fibre on 2-power roots of unity is one torsion-coset family; discharges `ASIsolatedBound` and `CosetFamilyBound` of `ClassChartBounds` with constant 1 | Unconditional, characteristic zero | B | No |
| [`_S16L17OddNewtonAccidentFree`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L17OddNewtonAccidentFree.lean) | `finset_eq_of_odd_psum_eq` | Two antipode-free sets of total size `≤ 2z` with equal odd power sums up to `2z − 1` are equal | Unconditional, any field where the odd integers below `2z` are nonzero | B | No |
| [`_S16L18PolygonInvolution`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L18PolygonInvolution.lean) | `reedSolomonFrame_not_isHigherMDS_three_of_involution`, `involutionDet_doubling`, `fold_three_codewords`, `tight_mds3_iff_balanced` | Three disjoint point pairs in involution break order-3 higher MDS over every field; family T is such a configuration; every foldable domain has three close codewords at rate 1/2 | Unconditional | B (below Johnson) | No |
| [`_S16L20ResultantRootMultiplicity`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L20ResultantRootMultiplicity.lean) | `prime_pow_card_dvd_patternResultant` | If `g` vanishes at `|T|` odd powers of a root of `X^{2^k} + 1` mod `p`, then `p^{|T|}` divides the resultant | Unconditional | C | No |
| [`_S16L20SharpAveragedLedger`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L20SharpAveragedLedger.lean) | `sum_excAt_le`, `badPrime_card_le` | Sharp averaged bound on the excess energy over a set of primes, and the resulting count of exceptional primes | Unconditional | C | No |
| [`_S16L20DepthFiveSixAlmostAllPrimes`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L20DepthFiveSixAlmostAllPrimes.lean) | `production_badPrimes_card_le`, `production_badPrimes_proportion`, `production_dcEnergyBound_of_centered_bounds_from_seven` | At most `2^97` primes `≥ 2^158` are exceptional at depth 5 or 6; outside them the ladder starts at depth 7 | Count unconditional; proportion conditional on `2^122 ≤ |P|` (not proved); ladder conditional on depths 7–110 | C (almost-all; settles no target) | No |
| [`_S16L21ExtensionFieldBaseDomain`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L21ExtensionFieldBaseDomain.lean) | `not_dcEnergyBound_of_subfield`, `goldilocks_cubic_wall_hypothesis`, `dcEnergyBound_of_normSq_le_three`, `card_bad_scalars_le` | `DCEnergyBound` fails over an extension with base-field domain (Goldilocks³ at `r = 3`); base-valued lines have at most `|K|` bad scalars | Unconditional except `dcEnergyBound_of_normSq_le_three` (conditional on `‖η_b‖² ≤ 3n`) | C, A (extension fields) | No |
| [`_S16L21ConstantIndexWall`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L21ConstantIndexWall.lean) | `dcEnergyBound_constIndex_le_four` | For subgroups of index 2 to 4 in a field with `q ≥ 16`, the wall holds at every depth | Unconditional | C (index ≤ 4 only, not the prize regime) | No |
| [`_S16L21PoleLineCeiling`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L21PoleLineCeiling.lean) | `epsMCA_ge_pole_line`, `epsMCA_pole_ceiling_p0_sextic`, `…_quarter`, `…_eighth`, `…_sixteenth`, `epsMCA_pole_ceiling_galoisField` | Over `F` with `|F| = (3·2^30+1)^6` and the domain in the base field, `2^-128 < ε_MCA` at 503,054,336 / 776,470,528 / 919,601,152 / 993,787,904 errors | Unconditional, for that field only | A (extension field) | Not the prime table; new kernel-checked ceilings for `F_{p0^6}`, 17.04M / 16.25M / 7.34M / 6.55M below the field-generic Lean ceilings |
| [`_S16L23CollaborativeDictionary`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L23CollaborativeDictionary.lean) | `mcaEvent_iff_fold_not_joint`, `keySol_cross`, `joint_iff_fold_and_direction`, `direction_of_solution` | Exact dictionary between the MCA event and syndrome-based collaborative decoding; worst-case content only up to `2e < r` | Unconditional | A | No |

## 2. Probe-backed results that matter

Labels follow the reports: [C] exact or certified computation with script and recorded output;
[S] statistical. Only the results the synthesis brief asked for, plus their direct context.

### 2.1 Lane 12: `PhiWindowInjective` at the three length-`2^30` moduli [C]

The full half-window tables (536,870,912 values each) were computed exactly, sorted, and have
`collision_count = 0` at all three moduli:

- the G139 certificate prime `2^30(2^128 + 263) + 1`. The image hash `47e60af0…bbc6a` matches
  the archived external one, whose data were never in the repository, so that claim is now
  independently reproduced;
- the first designated prime `PrizeShapePrimeP30` (image hash `9d76b8f5…3bf0`);
- the second designated prime `PrizeShapePrimeP30Second` (image hash `50a63e01…dec3`).

With `phiWindowInjective_iff_additiveEnergy_eq` this gives `E2(μ_{2^30}) = 3n² − 3n` at these
three primes: every nonzero difference of `μ_{2^30}` has at most two representations. The
first two moments of the Phi table match a field-independent identity at all three moduli, an
independent arithmetic check. This is a computation, not a kernel proof, and it is a rung-2
statement: it gives no MCA or list threshold.
[Lane 12 summary items 1–3](reports/lane-12.md) ·
[`s16_l12_phi_window.c`](../../../scripts/probes/s16_l12_phi_window.c) ·
[`_out_s16_l12_phi_window.txt`](../../../scripts/probes/_out_s16_l12_phi_window.txt)

Exact exceptional-prime sets on small domains [C]:

| n | primes where `PhiWindowInjective` fails | largest | primes where weight-{1,3} spectra collide | largest |
|---|---:|---:|---:|---:|
| 16 | 6 | 337 | 34 (also Lean, `exists_collision_iff`) | 4049 |
| 32 | 37 | 21,523,361 | 1009 | 14,394,433 |
| 64 | 188 | 926,510,094,425,921 | 24,458 | 2,019,560,579,892,929 |

### 2.2 Lane 08: constant-one `DCEnergyBound` census and the Lean counterexample

- [L] `not_dcEnergyBound_mu32_two`: `μ_32 ⊂ F_449`, depth 2, `θ ≈ 0.57`. Small field only.
- [C] In integer-exact censuses the constant-one bound fails for 10% to 35% of primes at
  `n = 64 … 1024` (`θ ≈ 0.32–0.46`). At `n = 2048, 4096` it fails at each depth 2 to 5 for 34% to
  47% of primes. The least constant `K*` that makes depths 2 to 30 hold has its 90% quantile
  at most 1.09 in every cell.
- [H] (heuristic, not a probe) lane 08's independent-coset model puts the production failure
  probability near 0.4 per prime and `K* ≈ 1.045` at the 99.9% quantile.
- Lane 08 classified the 80 modules that mention the bound. No Lean statement except the
  already-refuted `UniformSubgroupWickBudget` claims it for every prime.

[Lane 08 §4, §7–8, §10](reports/lane-08.md) ·
[`s16_l08_dc_fluctuation.py`](../../../scripts/probes/s16_l08_dc_fluctuation.py) ·
[`s16_l08_small_violation.py`](../../../scripts/probes/s16_l08_small_violation.py)

### 2.3 Lane 21: extension-field MCA ceilings, and the field each holds for

All entries are first-failure upper bounds (`2^-128 < ε_MCA` at that error count), `n = 2^30`,
domain inside the base field. None concerns a prime field.

| Field | Evidence | 1/2 | 1/4 | 1/8 | 1/16 |
|---|---|---:|---:|---:|---:|
| `F_{p0^6}`, `p0 = 3·2^30 + 1` | Lean, kernel-checked (`epsMCA_pole_ceiling_p0_sextic{,_quarter,_eighth,_sixteenth}`) | 503,054,336 | 776,470,528 | 919,601,152 | 993,787,904 |
| `F_{p0^6}` | certified probe, same pole-line argument | 502,973,390 | 776,367,361 | 919,326,371 | 993,614,487 |
| `F_{p0^5}` | certified probe (CS25 Thm 3) | 502,974,251 | 776,368,174 | 919,327,035 | 993,615,004 |
| `F_{p0^e}`, `e = 6, 7, 8` | certified probe (CS25) | `502,974,251 + (e − 5)` | `776,368,174 + (e − 5)` | `919,327,035 + (e − 5)` | 993,615,004 to …008 |
| Goldilocks³ | probe (CS25) | generic | 791,360,786 | generic | generic |
| Goldilocks⁴ | probe (CS25) | generic | 791,360,787 | generic | generic |
| any field, `|F| < 2^256` (context) | Lean, field-generic (`McaPoleProduction.production_all`, `SponsorPaddedDeepMca.production`) | 520,093,680 | 792,723,457 | 926,941,185 | 1,000,341,505 |

"Generic" means no improvement on the field-generic Lean ceiling. The certified probe uses
Robbins' two-sided Stirling bound in 300-bit interval arithmetic; the smallest margin is 0.55
nats. `F_{p0^5}` has no published MCA floor (`n/|F| = 2^-127.9`, so not even the
unique-decoding floor applies). For comparison, the designated prime 1 (budget `2^30`) has the
in-tree Lean ceilings 313,174,699 / 480,946,859 / 536,870,912 / 536,870,912
(`DesignatedPrimeJohnson.first_four`).
[Lane 21 §8.2, §8.4](reports/lane-21.md) ·
[`s16_l21_certified_ceilings.py`](../../../scripts/probes/s16_l21_certified_ceilings.py) ·
[`s16_l21_extension_brackets.py`](../../../scripts/probes/s16_l21_extension_brackets.py)

### 2.4 Lane 18: classification of order-3 higher-MDS failures on `μ_{2^ν}`

- [C] Theorem A (exact probe, uniform for `n ≥ 16`): every primitive triple of pairs in
  involution on `μ_{2^ν}` lies in one of four torsion-coset families. P is common product,
  D antipodal, M mirror, and T is new: `{c, cSU}, {cS, cU²}, {cS², −cU}`, generically with
  trivial dihedral stabiliser. At `n = 64` the marked counts are P 28,320, T 3,360, M 2,520,
  D 420, plus overlaps.
- [C] Theorem B (exact probe, not kernel-checked): for every `n = 2^ν`, a point other than the
  centre and off the circle lies on at most three chords of the regular `n`-gon (IL_3). This
  makes the `c = 3` column of the list inverse survey's Corollary R1 unconditional in
  characteristic zero, and over `F_p` for `p ≡ 1 (mod n)`, `p > 12^{n/2}`. It concerns lists at
  agreement `k + 1` only.
- [C] Accidental order-3 failures on `μ_32` occur up to `p = 156,353`; IL_3 fails mod `p` up to
  32,257.
- [L] counterpart: the families and the involution criterion are in `_S16L18PolygonInvolution`
  (row above).

[Lane 18 §1](reports/lane-18.md) ·
[`s16_l18_polygon_concurrency.py`](../../../scripts/probes/s16_l18_polygon_concurrency.py) ·
[`s16_l18_mds3_psweep.py`](../../../scripts/probes/s16_l18_mds3_psweep.py)

### 2.5 Lane 19: audit bracket table at length `2^30`, as of `e104039bb8`

Inclusive bounds on the first failing error count, every smooth domain, every prime
`P_BLS ≤ p < 2^256`, every positive width. Lane 19 rebuilt the Lean floors; ceilings marked †
were compiled as imports, not rebuilt. Verdict: no WRONG items; several commit titles
OVERSTATED; every written floor moved in the range is UNVERIFIED-WRITTEN.

MCA:

| Rate | Lean floor | Written floor | Lean ceiling † | Written-only ceiling |
|---|---:|---:|---:|---|
| 1/2 | 334,447,657 | 344,548,886 | 520,093,680 | 520,093,677 (520,093,638 for `p < 2^255`) |
| 1/4 | 576,430,942 | 588,103,005 | 792,723,457 | 792,723,456 for `p < 2^255` and `q < 1.18782·2^255` |
| 1/8 | 739,320,307 | 751,767,825 | 926,941,185 | — |
| 1/16 | 847,967,371 | 860,030,152 | 1,000,341,505 | — |

Lean floor theorem: `PositiveJetCoverMca.production`.

List decoding:

| Rate | Lean floor, `p ≥ P_BLS` | Lean floor, `p ≥ 2^255` | Written floor | Lean ceiling † | Written-only ceiling |
|---|---:|---:|---:|---:|---:|
| 1/2 | 345,008,792 (`FlagBlsHalf104.bracket`) | 345,008,792 (345,352,567 for `p ≥ 31·2^251`) | 351,392,825 | 524,287,996 | 524,287,967 |
| 1/4 | 591,291,769 (`LowerRateExchange.bracket`) | 591,367,086 | 599,662,225 | 794,820,609 | — |
| 1/8 | 753,993,936 (`FlagBlsEighth.bracket`) | 754,062,350 | 763,069,706 | 931,135,489 | — |
| 1/16 | 860,761,853 (`FlagBlsSixteenth.bracket`) | 860,825,294 | 869,444,372 | 1,002,438,657 | — |

Second designated prime `P2`, MCA rate 1/4: Lean bracket [530,085,877, 553,648,129]
(`SecondPrimeQuarterAnswer.quarter_answer`), written floor 536,020,001.

No cell is closed. The narrowest Lean bracket is list 1/16 (141,676,804 errors wide). No
endpoint at length `2^30` is probe-backed. Formalising the written floors would narrow the MCA
brackets by 10.1M–12.4M and the list brackets by 6.4M–9.1M, and would close no cell.

Location of the cited theorems: `PositiveJetCoverMca`, `FlagBlsHalf104`, `FlagBlsEighth`,
`FlagBlsSixteenth`, `SecondPrimeQuarterAnswer` and `FieldSizeProjection` exist on `main` but
not on the integration branch `claude/fable-swarm-2026-12-16` (checked with `git show main:…`).
`LowerRateExchange.bracket`, `McaPoleProduction.production_all` and
`SponsorPaddedDeepMca.production` are on both.
[Lane 19 §1, §3](reports/lane-19.md)

### 2.6 Lane 20: almost-all-primes counts

- [L] `production_badPrimes_card_le`: in every finite set of primes `≥ 2^158`, at most `2^97`
  have `excAt 29 5 ≥ 2^229` or `excAt 29 6 ≥ 2^258`. Unconditional. Lane 20 estimates about `2^122.2`
  primes `≡ 1 (mod 2^30)` in `[2^158, 2^159)` from the prime number theorem in progressions
  (heuristic, not proved at this modulus), which would make this a `2^-25` proportion. The
  proportion theorem assumes `2^122 ≤ |P|` for that reason.
- [C] Depth ledger: averaging works through depth 6, is marginal at 7 and fails at 8 for
  `P = 2^158` (9, 10 and 11 at `P = 2^192, 2^224, 2^256`).
- [S] A randomized depth-five test (`N = 2^27` samples) passed at `P1`, `P2` and the BLS12-381
  scalar field. If `E5(p) ≥ 2^229` it would pass with probability at most `4.2·10^-14`. This is
  statistical evidence about pseudo-random samples. It certifies nothing in the kernel and does
  not discharge `h5`.
- Quantifier check: an almost-all statement settles none of (A), (B), (C), which are stated for
  given fields.

[Lane 20 §3, §4, §6.1](reports/lane-20.md) ·
[`s16_l20_depth_ledger.py`](../../../scripts/probes/s16_l20_depth_ledger.py) ·
[`s16_l20_birthday_certificate.py`](../../../scripts/probes/s16_l20_birthday_certificate.py)

### 2.7 Other computations cited in DISPROOFS.md

- Lane 13 [C]: 1680 primitive middle-band triples on `μ_24`, `d = 8`, certified in
  characteristic zero at 25 primes; none is a pullback; 1056 have trivial dihedral stabiliser.
- Lane 17 [C]: on `μ_64` the accident primes for two congruences are exactly
  `{193, 257, 449, 577, 641, 769, 1409, 2113, 7937, 65537}`, and for three `{193, 257, 449}`.
  On `μ_128` (scan to `2·10^8`, incomplete) there are accidents at 6,700,417 and 65,456,257.
- Lane 11 [C]: the second-order coefficient of the maximum period is `0.508 ± 0.014` over 1,464
  primes, the independent-leaf value, not the branching-random-walk value `3/2`.
- Lane 23 [C]: four `μ_8` witnesses separating decoder failure from MCA badness.
