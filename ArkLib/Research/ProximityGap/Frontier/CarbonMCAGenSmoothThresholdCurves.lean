/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.SmoothProductionMcaExecutable
import ArkLib.Research.ProximityGap.Frontier.ThreeRatesTwoHeadCorollary
import ArkLib.Research.ProximityGap.Frontier.DegreeTenDeficitWindow
import ArkLib.Research.ProximityGap.Frontier.DimensionThreeHeadWindow
import ArkLib.Research.ProximityGap.Frontier.SharpApolarMCA
import ArkLib.Research.ProximityGap.Frontier.SmoothCosetFourHeadMass

/-!
# Further MCA threshold windows at `n = 2 ^ 30`: all-field rate `1/2`, a smooth rate-`1/16`
bracket, and four-head ceilings

Write `B = ⌊|F| / 2 ^ 128⌋`. This module adds budget windows in which the 128-bit MCA threshold
`mcaDeltaStar` is known exactly or bracketed at `n = 2 ^ 30`. It does not determine the threshold
curve. The two designated primes have `B = 2 ^ 30` and `B = 2 ^ 31`; no result here bounds one of
their open thresholds. The bad-scalar caps and attacks used were already on `main`
(`SharpApolarMCA`, `TwoHeadLinearBudget`, `SpikeFloor`, `DegreeTenDeficitWindow`,
`SmoothCosetFourHeadMass`, `ExceptionalHeadLocatorMass`); the new content is their combination for
more fields, domains and budgets.

1. **Every finite field and every injective `2 ^ 30`-point domain, unique-decoding range**
   (`universal_spike_exact_eps`, `universal_spike_classification`, `rate_half_all_field_curve`,
   `rate_half_seam_bracket`): `epsMCA = (e + 1) / |F|` for `1 ≤ k ≤ 2 ^ 29` and
   `e ≤ 268,435,454`; `mcaDeltaStar = B / 2 ^ 30` for `B ≤ 268,435,455` and `1 ≤ k ≤ 2 ^ 29`;
   at `k = 2 ^ 29`, `mcaDeltaStar = 1 / 4` for `268,435,458 ≤ B ≤ 536,870,913`, and a one-step
   bracket `[268435455 / 2 ^ 30, 268435456 / 2 ^ 30]` for `B ∈ {268435456, 268435457}`. On `main`
   these were proved for prime-field power domains (`ApolarSpikeBudgetRange`,
   `RateHalfApolarThreshold`) or for `k < n / 3` (`ApolarAllFieldPlateau`).
2. **Rate `1/16` (`k = 2 ^ 26`) on every smooth domain, `1,220,000,050 ≤ B ≤ 1,565,873,493`**
   (`smooth_deficit_supremum_bracket`, `smooth_rate_sixteenth_bridge_curve`): a two-sided bracket
   `[bridgeLower B / 2 ^ 30, min 671088640 (B / 2) / 2 ^ 30]` for `mcaDeltaStar` at every budget of
   the window, of width 24 errors through `1,332,920,935` and one error from `1,454,025,385`. These
   are brackets, not exact values. `SmoothCubicCharacteristic.characteristic` replaces the
   prime-field hypothesis of `DegreeTenDeficitWindow`.
3. **Evaluator** (`extendedKnownCount`, `extendedKnownCount_correct`): extends
   `SmoothProductionMcaExecutable.knownCount` by the windows of item 1 and the three-head slope of
   `DimensionThreeHeadWindow` (`2 ≤ k ≤ 2 ^ 26`), with soundness against `RankReview.mcaAnswer`.
4. **Upper bounds only** (`coset_mass_three_rates`, `smooth_four_head_ceiling`,
   `production_rate_sixteenth_four_head_ceiling`, `production_rate_sixteenth_above_2n_plateau`,
   `general_many_head_ceiling`): the four-head attack of `SmoothCosetFourHeadMass` extended to
   `q = 64` and to abstract smooth domains, giving `mcaDeltaStar ≤ 742,391,809 / 2 ^ 30` at rate
   `1/16` for `B ≤ 2,327,838,727`. For `B ≤ 2,227,175,427` the three-head row of
   `general_many_head_ceiling` is at least as small. `general_many_head_ceiling` repackages
   `ExceptionalHeadLocatorMass.over_budget_128` and needs `B < m * (n - k)`, so at `n = 2 ^ 30` it
   stops below `B = 2 ^ 58`. No matching safety bound is proved.
5. **Prime fields at `n = 2 ^ (a * (2 * m + 3))`** (`prime_smooth_char_gt_two_mul_of_odd_factor`,
   `smooth_prime_two_head_nonfermat_dyadic`): a prime with a smooth domain of that size satisfies
   `2 * n < p`, which discharges the characteristic hypothesis of
   `ThreeRatesTwoHeadCorollary.classification_domain`.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.CarbonMCAGenSmoothThresholdCurves

open Finset Polynomial Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open ArkLib.ProximityGap.Frontier
open HalfPredecessorBadEventRichPointBridge
open ProximityPrize
open scoped NNReal ENNReal

/-- Production block length `2 ^ 30 = 1,073,741,824`. -/
abbrev nProd : ℕ := 1073741824

/-- Sponsor 128-bit security tolerance `2 ^ (-128)`. -/
noncomputable abbrev tol128 : ℝ≥0∞ := 1 / (2 : ℝ≥0∞) ^ 128

private theorem tol128_eq_prize : ((prizeThreshold : ℝ≥0) : ℝ≥0∞) = tol128 := by
  norm_num [prizeThreshold, tol128]

/-! ## §1 All-field, all-domain Rate `1/2` curve and universal spike law at `n = 2 ^ 30` -/

private theorem universal_spike_fin {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (D : Fin nProd ↪ F) {k e : ℕ} (hk1 : 1 ≤ k) (hk_hi : k ≤ 536870912) (he : e ≤ 268435454) :
    epsMCA (F := F) (ReedSolomon.code D k : Set (Fin nProd → F)) ((e : ℝ≥0) / nProd) =
      ((e + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  have hceil : ⌈(1 - (e : ℝ≥0) / nProd) * (Fintype.card (Fin nProd) : ℝ≥0)⌉₊ = nProd - e := by
    have h := TwoCorePackingThreshold.agreement_ceiling e
      (by unfold TwoCorePackingThreshold.domainLength; omega)
    simpa [nProd] using h
  apply le_antisymm
  · by_cases he0 : e = 0
    · subst e
      rw [← BoundarySecurityBudget.rsCode_eq_code]
      exact SpikeFloor.epsMCA_le_j_div_card (j := 1) (SpikeFloor.rsCode D k)
        (SpikeFloor.rsCode_noWeightLE D (by dsimp [nProd]; omega)) (by simp)
    have hmon := DimensionRaiseMCA.eps_mono_dimension D hk1 hk_hi ((e : ℝ≥0) / nProd)
      (by rw [hceil]; dsimp [nProd]; omega)
    refine hmon.trans (epsMCA_le_of_badCount_le _ _ (e + 1) ?_)
    intro u
    let fam := canonicalBadScalarRichPointFamily D (k := 536870912)
      ((e : ℝ≥0) / nProd) u (by decide)
    change fam.G.card ≤ e + 1
    by_cases he1 : e = 1
    · subst e
      have hb := SharpApolarMCA.family_bound_power 2 (by decide) fam fam.G Subset.rfl
        (e := 1) (d := 536870911) (by decide) (by decide) (by decide)
        (by rw [Fintype.card_fin]; decide)
        (by rw [hceil, Fintype.card_fin])
        (by rw [Fintype.card_fin]; decide)
      exact hb.trans (by decide)
    · have hb := SharpApolarMCA.family_bound fam fam.G Subset.rfl
        (e := e) (d := 536870911) (by omega) (by omega) (by decide)
        (by rw [Fintype.card_fin]; decide)
        (by rw [hceil, Fintype.card_fin])
        (by rw [Fintype.card_fin]; dsimp [nProd]; omega)
      have hquot : 3 * (e / (536870911 + 2 - 2 * e) + 1) ≤ e + 1 := by
        by_cases hhigh : e ≤ 268435451
        · have hden : 11 ≤ 536870911 + 2 - 2 * e := by omega
          have hdiv : e / (536870911 + 2 - 2 * e) ≤ e / 11 := Nat.div_le_div_left hden (by decide)
          omega
        · interval_cases e <;> decide
      exact hb.trans (max_le le_rfl hquot)
  · rw [← BoundarySecurityBudget.rsCode_eq_code]
    let positions : Fin (e + 1) ↪ Fin nProd := Fin.castLEEmb (by dsimp [nProd]; omega)
    exact SpikeFloor.epsMCA_ge_j_div_card (j := e + 1) (SpikeFloor.rsCode D k)
      (SpikeFloor.rsCode_noWeightLE D (by dsimp [nProd]; omega))
      (by simp [Fintype.card_fin])
      (by omega) (by rw [Fintype.card_fin]; dsimp [nProd]; omega)
      positions (positions.trans D) (b := (1 : F)) one_ne_zero

/-- **Universal spike-regime exact MCA error at `n = 2 ^ 30`.**
Over *every* finite field `F` and *every* injective domain `D : I ↪ F` of size `2 ^ 30`, for
*every* dimension `1 ≤ k ≤ 2 ^ 29` (even or odd) and every error count `0 ≤ e ≤ 268,435,454`,
`epsMCA` at positive interleaving width equals `(e + 1) / |F|`. -/
theorem universal_spike_exact_eps
    {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) (hn : Fintype.card I = nProd) {k e : ℕ}
    (hk1 : 1 ≤ k) (hk_hi : k ≤ 536870912) (he : e ≤ 268435454)
    (width : ℕ) [NeZero width] :
    epsMCA (F := F) ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
      ((e : ℝ≥0) / nProd) = ((e + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  rw [epsMCA_interleaved_eq]
  let eqv := (Fintype.equivFinOfCardEq hn).symm
  let x : Fin nProd ↪ F := eqv.toEmbedding.trans D
  rw [MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq eqv x D (fun _ => rfl)]
  exact universal_spike_fin x hk1 hk_hi he

/-- **Universal spike-regime operational threshold (`0 ≤ B ≤ 268,435,455`).**
For *every* finite field `F`, *every* injective `2 ^ 30`-point domain `D`, and *every* dimension
`1 ≤ k ≤ 2 ^ 29`, when `|F| / 2 ^ 128 = B ≤ 268,435,455` the exact 128-bit MCA threshold is
`B / 2 ^ 30`. -/
theorem universal_spike_classification
    {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) (hn : Fintype.card I = nProd) {k B : ℕ}
    (hk1 : 1 ≤ k) (hk_hi : k ≤ 536870912)
    (hB : Fintype.card F / 2 ^ 128 = B) (hB_hi : B ≤ 268435455)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width)
    let r : ℝ≥0 := ((B : ℕ) : ℝ≥0) / nProd
    mcaDeltaStar (F := F) C tol128 = r ∧ ∀ δ : ℝ≥0, epsMCA (F := F) C δ ≤ tol128 ↔ δ < r := by
  classical
  let C₀ := (ReedSolomon.code D k : Set (I → F))
  let r : ℝ≥0 := ((B : ℕ) : ℝ≥0) / nProd
  have hratio (l : ℕ) : ((l : ℝ≥0∞) / Fintype.card F ≤ tol128) ↔ l ≤ B := by
    rw [← hB]
    simpa only [tol128, Nat.cast_pow, Nat.cast_ofNat] using
      BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos (by decide : 0 < 2 ^ 128)
  have hbad : tol128 < epsMCA (F := F) C₀ r := by
    by_cases hlt : B ≤ 268435454
    · have hm := universal_spike_exact_eps D hn hk1 hk_hi hlt 1
      rw [epsMCA_interleaved_eq] at hm
      rw [show r = ((B : ℕ) : ℝ≥0) / nProd from rfl, hm]
      exact lt_of_not_ge fun h => (by omega : ¬ B + 1 ≤ B) ((hratio _).1 h)
    · have hBeq : B = 268435455 := by omega
      dsimp only [C₀]
      let eqv := (Fintype.equivFinOfCardEq hn).symm
      let x : Fin nProd ↪ F := eqv.toEmbedding.trans D
      rw [MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq eqv x D (fun _ => rfl),
        ← BoundarySecurityBudget.rsCode_eq_code]
      let pos : Fin (B + 1) ↪ Fin nProd := Fin.castLEEmb (by dsimp [nProd]; omega)
      have hge := SpikeFloor.epsMCA_ge_j_div_card (δ := r) (j := B + 1) (SpikeFloor.rsCode x k)
        (SpikeFloor.rsCode_noWeightLE x (by dsimp [nProd]; omega))
        (by
          dsimp only [r]
          rw [Fintype.card_fin, div_mul_cancel₀ _ (by norm_num [nProd] : (nProd : ℝ≥0) ≠ 0),
            Nat.add_sub_cancel])
        (by omega) (by rw [Fintype.card_fin]; dsimp [nProd]; omega)
        pos (pos.trans x) (b := (1 : F)) one_ne_zero
      refine lt_of_lt_of_le ?_ hge
      exact lt_of_not_ge fun h => (by omega : ¬ B + 1 ≤ B) ((hratio _).1 h)
  have hpin : mcaDeltaStar (F := F) C₀ tol128 = r := by
    by_cases hB0 : B = 0
    · exact le_antisymm (mcaDeltaStar_le_of_bad C₀ _ hbad) (by simp [r, hB0])
    · have hgood : epsMCA (F := F) C₀ (((B - 1 : ℕ) : ℝ≥0) / nProd) ≤ tol128 := by
        have hm := universal_spike_exact_eps D hn hk1 hk_hi (by omega : B - 1 ≤ 268435454) 1
        rw [epsMCA_interleaved_eq] at hm
        exact hm.le.trans ((hratio _).2 (by omega))
      let eqv := (Fintype.equivFinOfCardEq hn).symm
      let x : Fin nProd ↪ F := eqv.toEmbedding.trans D
      have hre := MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq eqv x D (fun _ => rfl) k
      dsimp only [C₀]
      rw [MCAReindexThresholdEquiv.mcaDeltaStar_reindex_reedSolomon_eq eqv x D (fun _ => rfl)]
      apply MCAAdjacentFloorExactPin.mcaDeltaStar_eq_latticeRadius_of_predecessor_good_of_bad
        (a := B) (by omega) (by dsimp [nProd]; omega)
      · rw [← hre]; exact hgood
      · rw [← hre]; exact hbad
  dsimp only
  refine ⟨by rw [mcaDeltaStar_interleaved_eq]; exact hpin, fun δ => ?_⟩
  rw [epsMCA_interleaved_eq]
  refine ⟨fun good => ?_, fun small => ?_⟩
  · by_contra! hge
    exact hbad.not_ge ((epsMCA_mono C₀ hge).trans good)
  · by_contra! bad
    exact small.not_ge (hpin.symm.trans_le (mcaDeltaStar_le_of_bad C₀ _ bad))

/-- **All-field, all-domain Rate `1/2` (`k = 2 ^ 29`) threshold on `0 ≤ B ≤ 536,870,913`.**
Over *every* finite field `F` (including extension fields and characteristic `2`) and *every*
injective `2 ^ 30`-point domain `D : I ↪ F`, at dimension `k = 2 ^ 29`:
- for `0 ≤ B ≤ 268,435,455` or `268,435,458 ≤ B ≤ 536,870,913`, the exact operational threshold is
  `min B 268435456 / 2 ^ 30` (`= 1 / 4` on the plateau);
- on the 2-budget seam `B ∈ {268,435,456, 268,435,457}`, `mcaDeltaStar` is bracketed within one
  Hamming step `[268435455 / 2 ^ 30, 1 / 4]`. -/
theorem rate_half_all_field_curve
    {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) (hn : Fintype.card I = nProd) {B : ℕ}
    (hB : Fintype.card F / 2 ^ 128 = B)
    (hregime : B ≤ 268435455 ∨ (268435458 ≤ B ∧ B ≤ 536870913))
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code D 536870912 : Set (I → F)) ^⋈ (Fin width)
    let r : ℝ≥0 := ((min B 268435456 : ℕ) : ℝ≥0) / nProd
    mcaDeltaStar (F := F) C tol128 = r ∧ ∀ δ : ℝ≥0, epsMCA (F := F) C δ ≤ tol128 ↔ δ < r := by
  classical
  rcases hregime with hlow | ⟨hlo, hhi⟩
  · rw [min_eq_left (by omega : B ≤ 268435456)]
    exact universal_spike_classification D hn (by decide) le_rfl hB hlow width
  · rw [min_eq_right (by omega : 268435456 ≤ B)]
    let C₀ := (ReedSolomon.code D 536870912 : Set (I → F))
    let r : ℝ≥0 := ((268435456 : ℕ) : ℝ≥0) / nProd
    have hratio (l : ℕ) : ((l : ℝ≥0∞) / Fintype.card F ≤ tol128) ↔ l ≤ B := by
      rw [← hB]
      simpa only [tol128, Nat.cast_pow, Nat.cast_ofNat] using
        BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos (by decide : 0 < 2 ^ 128)
    have hbad : tol128 < epsMCA (F := F) C₀ r := by
      have hn' : Fintype.card I = 1073741824 := hn
      have htwo := TwoHeadLinearBudget.errors D (k := 536870912) (e := 268435456)
        (by omega) (by omega) (by omega)
      rw [hn] at htwo
      refine lt_of_lt_of_le ?_ htwo
      exact lt_of_not_ge fun h => (by omega : ¬ 2 * (268435456 + 1) ≤ B) ((hratio _).1 h)
    have hgood : epsMCA (F := F) C₀ (((268435455 : ℕ) : ℝ≥0) / nProd) ≤ tol128 := by
      have hceil :
          805306369 ≤ ⌈(1 - ((268435455 : ℕ) : ℝ≥0) / nProd) * (Fintype.card I : ℝ≥0)⌉₊ := by
        rw [hn]
        have h := TwoCorePackingThreshold.agreement_ceiling 268435455 (by decide)
        rw [Fintype.card_fin] at h
        exact (by omega : 805306369 ≤ 1073741824 - 268435455).trans_eq h.symm
      have hcap : ∀ u : WordStack F (Fin 2) I,
          (canonicalBadScalarRichPointFamily D (k := 536870912)
            (((268435455 : ℕ) : ℝ≥0) / nProd) u (by decide)).G.card ≤ 268435458 :=
        fun u => SharpApolarMCA.rate_half_family _ hn hceil
      exact (epsMCA_le_of_badCount_le C₀ _ 268435458 hcap).trans ((hratio 268435458).2 hlo)
    let eqv := (Fintype.equivFinOfCardEq hn).symm
    let x : Fin nProd ↪ F := eqv.toEmbedding.trans D
    have hre :=
      MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq eqv x D (fun _ => rfl) 536870912
    have hpin : mcaDeltaStar (F := F) C₀ tol128 = r := by
      dsimp only [C₀]
      rw [MCAReindexThresholdEquiv.mcaDeltaStar_reindex_reedSolomon_eq eqv x D (fun _ => rfl)]
      apply MCAAdjacentFloorExactPin.mcaDeltaStar_eq_latticeRadius_of_predecessor_good_of_bad
        (a := 268435456) (by decide) (by decide)
      · rw [← hre]; exact hgood
      · rw [← hre]; exact hbad
    dsimp only
    refine ⟨by rw [mcaDeltaStar_interleaved_eq]; exact hpin, fun δ => ?_⟩
    rw [epsMCA_interleaved_eq]
    refine ⟨fun good => ?_, fun small => ?_⟩
    · by_contra! hge
      exact hbad.not_ge ((epsMCA_mono C₀ hge).trans good)
    · by_contra! bad
      exact small.not_ge (hpin.symm.trans_le (mcaDeltaStar_le_of_bad C₀ _ bad))

/-- **One-step Rate `1/2` seam bracket (`B ∈ {268,435,456, 268,435,457}`).** -/
theorem rate_half_seam_bracket
    {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) (hn : Fintype.card I = nProd) {B : ℕ}
    (hB : Fintype.card F / 2 ^ 128 = B) (hlo : 268435455 ≤ B) (hhi : B ≤ 268435457)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code D 536870912 : Set (I → F)) ^⋈ (Fin width)
    ((268435455 : ℕ) : ℝ≥0) / nProd ≤ mcaDeltaStar (F := F) C tol128 ∧
      mcaDeltaStar (F := F) C tol128 ≤ ((268435456 : ℕ) : ℝ≥0) / nProd := by
  classical
  dsimp only
  rw [mcaDeltaStar_interleaved_eq]
  have hratio (l : ℕ) : ((l : ℝ≥0∞) / Fintype.card F ≤ tol128) ↔ l ≤ B := by
    rw [← hB]
    simpa only [tol128, Nat.cast_pow, Nat.cast_ofNat] using
      BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos (by decide : 0 < 2 ^ 128)
  have hgood : epsMCA (F := F) (ReedSolomon.code D 536870912 : Set (I → F))
      (((268435454 : ℕ) : ℝ≥0) / nProd) ≤ tol128 := by
    have hm := universal_spike_exact_eps D hn (by decide) le_rfl le_rfl 1
    rw [epsMCA_interleaved_eq] at hm
    exact hm.le.trans ((hratio 268435455).2 hlo)
  have hbad : tol128 < epsMCA (F := F) (ReedSolomon.code D 536870912 : Set (I → F))
      (((268435456 : ℕ) : ℝ≥0) / nProd) := by
    have hn' : Fintype.card I = 1073741824 := hn
    have htwo := TwoHeadLinearBudget.errors D (k := 536870912) (e := 268435456)
      (by omega) (by omega) (by omega)
    rw [hn] at htwo
    refine lt_of_lt_of_le ?_ htwo
    exact lt_of_not_ge fun h => (by omega : ¬ 2 * (268435456 + 1) ≤ B) ((hratio _).1 h)
  let eqv := (Fintype.equivFinOfCardEq hn).symm
  let x : Fin nProd ↪ F := eqv.toEmbedding.trans D
  rw [MCAReindexThresholdEquiv.mcaDeltaStar_reindex_reedSolomon_eq eqv x D (fun _ => rfl)]
  have hre :=
    MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq eqv x D (fun _ => rfl) 536870912
  refine ⟨PrizeShapeRateHalfBracket.latticeBoundary_le_mcaDeltaStar_of_predecessor_good
    (a := 268435455) (by decide) (by decide) _ _ (by rw [← hre]; exact hgood),
    mcaDeltaStar_le_of_bad _ _ (by rw [← hre]; exact hbad)⟩

/-! ## §2 All-smooth-field Rate `1/16` bridge (`1,220,000,050 ≤ B ≤ 1,565,873,493`) -/

/-- **All-smooth-field Rate `1/16` deficit bracket.**
Lifts `DegreeTenDeficitWindow.prime_supremum_bracket` (with the tighter `max 48` constant of
`primitive_family_cap`) from prime fields `ZMod p` to *every* smooth finite field
`[ReedSolomon.Smooth D]`. -/
theorem smooth_deficit_supremum_bracket
    {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = nProd) {B e x : ℕ}
    (hB : Fintype.card F / 2 ^ 128 = B) (huB : B ≤ 2013265922)
    (he : e + x = 671088640) (hx : 0 < x) (hl : 610000000 ≤ e)
    (hbudget : 2 * (e + 1) + max 48 (1 + e / (3 * x)) ≤ B)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code D 67108864 : Set (I → F)) ^⋈ (Fin width)
    ((e + 1 : ℕ) : ℝ≥0) / nProd ≤ mcaDeltaStar (F := F) C tol128 ∧
      mcaDeltaStar (F := F) C tol128 ≤ ((min 671088640 (B / 2) : ℕ) : ℝ≥0) / nProd := by
  classical
  have hq_lt : Fintype.card F < 2 ^ 256 := by
    have := Nat.lt_mul_div_succ (Fintype.card F) (by decide : 0 < 2 ^ 128)
    omega
  have hp_char : 1744830589 < ringChar F := by
    have hc := SmoothCubicCharacteristic.characteristic D hn hq_lt
    omega
  have hcap : epsMCA (F := F) ((ReedSolomon.code D 67108864 : Set (I → F)) ^⋈ (Fin width))
      ((e : ℝ≥0) / nProd) ≤ tol128 := by
    rw [epsMCA_interleaved_eq]
    have hcount := epsMCA_le_of_badCount_le
      (ReedSolomon.code D 67108864 : Set (I → F)) ((e : ℝ≥0) / nProd)
      (2 * (e + 1) + max 48 (1 + e / (3 * x)))
      (DegreeTenDeficitWindow.primitive_family_cap D hn (p := ringChar F) hp_char he hx hl)
    have hrat := (BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos
      (by decide : 0 < 2 ^ 128)).2 (hB ▸ hbudget)
    exact hcount.trans (by simpa only [tol128, Nat.cast_pow, Nat.cast_ofNat] using hrat)
  have hlower := ThreeHeadDeficitWindow.successor_le_supremum D hn
    (by unfold TerminalDomainSecurity.n; clear hB; omega) width hcap
  have hbad : tol128 < epsMCA (F := F)
      ((ReedSolomon.code D 67108864 : Set (I → F)) ^⋈ (Fin width))
      (((min 671088640 (B / 2) : ℕ) : ℝ≥0) / nProd) := by
    rw [epsMCA_interleaved_eq]
    have hlB : 1220000050 ≤ B := by
      have := Nat.le_max_left 48 (1 + e / (3 * x))
      omega
    by_cases hh : B / 2 ≤ 671088640
    · rw [min_eq_right hh]
      exact ThreeHeadDeficitWindow.two_head_bad D hn (by omega) hh (by omega)
    · rw [min_eq_left (by omega : 671088640 ≤ B / 2)]
      have eqn : ((671088640 : ℕ) : ℝ≥0) / nProd = 5 / 8 := by norm_num [nProd]
      rw [eqn]
      exact FiveEighthsPlateauThreshold.endpoint_bad D hn (by omega)
  exact ⟨hlower, mcaDeltaStar_le_of_bad _ _ hbad⟩

/-- Closed-form Rate `1/16` safe-predecessor + 1 lower curve across the entire bridge
`1,220,000,050 ≤ B ≤ 1,565,873,493`. -/
def bridgeLower (B : ℕ) : ℕ :=
  if B ≤ 1332920935 then (B - 48) / 2
  else if B ≤ 1342198434 then min (B / 2 - 10576) 671078065
  else if B ≤ 1454025384 then 671088640 - 223696214 / (B - 1342177283)
  else 671088639

/-- **Closed-form all-smooth-field Rate `1/16` bracket (`1,220,000,050 ≤ B ≤ 1,565,873,493`).**
A two-sided bracket, not an exact value, at every budget between `SmoothTwoHeadProduction`
(exact for `B ≤ 1,297,438,039`) and `SmoothCubicBudgetWindow` (exact for
`1,565,873,494 ≤ B ≤ 2,147,483,648`) over *every* smooth finite field (prime or extension), with:
- 24-step width `(B - 48) / 2 .. B / 2` on `1,220,000,050 ≤ B ≤ 1,332,920,935`,
- hyperbolic narrowing `671088640 - ⌊223696214 / (B - 1342177283)⌋` on
  `1,342,198,435 ≤ B ≤ 1,454,025,384`,
- 1-step width `{671088639, 671088640}` across all `111,848,109` budgets
  `1,454,025,385 ≤ B ≤ 1,565,873,493`. -/
theorem smooth_rate_sixteenth_bridge_curve
    {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = nProd) {B : ℕ}
    (hB : Fintype.card F / 2 ^ 128 = B) (hlB : 1220000050 ≤ B) (huB : B ≤ 1565873493)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code D 67108864 : Set (I → F)) ^⋈ (Fin width)
    ((bridgeLower B : ℕ) : ℝ≥0) / nProd ≤ mcaDeltaStar (F := F) C tol128 ∧
      mcaDeltaStar (F := F) C tol128 ≤ ((min 671088640 (B / 2) : ℕ) : ℝ≥0) / nProd := by
  unfold bridgeLower
  split_ifs with h1 h2 h3
  · let e := (B - 48) / 2 - 1
    let x := 671088640 - e
    have hr : e / (3 * x) < 48 :=
      (Nat.div_lt_iff_lt_mul (by dsimp [x, e]; clear hB; omega)).2
        (by dsimp [x, e]; clear hB; omega)
    have hbud : 2 * (e + 1) + max 48 (1 + e / (3 * x)) ≤ B := by
      rw [max_eq_left (by omega)]; dsimp [e]; clear hB; omega
    have h := smooth_deficit_supremum_bracket D hn hB (by clear hB; omega)
      (e := e) (x := x) (by dsimp [x, e]; clear hB; omega) (by dsimp [x, e]; clear hB; omega)
      (by dsimp [e]; clear hB; omega) hbud width
    rwa [show e + 1 = (B - 48) / 2 by dsimp [e]; clear hB; omega] at h
  · by_cases hsub : B ≤ 1342177281
    · rw [min_eq_left (by clear hB; omega : B / 2 - 10576 ≤ 671078065)]
      let e := B / 2 - 10577
      let x := 671088640 - e
      have hx_ge : 10576 ≤ x := by dsimp [x, e]; clear hB; omega
      have hr : e / (3 * x) ≤ 21151 := by
        have hdiv : e / (3 * x) ≤ e / (3 * 10576) :=
          Nat.div_le_div_left (by clear hB; omega : 3 * 10576 ≤ 3 * x) (by decide)
        exact hdiv.trans (by dsimp [e]; clear hB; omega)
      have hbud : 2 * (e + 1) + max 48 (1 + e / (3 * x)) ≤ B := by
        have hmax : max 48 (1 + e / (3 * x)) ≤ 21152 := max_le (by decide) (by clear hB; omega)
        have h2e : 2 * (e + 1) = 2 * (B / 2 - 10576) := by dsimp only [e]; clear hB; omega
        clear hB
        omega
      have h := smooth_deficit_supremum_bracket D hn hB (by clear hB; omega)
        (e := e) (x := x) (by dsimp [x, e]; clear hB; omega) (by clear hB; omega)
        (by dsimp [e]; clear hB; omega) hbud width
      rwa [show e + 1 = B / 2 - 10576 by dsimp [e]; clear hB; omega] at h
    · rw [min_eq_right (by clear hB; omega : 671078065 ≤ B / 2 - 10576)]
      have hc : 2 * (671078064 + 1) + max 48 (1 + 671078064 / (3 * 10576)) = 1342177281 := by
        decide
      exact smooth_deficit_supremum_bracket D hn hB (by clear hB; omega)
        (e := 671078064) (x := 10576) (by decide) (by decide) (by decide)
        (by clear hB; omega) width
  · let q := 223696214 / (B - 1342177283)
    let x := q + 1
    let e := 671088640 - x
    have hden_pos : 21152 ≤ B - 1342177283 := by clear hB; omega
    have hq_le : q ≤ 10575 := by
      dsimp [q]
      exact (Nat.div_le_div_left hden_pos (by decide)).trans (by decide)
    have hx_pos : 1 ≤ x := Nat.succ_pos q
    have hx_le : x ≤ 10576 := Nat.succ_le_succ hq_le
    have he_eq : e + x = 671088640 := Nat.sub_add_cancel (hx_le.trans (by decide))
    have hmul_gt : e < (B - 1342177283) * (3 * x) := by
      have hdiv : 223696215 ≤ (B - 1342177283) * x :=
        Nat.lt_mul_div_succ 223696214 (by clear hB; omega : 0 < B - 1342177283)
      have h3 : 671088645 ≤ 3 * ((B - 1342177283) * x) :=
        Nat.mul_le_mul_left 3 hdiv
      have heq : 3 * ((B - 1342177283) * x) = (B - 1342177283) * (3 * x) := by ring
      have hlt3 : e < 3 * ((B - 1342177283) * x) := by clear hB; omega
      exact hlt3.trans_eq heq
    have hr : e / (3 * x) < B - 1342177283 :=
      (Nat.div_lt_iff_lt_mul (by dsimp only [x]; positivity)).2 hmul_gt
    have hbud : 2 * (e + 1) + max 48 (1 + e / (3 * x)) ≤ B := by
      have hmax : max 48 (1 + e / (3 * x)) ≤ B - 1342177280 :=
        max_le (by clear hB; omega) (by clear hB; omega)
      have h2e : 2 * (e + 1) ≤ 1342177280 := by clear hB; omega
      clear hB
      omega
    have h := smooth_deficit_supremum_bracket D hn hB (by clear hB; omega)
      (e := e) (x := x) he_eq hx_pos (by clear hB; omega) hbud width
    rwa [show e + 1 = 671088640 - q by have : x = q + 1 := rfl; clear hB; omega] at h
  · have h := smooth_deficit_supremum_bracket D hn hB (by clear hB; omega)
      (e := 671088638) (x := 2) (by decide) (by decide) (by decide)
      (by
        have hc : 2 * (671088638 + 1) + max 48 (1 + 671088638 / (3 * 2)) = 1454025385 := by decide
        clear hB; omega) width
    exact h

/-! ## §3 Extended smooth production evaluator (`extendedKnownCount`) -/

/-- Extended closed-form smooth-domain 128-bit MCA boundary evaluator at `n = 2 ^ 30`, strictly
extending `SmoothProductionMcaExecutable.knownCount` with:
- Rate `1/2` (`k = 2 ^ 29`) across `0 ≤ B ≤ 268,435,455` and `268,435,458 ≤ B ≤ 536,870,913`,
- Universal spike exactness across *all* dimensions `1 ≤ k ≤ 2 ^ 29` (even or odd) for
  `0 ≤ B ≤ 268,435,455`,
- Sub-`1/16` exact 3-head slope `B / 3` across all `2 ≤ k ≤ 2 ^ 26` when
  `2,013,265,923 ≤ B ≤ 2,147,483,648` and `3 * (n - B / 3) ≤ n + 2 * k`. -/
def extendedKnownCount (k B : ℕ) : Option ℕ :=
  match SmoothProductionMcaExecutable.knownCount k B with
  | some e => some e
  | none =>
      if k = 536870912 ∧ (B ≤ 268435455 ∨ (268435458 ≤ B ∧ B ≤ 536870913)) then
        some (min B 268435456)
      else if 1 ≤ k ∧ k ≤ 536870912 ∧ B ≤ 268435455 then
        some B
      else if 2 ≤ k ∧ k ≤ 67108864 ∧ 2013265923 ≤ B ∧ B ≤ 2147483648 ∧
          3 * (nProd - B / 3) ≤ nProd + 2 * k then
        some (B / 3)
      else none

/-- `extendedKnownCount` conservatively extends `SmoothProductionMcaExecutable.knownCount`. -/
theorem extendedKnownCount_extends {k B e : ℕ}
    (h : SmoothProductionMcaExecutable.knownCount k B = some e) :
    extendedKnownCount k B = some e := by
  simp [extendedKnownCount, h]

/-- Concrete separation: `extendedKnownCount` resolves Rate `1/2` (`k = 2 ^ 29`) and sub-`1/16`
3-head budgets where `SmoothProductionMcaExecutable.knownCount` returned `none`. -/
theorem extendedKnownCount_strict_examples :
    (SmoothProductionMcaExecutable.knownCount 536870912 300000000 = none ∧
      extendedKnownCount 536870912 300000000 = some 268435456) ∧
    (SmoothProductionMcaExecutable.knownCount 536870912 100000000 = none ∧
      extendedKnownCount 536870912 100000000 = some 100000000) ∧
    (SmoothProductionMcaExecutable.knownCount 33554432 2100000000 = none ∧
      extendedKnownCount 33554432 2100000000 = some 700000000) := by
  decide

/-- **Soundness of `extendedKnownCount` against `RankReview.mcaAnswer` on every smooth domain.** -/
theorem extendedKnownCount_correct
    {I F : Type} [Fintype I] [Nonempty I] [DecidableEq F] [Field F] [Fintype F]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = nProd)
    {k B e : ℕ} (hB : Fintype.card F / 2 ^ 128 = B)
    (h : extendedKnownCount k B = some e) :
    (RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) k).map Fin.val = some e := by
  classical
  let : DecidableEq I := Classical.decEq I
  unfold extendedKnownCount at h
  cases hk : SmoothProductionMcaExecutable.knownCount k B with
  | some e₀ =>
      rw [hk] at h
      cases h
      exact SmoothProductionMcaExecutable.knownCount_correct D hn hB hk
  | none =>
      rw [hk] at h
      dsimp only at h
      split_ifs at h with c1 c2 c3
      · obtain ⟨rfl, hreg⟩ := c1
        cases h
        have hs := (rate_half_all_field_curve D hn hB hreg 1).1
        rw [mcaDeltaStar_interleaved_eq] at hs
        have hins : min B 268435456 < Fintype.card I := by rw [hn]; dsimp [nProd]; omega
        let ix : Fin (Fintype.card I + 1) := ⟨min B 268435456, by omega⟩
        have hv : ix.val = min B 268435456 := rfl
        have hr := SecondPrimeRankReview.rankAnswer_of_interior_supremum D
          (prizeThreshold : ℝ≥0) 536870912 ix hins
          (by rw [hv, hn, tol128_eq_prize]; exact hs)
        exact congrArg (Option.map Fin.val) hr
      · obtain ⟨hk1, hk_hi, hB_hi⟩ := c2
        cases h
        have hs := (universal_spike_classification D hn hk1 hk_hi hB hB_hi 1).1
        rw [mcaDeltaStar_interleaved_eq] at hs
        have hins : B < Fintype.card I := by rw [hn]; dsimp [nProd]; omega
        let ix : Fin (Fintype.card I + 1) := ⟨B, by omega⟩
        have hv : ix.val = B := rfl
        have hr := SecondPrimeRankReview.rankAnswer_of_interior_supremum D
          (prizeThreshold : ℝ≥0) k ix hins
          (by rw [hv, hn, tol128_eq_prize]; exact hs)
        exact congrArg (Option.map Fin.val) hr
      · obtain ⟨hk2, hk_hi, hB_lo, hB_hi, hfit⟩ := c3
        cases h
        have hs := (DimensionThreeHeadWindow.smooth_classification D hn hB hB_lo hB_hi
          hk2 hk_hi hfit 1).1
        rw [mcaDeltaStar_interleaved_eq] at hs
        have hins : B / 3 < Fintype.card I := by rw [hn]; dsimp [nProd]; omega
        let ix : Fin (Fintype.card I + 1) := ⟨B / 3, by omega⟩
        have hv : ix.val = B / 3 := rfl
        have htol : ((prizeThreshold : ℝ≥0) : ℝ≥0∞) = TerminalDomainSecurity.tolerance := by
          norm_num [prizeThreshold, TerminalDomainSecurity.tolerance]
        have hr := SecondPrimeRankReview.rankAnswer_of_interior_supremum D
          (prizeThreshold : ℝ≥0) k ix hins
          (by rw [hv, hn, htol]; exact hs)
        exact congrArg (Option.map Fin.val) hr

/-! ## §4 Smooth four-head ceiling curve above `B = 2n` at rates `1/4`, `1/8`, and `1/16` -/

private theorem bucket_card_three {q : ℕ} (hq : q = 16 ∨ q = 32 ∨ q = 64) (j : Fin 4) :
    (univ.filter (fun t : Fin q => SmoothFourHeadFibers.bucket (q / 16) t.val = j)).card =
      (![3, 3, 3, q - 9] : Fin 4 → ℕ) j := by
  rcases hq with rfl | rfl | rfl <;> fin_cases j <;> decide

/-- **Three-rate smooth coset four-head mass (`q ∈ {16, 32, 64}`, rates `1/4`, `1/8`, `1/16`).**
Extends `SmoothCosetFourHeadMass.coset_mass` from `q ∈ {16, 32}` to include `q = 64`. -/
theorem coset_mass_three_rates
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {s q : ℕ} [NeZero s] [NeZero q] (hs : 2 ≤ s) (hqv : q = 16 ∨ q = 32 ∨ q = 64)
    (dom : Fin (s * q) ↪ F) (c g : F) (hc : c ≠ 0) (hg : orderOf g = s * q)
    (hd : ∀ i, dom i = c * g ^ i.val) (C : ℕ)
    (hlo : 7 * s ≤ C + 2) (hhi : 4 * C + 6 ≤ s * q + 15 * s)
    (hf : 3 * (s * q) < Fintype.card F)
    (hfield : (4 * (s * q) + 21 * s - (7 * C + 6)).choose 2 ≤ Nat.card F)
    (width : ℕ) [NeZero width] :
    ((4 * (s * q) + 21 * s - (7 * C + 6) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ≤
      epsMCA (F := F) ((ReedSolomon.code dom (4 * s) : Set (Fin (s * q) → F)) ^⋈ (Fin width))
        (((s * q - C - 1 : ℕ) : ℝ≥0) / (s * q : ℕ)) := by
  let r := q / 16
  have hq : q = 16 * r := by rcases hqv with h | h | h <;> simp [r, h]
  have hr : 0 < r := by rcases hqv with h | h | h <;> simp [r, h]
  let G := s - 2
  let P := C + 2 - 7 * s
  let S := 4 * s - 2
  let T := s * q + 11 * s - (3 * C + 4)
  let H := s * q + 15 * s - (4 * C + 6)
  have hsn : 16 * s ≤ s * q := by rcases hqv with h | h | h <;> rw [h] <;> omega
  have hcount :
      3 * (3 * s) + 3 * P + (G + 3 * (3 * s) + 3 * P - S) + 3 * (T - H) + 4 * H =
        4 * (s * q) + 21 * s - (7 * C + 6) := by
    dsimp [G, P, S, T, H]; omega
  rw [← hcount]
  refine SmoothCosetFourHeadMass.mass (s := s) (q := q) (r := r) (by omega) hr hq dom c g hc hg hd
    (4 * s) G P T S H _ (fun j => ?_) (by dsimp [G]; omega) (by dsimp [S]; omega)
    (by dsimp [G, S, P]; omega) (by dsimp [H, T]; omega) (by omega)
    (by dsimp [H, T, S]; omega) ?_ hf (by omega) (hcount.symm ▸ hfield) width
  · change s * (univ.filter
        (fun t : Fin q => SmoothFourHeadFibers.bucket (q / 16) t.val = j)).card = _
    rw [bucket_card_three hqv]
    fin_cases j
    all_goals dsimp [G, P, T]
    all_goals first | omega | (rw [Nat.mul_sub]; omega)
  · rw [tsub_mul, one_mul, div_mul_cancel₀ _ (by exact_mod_cast (show s * q ≠ 0 by omega)),
      ← Nat.cast_tsub]
    exact_mod_cast (show s * q - (s * q - C - 1) ≤ G + 2 * (3 * s) + P + 1 by dsimp [G, P]; omega)

/-- Every smooth domain `D : I ↪ F` of size `n > 0` has the same `epsMCA` profile as an explicit
subgroup power domain `i ↦ g ^ i.val` on `Fin n` with `orderOf g = n`. -/
private theorem exists_canonical_pow_smooth
    {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) [ReedSolomon.Smooth D] {n : ℕ} [NeZero n] (hn : Fintype.card I = n) :
    ∃ (dom₀ : Fin n ↪ F) (g : F),
      orderOf g = n ∧ (∀ i, dom₀ i = 1 * g ^ i.val) ∧
      ∀ (k : ℕ) (width : ℕ) [NeZero width] (δ : ℝ≥0),
        epsMCA (F := F) ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width)) δ =
          epsMCA (F := F) ((ReedSolomon.code dom₀ k : Set (Fin n → F)) ^⋈ (Fin width)) δ := by
  classical
  let : SampleableType F := SampleableType.ofFintype F
  obtain ⟨eH, -⟩ := SmoothDomainMcaEquivalence.coset_equiv D
  let H := ReedSolomon.Smooth.H D
  let : Fintype H := Fintype.ofEquiv I eH
  have hcardH : Fintype.card H = n := (Fintype.card_congr eH).symm.trans hn
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hdvd : n ∣ orderOf g₀ := by
    rw [hg₀, ← hcardH, ← Nat.card_eq_fintype_card (α := H)]
    exact Subgroup.card_subgroup_dvd_card H
  have hord_pos : 0 < orderOf g₀ := by
    rw [hg₀, Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  let gu : Fˣ := g₀ ^ (orderOf g₀ / n)
  have hord_gu : orderOf gu = n :=
    orderOf_pow_orderOf_div hord_pos.ne' hdvd
  let g : F := (gu : F)
  have hord_g : orderOf g = n := by
    simpa [g] using (@orderOf_units _ _ gu).trans hord_gu
  have hinj : Function.Injective (fun i : Fin n => 1 * g ^ i.val) := by
    intro i j hij
    simp only [one_mul] at hij
    exact Fin.ext (pow_injOn_Iio_orderOf (i.isLt.trans_eq hord_g.symm)
      (j.isLt.trans_eq hord_g.symm) hij)
  let dom₀ : Fin n ↪ F := ⟨fun i => 1 * g ^ i.val, hinj⟩
  let H₀ : Subgroup Fˣ := Subgroup.zpowers gu
  obtain ⟨μ, hμ⟩ := ReedSolomon.Smooth.h_card_pow2 (domain := D)
  let _ : ReedSolomon.Smooth dom₀ := ⟨H₀, 1, by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨gu ^ i.val, Subgroup.npow_mem_zpowers gu i.val, ?_⟩
      simp [dom₀, g]
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      let idx : Fin n := ⟨(m % (n : ℤ)).toNat, by
        have hlt : m % (n : ℤ) < n := Int.emod_lt_of_pos m (by exact_mod_cast hn_pos)
        have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by exact_mod_cast hn_pos.ne')
        omega⟩
      apply Finset.mem_image.mpr
      refine ⟨idx, Finset.mem_univ idx, ?_⟩
      have hm_eq : gu ^ m = gu ^ idx.val := by
        rw [← zpow_natCast, ← zpow_mod_orderOf, hord_gu]
        have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by exact_mod_cast hn_pos.ne')
        rw [Int.toNat_of_nonneg hnn]
      have hval := congrArg Units.val hm_eq
      simpa [dom₀, g, idx] using hval.symm,
    ⟨μ, by rw [Fintype.card_fin, ← hn, hμ]⟩⟩
  refine ⟨dom₀, g, hord_g, fun _ => rfl, fun k width _ δ => ?_⟩
  rw [epsMCA_interleaved_eq, epsMCA_interleaved_eq, epsMCA_eq_mcaError, epsMCA_eq_mcaError]
  exact SmoothDomainMcaEquivalence.mcaError_eq (CoreDefinitions.AffineLineGenerator F) D dom₀
    (hn.trans (Fintype.card_fin n).symm) k (δ : ℝ)

/-- **Abstract `[ReedSolomon.Smooth D]` four-head ceiling at rates `1/4`, `1/8`, and `1/16`.**
Holds on *every* smooth evaluation domain `D : I ↪ F` of length `s * q ≤ 2 ^ 62` (`s ≥ 2`,
`q ∈ {16, 32, 64}`) without requiring an explicit `c * g ^ i` presentation. -/
theorem smooth_four_head_ceiling
    {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F]
    {s q B : ℕ} [NeZero s] [NeZero q] (hs : 2 ≤ s) (hqv : q = 16 ∨ q = 32 ∨ q = 64)
    (hn_cap : s * q ≤ 2 ^ 62)
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = s * q)
    (hB : Fintype.card F / 2 ^ 128 = B) (hp : 0 < B) (hrange : B + 28 * s ≤ 4 * (s * q) + 7)
    (width : ℕ) [NeZero width] :
    mcaDeltaStar (F := F) ((ReedSolomon.code D (4 * s) : Set (I → F)) ^⋈ (Fin width)) tol128 ≤
      (((s * q - SmoothCosetFourHeadMass.core (s * q) s B - 1 : ℕ) : ℝ≥0) / (s * q : ℕ)) := by
  have hsq_pos : 0 < s * q := by rcases hqv with h | h | h <;> omega
  have : NeZero (s * q) := ⟨hsq_pos.ne'⟩
  obtain ⟨dom₀, g, hg, hd, heps⟩ := exists_canonical_pow_smooth D hn
  apply mcaDeltaStar_le_of_bad
  rw [heps]
  let C := SmoothCosetFourHeadMass.core (s * q) s B
  have hsq16 : 16 * s ≤ s * q := by rcases hqv with h | h | h <;> rw [h] <;> omega
  have hlo : 7 * s ≤ C + 2 := by dsimp [C, SmoothCosetFourHeadMass.core]; omega
  have hhi : 4 * C + 6 ≤ s * q + 15 * s := by dsimp [C, SmoothCosetFourHeadMass.core]; omega
  have hm : B < 4 * (s * q) + 21 * s - (7 * C + 6) := by
    dsimp [C, SmoothCosetFourHeadMass.core]; omega
  have hq_ge : 2 ^ 128 ≤ Fintype.card F := by
    have hdiv := (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 128)).mp
      (show 1 ≤ Fintype.card F / 2 ^ 128 by omega)
    omega
  have hmax : 4 * (s * q) + 21 * s - (7 * C + 6) ≤ 2 ^ 64 := by omega
  have hfield : (4 * (s * q) + 21 * s - (7 * C + 6)).choose 2 ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact (Nat.choose_le_choose 2 hmax).trans (by rw [Nat.choose_two_right]; omega)
  have hmass := coset_mass_three_rates hs hqv dom₀ 1 g one_ne_zero hg hd C hlo hhi
    (by omega) hfield width
  refine lt_of_lt_of_le ?_ hmass
  by_contra! hh
  have hc := (BoundarySecurityBudget.count_ratio_le_iff
    Fintype.card_pos (by decide : 0 < 2 ^ 128)).mp
    (by simpa only [tol128, Nat.cast_pow, Nat.cast_ofNat] using hh)
  omega

/-- **Production Rate `1/16` (`k = 2 ^ 26`) smooth four-head ceiling above `B = 2n`.**
Covers `1 ≤ B ≤ 3,825,205,255` on every smooth length-`2 ^ 30` domain. On
`2,147,483,649 ≤ B ≤ 2,327,838,727` immediately above `SmoothCubicBudgetWindow`, `mcaDeltaStar` is
at most `742,391,809 / 2 ^ 30`, `12,582,911` errors below the generic `m = 4` row of
`general_many_head_ceiling`; for `B ≤ 2,227,175,427` its `m = 3` row, `max 671088640 (B / 3)`, is
at least as small. Upper bound only. -/
theorem production_rate_sixteenth_four_head_ceiling
    {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = nProd)
    {B : ℕ} (hB : Fintype.card F / 2 ^ 128 = B) (hp : 1 ≤ B) (hhi : B ≤ 3825205255)
    (width : ℕ) [NeZero width] :
    mcaDeltaStar (F := F) ((ReedSolomon.code D 67108864 : Set (I → F)) ^⋈ (Fin width)) tol128 ≤
      (((nProd - SmoothCosetFourHeadMass.core nProd 16777216 B - 1 : ℕ) : ℝ≥0) / nProd) := by
  have h := smooth_four_head_ceiling (s := 16777216) (q := 64) (B := B)
    (by decide) (Or.inr (Or.inr rfl)) (by decide) D (hn.trans (by decide)) hB hp (by omega) width
  simpa [nProd] using h

/-- **Explicit plateau `742,391,809 / 2 ^ 30` right above `B = 2n` at Rate `1/16`.** -/
theorem production_rate_sixteenth_above_2n_plateau
    {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = nProd)
    {B : ℕ} (hB : Fintype.card F / 2 ^ 128 = B) (hp : 1 ≤ B) (hhi : B ≤ 2327838727)
    (width : ℕ) [NeZero width] :
    mcaDeltaStar (F := F) ((ReedSolomon.code D 67108864 : Set (I → F)) ^⋈ (Fin width)) tol128 ≤
      ((742391809 : ℕ) : ℝ≥0) / nProd := by
  refine (production_rate_sixteenth_four_head_ceiling D hn hB hp (by omega) width).trans_eq ?_
  have hcore : SmoothCosetFourHeadMass.core nProd 16777216 B = 331350014 := by
    unfold SmoothCosetFourHeadMass.core nProd
    omega
  rw [hcore]
  norm_num [nProd]

/-- **General `m`-head ceiling (`m ≥ 1`) up to `|F| ≤ 2 ^ 256` on arbitrary domains.**
A repackaging of `ExceptionalHeadLocatorMass.over_budget_128`, valid for `B ≤ m * (n - k) - 1`
with `m ≤ min k (n - k)`; at `n = 2 ^ 30` this stops below `B = 2 ^ 58`. Upper bound only. -/
theorem general_many_head_ceiling
    {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) {n k m B : ℕ} [NeZero n] (hn : Fintype.card I = n)
    (hm : 1 ≤ m) (hmk : m ≤ k) (hmnk : m ≤ n - k) (hkn : k < n)
    (hq : Fintype.card F ≤ 2 ^ 256) (hB : Fintype.card F / 2 ^ 128 = B)
    (hB_hi : B < m * (n - k)) (width : ℕ) [NeZero width] :
    let e := max (((m - 1) * (n - k) + m - 1) / m) (B / m)
    mcaDeltaStar (F := F) ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width)) tol128 ≤
      ((e : ℕ) : ℝ≥0) / n := by
  classical
  dsimp only
  let e := max (((m - 1) * (n - k) + m - 1) / m) (B / m)
  have he_lt_nk : e < n - k := by
    dsimp [e]
    apply max_lt
    · exact (Nat.div_lt_iff_lt_mul hm).mpr (by
        have : (m - 1) * (n - k) + (n - k) = m * (n - k) := by
          rcases m with _ | m'
          · omega
          · simp [Nat.succ_mul, Nat.add_comm]
        rw [Nat.mul_comm (n - k) m]
        omega)
    · exact (Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.mul_comm]; exact hB_hi)
  let t := n - e
  have hlay : m * (t - k) ≤ n - k := by
    have he_ge : ((m - 1) * (n - k) + m - 1) / m ≤ e := le_max_left _ _
    have hmul : (m - 1) * (n - k) ≤ m * e := by
      have hd := Nat.lt_mul_div_succ ((m - 1) * (n - k) + m - 1) hm
      have := Nat.mul_le_mul_left m he_ge
      rw [Nat.mul_succ] at hd
      omega
    have hm1 : (m - 1) * (n - k) + (n - k) = m * (n - k) := by
      rcases m with _ | m'
      · omega
      · simp [Nat.succ_mul, Nat.add_comm]
    dsimp only [t]
    rw [show n - e - k = (n - k) - e by omega, Nat.mul_sub]
    omega
  have hbud : Fintype.card F / 2 ^ 128 < m * (n - t + 1) := by
    rw [hB, show n - t + 1 = e + 1 by
      dsimp only [t]; rw [Nat.sub_sub_self (he_lt_nk.le.trans (Nat.sub_le n k))]]
    have hb_le : B / m ≤ e := le_max_right _ _
    have hd := Nat.lt_mul_div_succ B hm
    nlinarith
  apply mcaDeltaStar_le_of_bad
  rw [epsMCA_interleaved_eq]
  let eqv := (Fintype.equivFinOfCardEq hn).symm
  let x : Fin n ↪ F := eqv.toEmbedding.trans D
  rw [MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq eqv x D (fun _ => rfl)]
  have hn_ne : (n : ℝ≥0) ≠ 0 := by exact_mod_cast NeZero.ne n
  exact ExceptionalHeadLocatorMass.over_budget_128 (m := m) (t := t) x ((e : ℝ≥0) / n)
    hm hmk (by dsimp only [t]; omega) (Nat.sub_le n e) hlay
    (by rw [tsub_mul, one_mul, div_mul_cancel₀ _ hn_ne, ← Nat.cast_tsub])
    hq hbud

/-! ## §5 General dyadic `n = 2 ^ (a * r)` non-Fermat prime-field smooth two-head curve -/

private theorem add_one_dvd_pow_odd_add_one (x m : ℕ) :
    (x + 1) ∣ x ^ (2 * m + 1) + 1 := by
  rw [← Int.natCast_dvd_natCast]
  push_cast
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hid : (x : ℤ) ^ (2 * (m + 1) + 1) + 1 =
          (x : ℤ) ^ 2 * ((x : ℤ) ^ (2 * m + 1) + 1) - ((x : ℤ) - 1) * ((x : ℤ) + 1) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
        ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_left _ _)

/-- **Automatic `2 * n < p` for smooth prime-field domains at non-power-of-two dyadic exponents.**
Whenever `n = 2 ^ (a * (2 * m + 3))` (`a ≥ 1`, i.e. the dyadic exponent `μ = a * (2 * m + 3)` has
an odd factor `≥ 3`), `2 ^ μ + 1` is composite (`2 ^ a + 1 ∣ 2 ^ μ + 1`), so any prime `p`
admitting a smooth domain of size `n` satisfies `2 * n < p`. -/
theorem prime_smooth_char_gt_two_mul_of_odd_factor
    {I : Type} [Fintype I] {p a m : ℕ} [Fact p.Prime] (ha : 1 ≤ a)
    (D : I ↪ ZMod p) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ (a * (2 * m + 3))) :
    2 * 2 ^ (a * (2 * m + 3)) < p := by
  classical
  let μ := a * (2 * m + 3)
  have hpos_I : 0 < Fintype.card I := by rw [hn]; positivity
  have : Nonempty I := Fintype.card_pos_iff.mp hpos_I
  obtain ⟨eH, -⟩ := SmoothDomainMcaEquivalence.coset_equiv D
  let H := ReedSolomon.Smooth.H D
  let : Fintype H := Fintype.ofEquiv I eH
  have hcardH : Fintype.card H = 2 ^ μ := (Fintype.card_congr eH).symm.trans hn
  have hdvd_pred : 2 ^ μ ∣ p - 1 := by
    rw [← ZMod.card_units p, ← hcardH, ← Nat.card_eq_fintype_card (α := H),
      ← Nat.card_eq_fintype_card (α := (ZMod p)ˣ)]
    exact Subgroup.card_subgroup_dvd_card H
  have hp_prime : p.Prime := Fact.out
  have hp_gt1 : 1 < p := hp_prime.one_lt
  obtain ⟨c, hc⟩ := hdvd_pred
  have hc_pos : 0 < c := by
    by_contra hc0
    have : c = 0 := by omega
    subst c
    omega
  have hc_ne_1 : c ≠ 1 := by
    intro hc1
    subst c
    have hp_eq : p = (2 ^ a) ^ (2 * (m + 1) + 1) + 1 := by
      have hpow : 2 ^ μ = (2 ^ a) ^ (2 * (m + 1) + 1) := by
        dsimp [μ]
        rw [← pow_mul]
        congr 1
      omega
    have hdvd_f := add_one_dvd_pow_odd_add_one (2 ^ a) (m + 1)
    rw [← hp_eq] at hdvd_f
    have h2a : 2 ≤ 2 ^ a :=
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    have hgt1 : 1 < 2 ^ a + 1 := by omega
    have hlt_p : 2 ^ a + 1 < p := by
      rw [hp_eq]
      have hpow_gt : 2 ^ a < (2 ^ a) ^ (2 * (m + 1) + 1) :=
        calc 2 ^ a = (2 ^ a) ^ 1 := (pow_one _).symm
          _ < (2 ^ a) ^ (2 * (m + 1) + 1) :=
            Nat.pow_lt_pow_right (by omega : 1 < 2 ^ a) (by omega)
      omega
    rcases hp_prime.eq_one_or_self_of_dvd (2 ^ a + 1) hdvd_f with h1 | hself <;> omega
  have hc_ge_2 : 2 ≤ c := by omega
  have : 2 * 2 ^ μ ≤ p - 1 := by
    rw [hc, mul_comm]
    exact Nat.mul_le_mul_left (2 ^ μ) hc_ge_2
  dsimp only [μ] at *
  omega

/-- **Characteristic-free smooth prime-field two-head curve at non-Fermat dyadic lengths.**
Instantiates `ThreeRatesTwoHeadCorollary.classification_domain` for any smooth prime-field domain
of length `n = 2 ^ (a * (2 * m + 3)) ≥ 2 ^ 30` (`a ≥ 1`, e.g. `n = 2 ^ 30`, `2 ^ 36`, `2 ^ 40`),
discharging `2 * n < ringChar (ZMod p)` automatically from the subgroup order. -/
theorem smooth_prime_two_head_nonfermat_dyadic
    {I : Type} [Fintype I] {p a m k Q B : ℕ} [Fact p.Prime]
    (ha : 1 ≤ a) (D : I ↪ ZMod p) [ReedSolomon.Smooth D]
    (hcardI : Fintype.card I = 2 ^ (a * (2 * m + 3)))
    (hn : 2 ^ 30 ≤ 2 ^ (a * (2 * m + 3)))
    (hkLo : 2 ^ (a * (2 * m + 3)) / 16 ≤ k) (hkHi : k ≤ 2 ^ (a * (2 * m + 3)) / 4)
    (hQ : 2 ≤ Q) (hB : p / Q = B)
    (hBLo : 2 * ThreeRatesTwoHeadCorollary.lowerErr (2 ^ (a * (2 * m + 3))) k ≤ B)
    (hBHi : B ≤ 2 * (ThreeRatesTwoHeadCorollary.upperErr (2 ^ (a * (2 * m + 3))) k + 1) + 1)
    (width : ℕ) [NeZero width] :
    let n := 2 ^ (a * (2 * m + 3))
    let C := (ReedSolomon.code D k : Set (I → ZMod p)) ^⋈ (Fin width)
    let ε := 1 / (Q : ℝ≥0∞)
    let bound := ((B / 2 : ℕ) : ℝ≥0) / n
    mcaDeltaStar (F := ZMod p) C ε = bound ∧ ∀ δ, epsMCA (F := ZMod p) C δ ≤ ε ↔ δ < bound := by
  dsimp only
  let n := 2 ^ (a * (2 * m + 3))
  have hn_pos : 0 < n := by positivity
  have : NeZero n := ⟨hn_pos.ne'⟩
  have h16 : 16 ∣ n := by
    have hμ30 : 30 ≤ a * (2 * m + 3) := by
      by_contra hlt
      have : 2 ^ (a * (2 * m + 3)) < 2 ^ 30 := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    rw [show n = 16 * 2 ^ (a * (2 * m + 3) - 4) by
      dsimp only [n]
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]
      exact congrArg (2 ^ ·) (by omega)]
    exact dvd_mul_right 16 _
  have hchar : 2 * n < ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n]
    exact prime_smooth_char_gt_two_mul_of_odd_factor ha D hcardI
  have hres := ThreeRatesTwoHeadCorollary.classification_domain D hcardI h16 hn hkLo hkHi
    hchar hQ (by rwa [ZMod.card]) hBLo hBHi width
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hres

#print axioms universal_spike_exact_eps
#print axioms universal_spike_classification
#print axioms rate_half_all_field_curve
#print axioms rate_half_seam_bracket
#print axioms smooth_deficit_supremum_bracket
#print axioms smooth_rate_sixteenth_bridge_curve
#print axioms extendedKnownCount_extends
#print axioms extendedKnownCount_strict_examples
#print axioms extendedKnownCount_correct
#print axioms coset_mass_three_rates
#print axioms smooth_four_head_ceiling
#print axioms production_rate_sixteenth_four_head_ceiling
#print axioms production_rate_sixteenth_above_2n_plateau
#print axioms general_many_head_ceiling
#print axioms prime_smooth_char_gt_two_mul_of_odd_factor
#print axioms smooth_prime_two_head_nonfermat_dyadic

end ArkLib.ProximityGap.Frontier.CarbonMCAGenSmoothThresholdCurves
