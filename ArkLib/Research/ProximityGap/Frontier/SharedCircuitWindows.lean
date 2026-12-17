/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SharedCircuitThreshold
import ArkLib.Research.ProximityGap.Frontier.RecursiveListPacking

/-! # Two field intervals with eight simultaneous length-128 cutoffs

The flag late distinguishes first MCA failure at 63 errors from first
failure at 62 errors. Every statement uses the same input evaluation grid.
-/

set_option autoImplicit false
-- The recursive packing computation has depth 60 with nested arithmetic reductions.
set_option maxRecDepth 12000
namespace ProximityGap.SharedCircuitPrice
open GrandChallenges Code
open scoped NNReal ENNReal

abbrev earlyMin : ℕ := 10819780320207331603745287061929999
abbrev earlyMax : ℕ := 175865058349821587478617952204192862
abbrev lateMin : ℕ := 362721682846507024174649526421147778
abbrev lateMax : ℕ := 23582666872052266206656578733667004799

/-- Two intervals of the integer field budget at the prize tolerance. -/
def Window (q : ℕ) (late : Bool) : Prop :=
  (if late then lateMin else earlyMin) ≤ q / 2 ^ 128 ∧
  q / 2 ^ 128 ≤ (if late then lateMax else earlyMax)

/-- Both intervals extend strictly below the detecting-only estimates. -/
theorem comparisons :
    earlyMin < cap 128 64 67 ∧ cap 128 64 67 < Nat.choose 128 65 / Nat.choose 66 64 ∧
    cap 128 64 66 = lateMin ∧ lateMin < Nat.choose 128 65 / 65 ∧
    RecursiveListPacking.bound 128 62 60 ≤ earlyMin := by
  simp only [cap, Nat.choose_eq_descFactorial_div_factorial]
  decide

/-- List first failures, indexed by the four rates in decreasing order. -/
def listStep (late : Bool) (j : Fin 4) : ℕ :=
  if late then RecursiveListPacking.firstBad128 j else FourRateList128.firstBad j

/-- Half-rate MCA first failure. The other three rates are safe through radius one. -/
def mcaStep (late : Bool) : ℕ := if late then 63 else 62

variable {I F : Type} [Fintype I] [Nonempty I]
    [Field F] [Fintype F] [DecidableEq F] (D : I ↪ F)
    [ReedSolomon.Smooth D] (hn : Fintype.card I = 128)
    {late : Bool} (hw : Window (Fintype.card F) late)
include hn hw

omit hw [ReedSolomon.Smooth D] [DecidableEq F] in
/-- The integer correction makes 67 hits safe below the global weighted cap. -/
theorem safe67 : SafeCount D 64 67 earlyMin := by
  classical
  intro δ u v hδ
  have h := local_count D 64 67 1 41 2604 δ u v (by decide) hδ
    (by
      intro d hd hi
      rw [hn]
      interval_cases d <;> decide)
    (by simp only [Nat.choose_eq_descFactorial_div_factorial]; decide)
  rw [hn] at h
  have pos : 0 < 1 * Nat.choose 67 64 + 41 * ((64 + 1) * Nat.choose (67 - 1) 64) := by
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide
  apply ((Nat.le_div_iff_mul_le pos).mpr h).trans
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide

private theorem half_mca (δ : ℝ≥0) :
    epsMCA (F := F) (ReedSolomon.code D 64 : Set (I → F)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < (mcaStep late : ℝ≥0) / 128 := by
  classical
  let q := Fintype.card F
  let B := q / 2 ^ 128
  cases late
  · have hb : earlyMin ≤ B ∧ B ≤ earlyMax := hw
    have hq := (Nat.mul_le_mul_right (2 ^ 128) hb.1).trans (Nat.div_mul_le_self q (2 ^ 128))
    have room : 64 * (B + 1).choose 2 < q - 128 := by
      calc 64 * (B + 1).choose 2 ≤ 64 * (earlyMax + 1).choose 2 :=
             Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 (by omega))
        _ < earlyMin * 2 ^ 128 - 128 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
        _ ≤ q - 128 := Nat.sub_le_sub_right hq _
    have low : 128 * B < Nat.choose 128 66 :=
      (Nat.mul_le_mul_left _ hb.2).trans_lt (by
        rw [Nat.choose_eq_descFactorial_div_factorial]; decide)
    have ans := product_crossing D (k := 64) (by decide) (hn ▸ by decide)
      (fun d u v hs => (safe67 D hn d u v hs).trans hb.1)
      (by rw [hn]; exact low) (by rw [hn]; exact room) δ
    simpa only [hn, mcaStep, Bool.false_eq_true, ite_false, Nat.reduceAdd, Nat.reduceSub,
      Nat.cast_ofNat] using ans
  · have hb : lateMin ≤ B ∧ B ≤ lateMax := hw
    have hq : q < 2 ^ 256 := by
      have hlt := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 128)).mp
        (show q / 2 ^ 128 < lateMax + 1 from Nat.lt_succ_of_le hb.2)
      exact hlt.trans_le (by decide)
    have hl : B < Nat.choose 128 65 :=
      hb.2.trans_lt (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide)
    have ans := boundary_crossing D (k := 64) (by decide) (hn ▸ by decide) hq
      (by rw [hn]; exact comparisons.2.2.1.le.trans hb.1) (by rw [hn]; exact hl) δ
    simpa only [hn, mcaStep, ite_true, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat] using ans

omit [ReedSolomon.Smooth D] [DecidableEq F] in
private theorem lower_mca {k : ℕ} (hk : k = 32 ∨ k = 16 ∨ k = 8) (δ : ℝ≥0) :
    epsMCA (F := F) (ReedSolomon.code D k : Set (I → F)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  classical
  apply le_trans ?_ (FourRateSmoothMca128.prize_band _ (Fintype.card_pos (α := F))).1
  apply epsMCA_le_of_badCount_le
  intro u
  apply (CircuitDensity.mca_count_le_choose D k δ (u 0) (u 1)).trans
  rw [hn]
  apply le_trans ?_ hw.1
  cases late <;> rcases hk with rfl | rfl | rfl <;>
    rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide

/-- Exact mutual correlated agreement comparison for all rates and widths. -/
theorem mca_iff (j : Fin 4) (m : ℕ) [NeZero m] (δ : ℝ≥0) :
    epsMCA (F := F) (A := Fin m → F)
      ((ReedSolomon.code D (prizeDimension (ι := I) j) : Set (I → F)) ^⋈ (Fin m)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ j ≠ 0 ∨ δ < (mcaStep late : ℝ≥0) / 128 := by
  classical
  rw [epsMCA_interleaved_eq]
  fin_cases j
  · simpa [prizeDimension, prizeDenominator, hn] using half_mca D hn hw δ
  all_goals
    constructor
    · intro _
      exact Or.inl (by decide)
    · intro _
      apply lower_mca D hn hw
      norm_num [prizeDimension, prizeDenominator, hn]

omit hw in
private theorem list_early (hb : Window (Fintype.card F) false)
    (j : Fin 4) (m : ℕ) (hm : 0 < m) (δ : ℝ) :
    Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) j) m) δ ≤
      ((Fintype.card F / 2 ^ 128 : ℕ) : ℕ∞) ↔ δ < (listStep false j : ℝ) / 128 := by
  classical
  let B := Fintype.card F / 2 ^ 128
  have low : earlyMin ≤ B := hb.1
  have high : B ≤ earlyMax := hb.2
  have small (k : ℕ) (hk : 0 < k) (hk32 : k ≤ 32)
      (hc : Nat.choose 128 k ≤ earlyMin) :
      Lambda (ListInterpolationBoundary.words D k m) δ ≤ (B : ℕ∞) ↔
        δ < ((128 - k + 1 : ℕ) : ℝ) / 128 := by
    have hn' : k ≤ Fintype.card I := hn ▸ (by omega)
    have hc' : (Fintype.card I).choose k ≤ B := hn ▸ hc.trans low
    have hh := ListInterpolationBoundary.good_iff D hk hn' hm
      ((Nat.div_le_self _ _).trans hc') (Nat.div_lt_self Fintype.card_pos
        (by decide : 1 < 2 ^ 128)) δ
    rw [ite_eq_left hc'] at hh
    simpa [hn] using hh
  fin_cases j
  · simp only [listStep, Bool.false_eq_true, ite_false]
    have dim : prizeDimension (ι := I) 0 = 64 := by
      norm_num [prizeDimension, prizeDenominator, hn]
    change Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) 0) m) δ ≤
      (B : ℕ∞) ↔ δ < ((63 : ℕ) : ℝ) / 128
    rw [dim]
    constructor
    · intro safe
      by_contra! hδ
      have high' : Fintype.card I * Fintype.card F ^ 0 * B <
          (Fintype.card I).choose (64 + 1 + 0) := by
        rw [hn, pow_zero, Nat.mul_one]
        exact (Nat.mul_le_mul_left _ high).trans_lt (by
          rw [Nat.choose_eq_descFactorial_div_factorial]; decide)
      have lo := SmoothDeepMcaThreshold.smooth_list_lower D (k := 64) (a := 0) (L := B)
        (by decide) high'
      rw [hn] at lo
      let e : F → Fin m → F := fun a _ => a
      have inj : Function.Injective e := fun _ _ h => congrFun h ⟨0, hm⟩
      have diag := Lambda_le_of_injective_comp (e := e) inj
        (C := (ReedSolomon.code D 64 : Set (I → F)))
        (D := ListInterpolationBoundary.words D 64 m) (fun _ hc _ => hc) δ
      apply (not_lt_of_ge (diag.trans safe))
      apply lo.trans_le
      apply Lambda_mono
      simpa using hδ
    · intro hδ
      have hu := RecursiveListPacking.list_bound D 64 m 66 δ (by decide) (by rw [hn]; decide)
        (by rw [hn]; norm_num at hδ ⊢; linarith)
      rw [hn] at hu
      apply hu.trans
      have bound : RecursiveListPacking.bound 128 (128 - 66) (128 + 64 - 2 * 66) ≤ B :=
        comparisons.2.2.2.2.trans low
      exact_mod_cast (min_le_right (RecursiveListPacking.bound 128 66 64) _).trans bound
  · simpa [prizeDimension, prizeDenominator, listStep, FourRateList128.firstBad, hn, B] using
      small 32 (by decide) (by decide) (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide)
  · simpa [prizeDimension, prizeDenominator, listStep, FourRateList128.firstBad, hn, B] using
      small 16 (by decide) (by decide) (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide)
  · simpa [prizeDimension, prizeDenominator, listStep, FourRateList128.firstBad, hn, B] using
      small 8 (by decide) (by decide) (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide)

/-- Exact list comparison on the same domain and under the same numerical assumptions. -/
theorem list_iff (j : Fin 4) (m : ℕ) (hm : 0 < m) (δ : ℝ) :
    (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) j) m) δ : ENNReal) ≤
      ((prizeThreshold : ℝ≥0) : ENNReal) * Fintype.card F ↔ δ < (listStep late j : ℝ) / 128 := by
  cases late
  · rw [FourRateList128.budget_cast]
    exact list_early D hn hw j m hm δ
  · have low : lateMin ≤ Fintype.card F / 2 ^ 128 := hw.1
    have high : Fintype.card F / 2 ^ 128 ≤ lateMax := hw.2
    exact RecursiveListPacking.four_rates_128 D hn ((by decide :
      351980102567944271741142966174134400 ≤ lateMin).trans low)
      (high.trans_lt (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide)) j m hm δ

/-- The literal adjacent-grid prize contracts for every smooth grid satisfying a window. -/
theorem both_prizes [SampleableType F] (m : ℕ) (hm : 0 < m) :
    mcaPrize D ∧ listDecodingPrize D m := by
  classical
  have adm := PrizeDomainAdmissible.of_smooth D (by rw [hn]; decide)
  constructor
  · refine ⟨⟨inferInstance⟩, adm, ?_⟩
    intro j
    fin_cases j
    · left
      refine ⟨mcaStep late - 1, ?_, ?_, ?_⟩
      · rw [hn]; cases late <;> decide
      · rw [← epsMCA_eq_mcaError]
        simpa [prizeDimension, prizeDenominator, hn] using
          (half_mca D hn hw (gridPt (ι := I) (mcaStep late - 1))).mpr
            (by cases late <;> norm_num [gridPt, hn, mcaStep])
      · rw [← epsMCA_eq_mcaError]
        apply lt_of_not_ge
        intro h
        have g := (half_mca D hn hw (gridPt (ι := I) (mcaStep late - 1 + 1))).mp
          (by simpa [prizeDimension, prizeDenominator, hn] using h)
        cases late <;> norm_num [gridPt, hn, mcaStep] at g
    all_goals
      right
      intro e _
      rw [← epsMCA_eq_mcaError]
      apply lower_mca D hn hw
      norm_num [prizeDimension, prizeDenominator, hn]
  · refine ⟨hm, ⟨inferInstance⟩, adm, ?_⟩
    intro j
    left
    refine ⟨listStep late j - 1, ?_, ?_, ?_⟩
    · rw [hn]; cases late <;> fin_cases j <;> decide
    · apply (list_iff D hn hw j m hm _).mpr
      cases late <;> fin_cases j <;>
        norm_num [listStep, RecursiveListPacking.firstBad128, FourRateList128.firstBad, gridPt, hn]
    · apply lt_of_not_ge
      intro h
      have g := (list_iff D hn hw j m hm _).mp h
      cases late <;> fin_cases j <;>
        norm_num [listStep, RecursiveListPacking.firstBad128, FourRateList128.firstBad,
          gridPt, hn] at g

#print axioms comparisons
#print axioms safe67
#print axioms mca_iff
#print axioms list_iff
#print axioms both_prizes

end ProximityGap.SharedCircuitPrice
