/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyThresholdCompression
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.ZMod.Basic

/-! # Character specialization of threshold compression -/

noncomputable section
namespace ProximityGap.PaleyThresholdCompression
open Finset
variable {p : ℕ} [Fact p.Prime]

/-- A Paley kernel with a chosen orientation of the bias. -/
def signedChar (σ : ℝ) (i j : ZMod p) : ℝ := σ * quadraticChar (ZMod p) (i - j)

/-- An arbitrary biased prime-field rectangle supplies a sign and one sample of
distinct labels with both thresholds large. -/
theorem paley_capture {δ : ℝ} {A B : Finset (ZMod p)}
    (hd : 0 < δ) (hd' : δ ≤ 1) (ha : A.Nonempty) (hb : B.Nonempty)
    (hbias : δ * A.card * B.card ≤
      |∑ i ∈ A, ∑ j ∈ B, (quadraticChar (ZMod p) (i - j) : ℝ)|)
    (t : ℕ) (ht : 0 < t) (hsmall : (t : ℝ) ≤ δ / 8 * B.card)
    (hcost : 1024 * Real.log (2 * p) ≤ t * δ^2) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∃ T ⊆ B, T.card = t ∧
      δ / 4 * A.card ≤ ((A ∩ rows (signedChar σ) δ T).card : ℝ) ∧
      δ / 8 * B.card ≤ ((B ∩ cols (signedChar σ) δ T).card : ℝ) := by
  let S := ∑ i ∈ A, ∑ j ∈ B, (quadraticChar (ZMod p) (i - j) : ℝ)
  obtain ⟨σ, hs, hσ⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * S = |S| := by
    rcases le_total 0 S with h | h
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_nonpos h]⟩
  refine ⟨σ, hs, exists_capture (K := signedChar σ) ?_ hd hd' ha hb ?_ t ht hsmall ?_⟩
  · intro i j
    rw [signedChar, abs_mul, hs, one_mul]
    rcases (quadraticChar_isQuadratic (ZMod p)) (i - j) with h | h | h <;> simp [h]
  · change δ * A.card * B.card ≤ |S| at hbias
    rw [← hσ] at hbias
    unfold S at hbias
    simp_rw [mul_sum] at hbias
    exact hbias
  · rwa [ZMod.card]

end ProximityGap.PaleyThresholdCompression
