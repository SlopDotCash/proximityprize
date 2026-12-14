/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FourBudgetProjection
import ArkLib.Research.ProximityGap.Frontier.SmoothReservedProductList

/-! # A smooth quotient covering every list radius

At the first radius beyond the projection range the punctured power image
already supplies a scalar counterexample. The extra unit in the minimum
distance pays for rounding the budget even at the largest admissible quotient.
-/

namespace ProximityGap.InterleavedListProjection

open Code
open scoped ENNReal

private theorem quotient_arithmetic {q Q h j s : ℕ} (hq : 0 < q) (hn : s * h ≤ q)
    (hj : j + 2 ≤ h) (hd : h - j - 2 ≤ 4 * Q) :
    (q / Q + 1) * ((h - j - 2) * s) <
      q * (2 * (s * h - j * s + 1 - (h - j - 2) * s)) := by
  have hb : q / Q * (h - j - 2) ≤ 4 * q := by
    refine (Nat.mul_le_mul_left _ hd).trans ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left 4 (Nat.div_mul_le_self _ _)
  have he : (h - j - 2) * s ≤ q :=
    (Nat.mul_le_mul_right s (by omega : h - j - 2 ≤ h)).trans ((Nat.mul_comm _ _).le.trans hn)
  have htotal : s * h = j * s + 2 * s + (h - j - 2) * s := by
    rw [← Nat.add_mul, ← Nat.add_mul, show j + 2 + (h - j - 2) = h by omega, Nat.mul_comm]
  rw [show s * h - j * s + 1 - (h - j - 2) * s = 2 * s + 1 by omega,
    Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc]
  calc
    _ ≤ 4 * q * s + q := Nat.add_le_add (Nat.mul_le_mul_right s hb) he
    _ < 4 * q * s + q + q := Nat.lt_add_of_pos_right hq
    _ = _ := by ring

/-- Sufficient binomial criterion on a single dyadic quotient. No field-size,
characteristic, or upper length restriction is imposed beyond these hypotheses. -/
theorem prize_rs_budget_iff_of_smooth_quotient {ι F : Type} [Fintype ι] [Nonempty ι]
    [Field F] [Fintype F] [DecidableEq F] (D : ι ↪ F) [ReedSolomon.Smooth D]
    {s h j m : ℕ} (hs : 0 < s) (hn : Fintype.card ι = s * h)
    (hp : ∃ b : ℕ, h = 2 ^ b) (hj : 0 < j) (hgap : j + 2 ≤ h)
    (hred : h - j - 2 ≤ 4 * 2 ^ 128)
    (hB : h * (Nat.card F / 2 ^ 128) < (h - 1).choose (j + 1))
    (hm : 0 < m) (δ : ℝ) :
    Lambda (interleavedCodeSet (κ := Fin m) (ReedSolomon.code D (j * s) : Set (ι → F))) δ ≤
      (Nat.card F / 2 ^ 128 : ℕ) ↔
      Lambda (ReedSolomon.code D (j * s) : Set (ι → F)) δ ≤ (Nat.card F / 2 ^ 128 : ℕ) := by
  have : NeZero (j * s) := ⟨(Nat.mul_pos hj hs).ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hkn : j * s ≤ Fintype.card ι := by
    rw [hn, Nat.mul_comm s]
    exact Nat.mul_le_mul_right s (by omega)
  by_cases he : δ * (Fintype.card ι : ℝ) < (((h - j - 2) * s : ℕ) : ℝ) + 1
  · apply erased_error_list_budget_iff (ReedSolomon.code D (j * s)) δ _
      (Fintype.card ι - j * s + 1) ((h - j - 2) * s) _ _ he
    · intro x hx y hy hxy
      rw [← ReedSolomon.minDist_of_le (α := D) (n := j * s) hkn]
      exact Code.minDist_le_dist hx hy hxy
    · rw [hn]
      apply quotient_arithmetic Nat.card_pos _ hgap hred
      rw [← hn, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective D D.injective
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · exact (Lambda_le_of_injective_comp (C := (ReedSolomon.code D (j * s) : Set (ι → F)))
      (D := ListInterpolationBoundary.words D (j * s) m) (e := fun (a : F) (_ : Fin m) ↦ a)
      (fun _ _ eq ↦ congrFun eq ⟨0,hm⟩) (fun _ hw _ ↦ hw) δ).trans hle
  have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hδ : ((((h - j - 2) * s + 1 : ℕ) : ℝ) / Fintype.card ι) ≤ δ := by
    rw [div_le_iff₀ hpos, Nat.cast_add, Nat.cast_one]
    exact le_of_not_gt he
  exfalso
  apply (SmoothReservedProductList.smooth_list_exceeds (Fin 1) D hs hn hp hj hB).not_ge
  refine (Lambda_mono hδ).trans (le_trans ?_ hle)
  exact Lambda_le_of_injective_comp
    (C := ListInterpolationBoundary.words D (j * s) 1)
    (D := (ReedSolomon.code D (j * s) : Set (ι → F)))
    (e := fun v ↦ v 0)
    (by intro x y eq; funext i; rw [Subsingleton.elim i 0]; exact eq)
    (fun _ hw ↦ hw 0) δ

end ProximityGap.InterleavedListProjection

#print axioms ProximityGap.InterleavedListProjection.prize_rs_budget_iff_of_smooth_quotient
