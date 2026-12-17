/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.InterleavedListProjection
import ArkLib.Research.ProximityGap.Frontier.ListInterpolationBoundary

/-! # Width independence from a bound on Reed–Solomon redundancy

Above dimension-many agreements use the erased-error criterion. At exactly
the dimension, the scalar and interleaved packing bounds coincide. At fewer
agreements the scalar list already contains a field line.
-/

namespace ProximityGap.InterleavedListProjection

open Code
open scoped ENNReal

private theorem four_budget_arithmetic {q e : ℕ} (hq : 2 ^ 256 ≤ q)
    (he : e ≤ 4 * 2 ^ 128 - 4) :
    (q / 2 ^ 128 + 1) * e < q * 4 := by
  have hu := Nat.mul_le_mul_left (q / 2 ^ 128 + 1) he
  omega

/-- At redundancy at most `4 * 2^128 - 3`, scalar and positive-width RS
list budgets agree at every radius over every finite field. -/
theorem prize_rs_budget_iff_of_redundancy {ι F : Type} [Fintype ι] [Nonempty ι]
    [Field F] [Fintype F] [DecidableEq F] (D : ι ↪ F) {k m : ℕ}
    (hk : 0 < k) (hkn : k ≤ Fintype.card ι) (hm : 0 < m)
    (hred : Fintype.card ι - k ≤ 4 * 2 ^ 128 - 3) (δ : ℝ) :
    Lambda (interleavedCodeSet (κ := Fin m) (ReedSolomon.code D k : Set (ι → F))) δ ≤
      (Nat.card F / 2 ^ 128 : ℕ) ↔
      Lambda (ReedSolomon.code D k : Set (ι → F)) δ ≤ (Nat.card F / 2 ^ 128 : ℕ) := by
  have : NeZero k := ⟨hk.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  rcases lt_or_ge (Nat.card F) (2 ^ 256) with hq | hq
  · exact prize_list_budget_iff (ReedSolomon.code D k) δ hq
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hd := ReedSolomon.minDist_of_le (α := D) (n := k) hkn
  by_cases hδ : δ * (Fintype.card ι : ℝ) < ((Fintype.card ι - k : ℕ) : ℝ)
  · apply erased_error_list_budget_iff (ReedSolomon.code D k) δ _
      (Fintype.card ι - k + 1) (Fintype.card ι - k - 1)
    · intro x hx y hy hxy
      rw [← hd]
      exact Code.minDist_le_dist hx hy hxy
    · by_cases he : Fintype.card ι - k = 0
      · rw [he]
        simp only [Nat.zero_sub, Nat.mul_zero, Nat.sub_zero]
        have hpos : 0 < Nat.card F := Nat.card_pos
        positivity
      · rw [show Fintype.card ι - k + 1 - (Fintype.card ι - k - 1) = 2 by omega]
        exact four_budget_arithmetic hq (by omega)
    · have hle : Fintype.card ι - k ≤ Fintype.card ι - k - 1 + 1 := by omega
      exact hδ.trans_le (by exact_mod_cast hle)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (Lambda_le_of_injective_comp (C := (ReedSolomon.code D k : Set (ι → F)))
      (D := ListInterpolationBoundary.words D k m) (e := fun (a : F) (_ : Fin m) ↦ a)
      (fun _ _ he ↦ congrFun he ⟨0,hm⟩) (fun _ hw _ ↦ hw) δ).trans h
  have hlt : δ * (Fintype.card ι : ℝ) < ((Fintype.card ι - k + 1 : ℕ) : ℝ) := by
    by_contra! hge
    have hfield := FieldListAtMinimumDistance.field_card_le_lambda (ReedSolomon.code D k)
      (hd ▸ (show 0 < Fintype.card ι - k + 1 by omega))
    rw [hd] at hfield
    have hbad := hfield.trans ((Lambda_mono ((div_le_iff₀ hn).mpr hge)).trans h)
    rw [Nat.cast_le, Nat.card_eq_fintype_card] at hbad
    exact (not_le_of_gt (Nat.div_lt_self (Fintype.card_pos (α := F)) (by norm_num : 1 < 2 ^ 128))) hbad
  have hpack := AgreementSubsetListPacking.interleaved_lambda_le_choose_div D k k m δ le_rfl
    (by rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one] at hlt; exact hlt)
  simp only [Nat.choose_self, Nat.div_one] at hpack
  apply hpack.trans
  rw [← ListInterpolationBoundary.at_dimension_agreement D hk hkn (show 0 < 1 by decide)]
  apply (Lambda_mono ((div_le_iff₀ hn).mpr (le_of_not_gt hδ))).trans
  apply le_trans _ h
  exact Lambda_le_of_injective_comp
    (C := ListInterpolationBoundary.words D k 1) (D := (ReedSolomon.code D k : Set (ι → F)))
    (e := fun v ↦ v 0)
    (by intro x y he; funext i; rw [Subsingleton.elim i 0]; exact he)
    (fun _ hw ↦ hw 0) δ

end ProximityGap.InterleavedListProjection

#print axioms ProximityGap.InterleavedListProjection.prize_rs_budget_iff_of_redundancy
