/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyDistinctPositive
import ArkLib.Research.ProximityGap.Frontier._R16LegendreCosetFace

/-!
# A uniform bound on the number of fourth rows for each triple

Complete the columns after selecting the successful fourth rows. The exact
second moment retains a negative quadratic correction for this selected set.
-/

namespace ProximityGap.PaleyDistinctPositive

open Finset ArkLib.ProximityGap.Frontier.R16LegendreCosetFace

variable {p : ℕ} [Fact p.Prime]

private theorem complete (hp : p ≠ 2) (S : Finset (ZMod p)) :
    ∑ t : ZMod p, (∑ d ∈ S, paley d t)^2 = (S.card : ℤ)*p - (S.card : ℤ)^2 := by
  have h := sum_sq_shiftedQuadSum (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
    (S.map (Equiv.neg _).toEmbedding)
  rw [← (Equiv.neg (ZMod p)).bijective.sum_comp
    (fun t => (∑ d ∈ S, paley d t)^2)]
  simpa only [shiftedCharSum, sum_map, Equiv.coe_toEmbedding, Equiv.neg_apply,
    card_map, ZMod.card, sub_neg_eq_add, add_comm, paley] using h

/-- The per-triple estimate is valid even when the candidate fourth rows
are chosen after seeing the whole sign table. -/
theorem triple_budget (hp : p ≠ 2) (S B : Finset (ZMod p)) (a b c : ZMod p)
    (T : ℤ) (hT : 0 ≤ T) (hs : ∀ d ∈ S, T < corr B paley a b c d) :
    ((T+1)^2 + B.card) * (S.card : ℤ) ≤ (B.card : ℤ)*p := by
  let u (t : ZMod p) := paley a t * paley b t * paley c t
  let f (t : ZMod p) := ∑ d ∈ S, paley d t
  have hu (t : ZMod p) : u t ^ 2 ≤ 1 := by
    have sq (x : ZMod p) : paley x t ^ 2 ≤ 1 := by
      unfold paley
      by_cases he : x-t = 0
      · simp [he]
      exact (quadraticChar_sq_one he).le
    unfold u
    rw [mul_pow, mul_pow]
    calc
      _ ≤ (1:ℤ)*1*1 := by gcongr <;> apply sq
      _ = _ := by norm_num
  have hlo : (S.card : ℤ)*(T+1) ≤ ∑ t ∈ B, u t * f t := by
    calc
      _ = ∑ _ ∈ S, (T+1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ S, corr B paley a b c d := sum_le_sum fun d hd =>
        Int.add_one_le_of_lt (hs d hd)
      _ = _ := by unfold corr f; rw [sum_comm]; simp only [mul_sum, u]
  by_cases h : S.card = 0
  · rw [h, Nat.cast_zero, mul_zero]; positivity
  have hpos : (0:ℤ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero h
  have hsq : ((S.card : ℤ)*(T+1))^2 ≤
      B.card * ((S.card : ℤ)*p - (S.card : ℤ)^2) := by
    calc
      _ ≤ (∑ t ∈ B, u t * f t)^2 := by gcongr
      _ ≤ B.card * ∑ t ∈ B, (u t * f t)^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ B.card * ∑ t : ZMod p, f t ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ B)
          (fun t _ _ => sq_nonneg (f t)))
        refine sum_le_sum fun t _ => ?_
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (hu t)
      _ = _ := by rw [show (∑ t, f t ^ 2) = _ from complete hp S]
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hsq]

/-- A uniform estimate on the number of positive ordered quadruples. -/
theorem count_budget (hp : p ≠ 2) (A B : Finset (ZMod p)) (T : ℤ) (hT : 0 ≤ T) :
    ((T+1)^2 + B.card) * count A B paley T ≤
      (A.card : ℤ)^3 * B.card * p := by
  unfold count
  simp only [mul_sum]
  calc
    _ ≤ ∑ _a ∈ A, ∑ _b ∈ A, ∑ _c ∈ A, (B.card : ℤ)*p := by
      refine sum_le_sum fun a _ => ?_
      apply le_trans (sum_le_sum (g := fun _ => ∑ _c ∈ A, (B.card : ℤ)*p) ?_)
      · exact sum_le_sum_of_subset_of_nonneg (erase_subset ..) (by intros; positivity)
      intro b _
      apply le_trans (sum_le_sum (g := fun _ => (B.card : ℤ)*p) ?_)
      · exact sum_le_sum_of_subset_of_nonneg ((erase_subset ..).trans (erase_subset ..))
          (by intros; positivity)
      intro c _
      exact triple_budget hp _ B a b c T hT (fun _ hd => (mem_filter.mp hd).2)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

#print axioms triple_budget
#print axioms count_budget

end ProximityGap.PaleyDistinctPositive
