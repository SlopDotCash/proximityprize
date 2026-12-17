/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
# From the fourth trace to correlations of four distinct rows

This is the finite matrix step of the prescribed rational template estimate.
The columns keep their labels, even when reduction identifies some sites.
No character sum estimate enters the argument.
-/

namespace ProximityGap.PaleyFourRowTransfer

open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Sum of the squares of the column Gram entries. -/
noncomputable def energy (M : I → J → ℝ) : ℝ :=
  ∑ c : J × J, (∑ x, M x c.1 * M x c.2) ^ 2

/-- Transposition preserves the fourth trace. -/
theorem energy_transpose (M : I → J → ℝ) : energy M = energy (fun t x => M x t) := by
  unfold energy
  simp_rw [pow_two, sum_mul_sum, ← sum_product', univ_product_univ]
  conv_lhs => rw [Fintype.sum_prod_type, sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
  ring

/-- Pairwise products of rows, on the original column set. -/
noncomputable def pairs (M : I → J → ℝ) (x : I × I) (t : J) : ℝ := M x.1 t * M x.2 t

/-- Squaring the trace costs a factor of the square of the number of columns.
The resulting correlations use four rows on the same column. -/
theorem four_rows (M : I → J → ℝ) :
    energy M ^ 2 ≤ (Fintype.card J : ℝ) ^ 2 *
      ∑ r : (I × I) × (I × I), (∑ t, pairs M r.1 t * pairs M r.2 t) ^ 2 := by
  have aux : (∑ c : J × J, ((∑ x, M x c.1 * M x c.2) ^ 2) ^ 2) = energy (pairs M) := by
    unfold energy
    refine sum_congr rfl fun c _ => ?_
    congr 1
    rw [pow_two, sum_mul_sum, ← sum_product', univ_product_univ]
    refine sum_congr rfl fun x _ => ?_
    unfold pairs
    ring
  have h : energy M ^ 2 ≤ (univ : Finset (J × J)).card *
      ∑ c : J × J, ((∑ x, M x c.1 * M x c.2) ^ 2) ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [aux, energy_transpose (pairs M), card_univ, Fintype.card_prod, Nat.cast_mul, ← pow_two] at h
  exact h

section
variable [DecidableEq I]

/-- Six possible pairwise coincidences among the four row labels. -/
def repeats (r : (I × I) × (I × I)) : Prop :=
  r.1.1 = r.1.2 ∨ r.1.1 = r.2.1 ∨ r.1.1 = r.2.2 ∨
    r.1.2 = r.2.1 ∨ r.1.2 = r.2.2 ∨ r.2.1 = r.2.2

instance (r : (I × I) × (I × I)) : Decidable (repeats r) := by
  unfold repeats
  infer_instance

private theorem repeats_cost :
    ∑ r : (I × I) × (I × I), (if repeats r then (1 : ℝ) else 0) ≤
      6 * (Fintype.card I : ℝ) ^ 3 := by
  let eq (x y : I) : ℝ := if x = y then 1 else 0
  calc
    _ ≤ ∑ r : (I × I) × (I × I),
        (eq r.1.1 r.1.2 + eq r.1.1 r.2.1 + eq r.1.1 r.2.2 +
          eq r.1.2 r.2.1 + eq r.1.2 r.2.2 + eq r.2.1 r.2.2) := by
        refine sum_le_sum fun r _ => ?_
        unfold repeats eq
        split_ifs <;> simp_all
        all_goals norm_num
    _ = _ := by
        simp only [sum_add_distrib, Fintype.sum_prod_type]
        simp [eq]
        ring

/-- Bound the trace using only correlations on four distinct rows.
The remaining term counts the six possible equalities of labels. -/
theorem distinct_rows (M : I → J → ℝ) (hM : ∀ x t, |M x t| ≤ 1) :
    energy M ^ 2 ≤ (Fintype.card J : ℝ) ^ 2 *
      (6 * (Fintype.card I : ℝ) ^ 3 * (Fintype.card J : ℝ) ^ 2 +
       ∑ r : (I × I) × (I × I), if repeats r then 0 else
          (∑ t, pairs M r.1 t * pairs M r.2 t) ^ 2) := by
  have hp (x : I × I) (t : J) : |pairs M x t| ≤ 1 := by
    rw [pairs, abs_mul]
    simpa using mul_le_mul (hM x.1 t) (hM x.2 t) (abs_nonneg _) zero_le_one
  apply (four_rows M).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (repeats_cost (I := I))
    (sq_nonneg (Fintype.card J : ℝ))) le_rfl)
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  by_cases he : repeats r
  · simp only [he, ite_true, one_mul, add_zero]
    have H : |∑ t, pairs M r.1 t * pairs M r.2 t| ≤ Fintype.card J := by
      apply le_trans (abs_sum_le_sum_abs _ _)
      have h : ∀ t, |pairs M r.1 t * pairs M r.2 t| ≤ 1 := by
        intro t
        rw [abs_mul]
        simpa using mul_le_mul (hp r.1 t) (hp r.2 t) (abs_nonneg _) zero_le_one
      simpa using sum_le_sum (s := (univ : Finset J)) (fun t _ => h t)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
  · simp [he]

end

#print axioms energy_transpose
#print axioms four_rows
#print axioms distinct_rows

end ProximityGap.PaleyFourRowTransfer
