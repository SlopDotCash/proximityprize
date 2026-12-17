/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.NormNum

/-!
# Graded contraction of independently shortened polynomial spaces

The geometric lower product ranks and diagonal evaluation maps are written
inputs, documented in `docs/research/proximity-gap/pp26-squares.md`.
This file proves the full degree-by-degree recurrence comparison from those
inputs, its strict-descent pencil boundary, and the improved small entries.
The production numerical recurrence and inverse-square theorem are not
claimed to be formalized here.
-/

namespace ProximityGap.PrizeSquares

/-- Product ranks supplied by the two pencils and three concavity corners. -/
def productLower (i j : ℕ) : ℕ :=
  if i ≤ 1 then j else if j ≤ 1 then i else
  if i = 2 then j + min j 4 else if j = 2 then i + min i 5 else
  if i = 3 ∧ j = 3 then 8 else i + j + 3

/-- Keep tensor degree instead of summing before contraction. -/
def grade (i j a : ℕ) : ℕ :=
  if a = 0 then j else
  if i ≤ 1 ∨ j ≤ a then 0 else
  if a = 1 then i * j - productLower i j else
  if i = 2 then j + 1 - 4 - a else
  grade (i - 1) j a + grade i (j - 1) (a - 1)
termination_by i + j
decreasing_by all_goals omega

/-- A strictly decreasing nonzero chain loses one dimension at each step.
For a pencil, the chain consists of elements whose first `a` multiples
by its nonconstant rational ratio stay in the second space. -/
theorem strict_chain_bound (d : ℕ → ℕ) (q : ℕ) (hfirst : d 1 ≤ q)
    (hstep : ∀ a, 1 ≤ a → d (a + 1) + 1 ≤ d a ∨ d (a + 1) = 0)
    (a : ℕ) (ha : 1 ≤ a) : d a ≤ q + 1 - a := by
  induction a, ha using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    rcases hstep k hk with h | h
    · omega
    · omega

/-- Abstract numerical consequences of the actual diagonal maps on a finite
rectangle. `pencil` is justified by the strict ratio-chain argument. -/
structure GradedInputs (w : ℕ → ℕ → ℕ → ℕ) (r m : ℕ) : Prop where
  zero : ∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ m → w i j 0 ≤ j
  vanish : ∀ i j a, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ m → 0 < a →
    (i ≤ 1 ∨ j ≤ a) → w i j a = 0
  first : ∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ m →
    w i j 1 ≤ i * j - productLower i j
  pencil : ∀ j a, 2 ≤ r → 1 ≤ j → j ≤ m → 2 ≤ a →
    w 2 j a ≤ j + 1 - 4 - a
  contract : ∀ i j a, 3 ≤ i → i ≤ r → 2 ≤ j → j ≤ m → 2 ≤ a →
    w i j a ≤ w (i - 1) j a + w i (j - 1) (a - 1)

/-- Every tensor degree is bounded by the graded recurrence. -/
theorem graded_contraction_bound {w : ℕ → ℕ → ℕ → ℕ} {r m : ℕ}
    (h : GradedInputs w r m) {i j a : ℕ}
    (hi : 1 ≤ i) (hir : i ≤ r) (hj : 1 ≤ j) (hjm : j ≤ m) :
    w i j a ≤ grade i j a := by
  have aux : ∀ n i j a, i + j = n → 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ m →
      w i j a ≤ grade i j a := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i j a hn hi hir hj hjm
      by_cases ha : a = 0
      · subst a
        rw [grade, ite_eq_left rfl]
        exact h.zero i j hi hir hj hjm
      by_cases hv : i ≤ 1 ∨ j ≤ a
      · rw [grade, ite_eq_right ha, ite_eq_left hv]
        exact le_of_eq (h.vanish i j a hi hir hj hjm (by omega) hv)
      by_cases ha1 : a = 1
      · subst a
        rw [grade, ite_eq_right (by omega : ¬ (1 : ℕ) = 0), ite_eq_right hv, ite_eq_left rfl]
        exact h.first i j hi hir hj hjm
      by_cases hi2 : i = 2
      · subst i
        rw [grade, ite_eq_right ha, ite_eq_right hv, ite_eq_right ha1, ite_eq_left rfl]
        exact h.pencil j a hir hj hjm (by omega)
      rw [grade, ite_eq_right ha, ite_eq_right hv, ite_eq_right ha1, ite_eq_right hi2]
      have left : w (i - 1) j a ≤ grade (i - 1) j a :=
        ih (i - 1 + j) (by omega) (i - 1) j a rfl (by omega) (by omega) hj hjm
      have right : w i (j - 1) (a - 1) ≤ grade i (j - 1) (a - 1) :=
        ih (i + (j - 1)) (by omega) i (j - 1) (a - 1) rfl hi hir
          (by omega) (by omega)
      exact le_trans (h.contract i j a (by omega) hir (by omega) hjm (by omega))
        (Nat.add_le_add left right)
  exact aux (i + j) i j a rfl hi hir hj hjm

/-- The comparison also bounds every finite sum of tensor degrees. -/
theorem graded_population_bound {w : ℕ → ℕ → ℕ → ℕ} {r m : ℕ}
    (h : GradedInputs w r m) {i j : ℕ}
    (hi : 1 ≤ i) (hir : i ≤ r) (hj : 1 ≤ j) (hjm : j ≤ m) (limit : ℕ) :
    ∑ a ∈ Finset.range limit, w i j a ≤ ∑ a ∈ Finset.range limit, grade i j a := by
  exact Finset.sum_le_sum fun a _ => graded_contraction_bound h hi hir hj hjm

/-- This cell formerly had summed ceiling six. -/
theorem grade_four_three : (List.range 3).map (grade 4 3) = [3, 2, 0] := by
  norm_num [List.range_succ, grade, productLower]

/-- Retaining degree one saves a unit beyond the summed recurrence. -/
theorem grade_three_five : (List.range 5).map (grade 3 5) = [5, 4, 2, 1, 0] := by
  norm_num [List.range_succ, grade, productLower]

/-- The second improved corner has summed ceiling twelve. -/
theorem grade_four_four : (List.range 4).map (grade 4 4) = [4, 5, 3, 0] := by
  norm_num [List.range_succ, grade, productLower]

#print axioms strict_chain_bound
#print axioms graded_contraction_bound
#print axioms graded_population_bound
#print axioms grade_four_three
#print axioms grade_three_five
#print axioms grade_four_four

end ProximityGap.PrizeSquares
