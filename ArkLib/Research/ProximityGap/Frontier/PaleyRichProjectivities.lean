/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rich projectivities and cross-ratio collisions

Finite parts of the interpolation and curve argument. The last theorem
takes the rich-map count as input and sums its tail without a logarithm.
-/

namespace ProximityGap.PaleyRichProjectivities

open Finset Polynomial

variable {F : Type*} [Field F]

/-- The two directions fix both entries of the vector evaluated at t. -/
theorem horizontal (a b c d t u v : F) :
    ((a + u) * t + (b - t * u), (c + v) * t + (d - t * v)) =
      (a * t + b, c * t + d) := by
  apply Prod.ext <;> dsimp <;> ring

/-- A coefficient with one root per incidence vanishes identically. -/
theorem contact (f : F[X]) (S : Finset F) (e j : ℕ)
    (hd : f.natDegree ≤ e + j) (hk : e + j < S.card)
    (hz : ∀ a ∈ S, f.eval a = 0) : f = 0 := by
  by_contra h
  have hsub : S.val ⊆ f.roots := fun a ha => (mem_roots h).mpr (hz a ha)
  exact (not_le.mpr hk) ((card_le_degree_of_subset_roots hsub).trans hd)

/-- The horizontal terms of the second derivative cancel after differentiating
the two horizontal first derivatives. -/
theorem cancel (a b c d x y z rest : F)
    (hx : a + c * z = 0) (hy : b + d * z = 0)
    (h : rest + 2 * (a * x + b * y) + 2 * z * (c * x + d * y) = 0) :
    rest = 0 := by
  have he : rest = rest + 2 * (a * x + b * y) + 2 * z * (c * x + d * y) -
      2 * x * (a + c * z) - 2 * y * (b + d * z) := by ring
  rw [h, hx, hy] at he
  simpa using he

/-- Recover all four entries of the matrix in the shifted input coordinate
up to the same scalar from the value and two derivatives. -/
theorem jet (a b c d : F) (hd : d ≠ 0) :
    let w := b / d
    let u := (a * d - b * c) / d ^ 2
    let v := -2 * c * u / d
    let r := 2 * u / d
    (2 * u ^ 2 - w * v, 2 * w * u, -v, 2 * u) = (r * a, r * b, r * c, r * d) := by
  dsimp
  ext <;> field_simp
  ring

theorem height (s p D w u v : ℝ) (hs : 0 < s) (hp : 1 + 5 * D < p) (hp' : 0 < p)
    (hw : p * w ≤ s) (hu : p * u ≤ D * s) (hv : p * v ≤ 3 * D * s)
    (h : s ≤ w + 2 * u + v) : False := by
  linarith [mul_lt_mul_of_pos_right hp hs, mul_le_mul_of_nonneg_left h hp'.le]

noncomputable def third (j : ℕ) : ℝ := (j : ℝ) * (j - 1 : ℝ) * (j - 2 : ℝ)

noncomputable def fourth (j : ℕ) : ℝ := third j * (j - 3 : ℝ)

private theorem third_nonneg (j : ℕ) : 0 ≤ third j := by
  unfold third
  by_cases hj : j ≤ 1
  · interval_cases j <;> norm_num
  have h : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
  exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)

private theorem increment (j k : ℕ) :
    fourth (min k (j + 1)) ≤ fourth (min k j) +
      (if j < k then 4 * ((j : ℝ) + 1) ^ 3 else 0) := by
  by_cases h : j < k
  · rw [ite_eq_left h, min_eq_right h, min_eq_right h.le]
    unfold fourth third
    push_cast
    nlinarith [sq_nonneg (j : ℝ)]
  · have h' := le_of_not_gt h
    rw [ite_eq_right h, min_eq_left h', min_eq_left (h'.trans (Nat.le_succ _)), add_zero]

private theorem step (j m L : ℝ) (hj : 0 < j)
    (h : (j + 1) ^ 5 * L ≤ 4375 * m ^ 6) :
    4 * (j + 1) ^ 3 * L ≤
      17500 * m ^ 6 * (1 / j - 1 / (j + 1)) := by
  have hp : 0 < j + 1 := by linarith
  have he : 1 / (j + 1) ^ 2 ≤ 1 / j - 1 / (j + 1) := by
    field_simp
    linarith
  calc
    _ ≤ 17500 * m ^ 6 * (1 / (j + 1) ^ 2) := by
      field_simp
      linarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

variable {ι : Type*} [Fintype ι]

/-- No logarithmic loss on summing the fourth factorial moment. The
hypothesis on the third factorial moment comes from sharp three-transitivity. -/
theorem collisions (m : ℕ) (k : ι → ℕ) (hk : ∀ i, k i ≤ m)
    (ht : ∑ i, third (k i) ≤ (m : ℝ) ^ 6)
    (hl : ∀ j : ℕ, 140 ≤ j → j < m →
      ((j : ℝ) + 1) ^ 5 * (univ.filter fun i => j < k i).card ≤
        4375 * (m : ℝ) ^ 6) :
    ∑ i, fourth (k i) ≤ 265 * (m : ℝ) ^ 6 := by
  have base : ∑ i, fourth (min (k i) 140) ≤ 140 * (m : ℝ) ^ 6 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 140))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases le_total (k i) 140 with hi | hi
    · rw [min_eq_left hi, fourth, mul_comm]
      have hi' : (k i : ℝ) ≤ 140 := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right (by linarith) (third_nonneg _)
    · rw [min_eq_right hi]
      have h : (140 : ℝ) ≤ k i := by exact_mod_cast hi
      have h₂ := mul_le_mul h (show (139 : ℝ) ≤ k i - 1 by linarith)
        (by norm_num) (by positivity)
      have h₃ := mul_le_mul h₂ (show (138 : ℝ) ≤ k i - 2 by linarith)
        (by norm_num) (by positivity)
      unfold fourth third
      norm_num
      linarith
  by_cases hm : m ≤ 140
  · simp_rw [min_eq_left ((hk _).trans hm)] at base
    linarith [show 0 ≤ (m : ℝ) ^ 6 by positivity]
  have partial_sum (j : ℕ) (hj : 140 ≤ j) (hj' : j ≤ m) :
      ∑ i, fourth (min (k i) j) ≤ 140 * (m : ℝ) ^ 6 +
        17500 * (m : ℝ) ^ 6 * (1 / 140 - 1 / j) := by
    induction j, hj using Nat.le_induction with
    | base => simpa using base
    | succ j hj ih =>
      have h := step (j : ℝ) m ((univ.filter fun i => j < k i).card : ℝ)
        (by exact_mod_cast (show 0 < j by omega)) (hl j hj hj')
      have hi := sum_le_sum (s := (univ : Finset ι)) fun i _ => increment j (k i)
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm _ (4 * _)] at hi
      push_cast
      linarith only [hi, ih (by omega), h]
  have h := partial_sum m (by omega) le_rfl
  simp_rw [min_eq_left (hk _)] at h
  linarith [show 0 ≤ (m : ℝ) ^ 6 * (1 / m) by positivity]

#print axioms horizontal
#print axioms contact
#print axioms cancel
#print axioms jet
#print axioms height
#print axioms collisions

end ProximityGap.PaleyRichProjectivities
