/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite estimates for square fibers of split binary forms

The first inequality converts even total contact to a divisor bound.
The next two lemmas treat sorted weights and the projection rank threshold.
The geometric and arithmetic inputs are separate.
-/

namespace ProximityGap.PaleySquareFibers

open Finset

/-- At a prime divisor the Jacobian loses at most one order from the
selected coordinates. A nonzero total contact on a square cover is even. -/
theorem contact (selected other order : ℕ)
    (he : Even (selected + other)) (ho : selected ≤ order + 1) :
    selected ≤ 2 * order + other := by
  obtain ⟨v, hv⟩ := he
  omega

/-- Summation by parts with decreasing weights, using prefix bounds
including the final prefix. -/
theorem sorted (n : ℕ) (a w : ℕ → ℝ)
    (hw : ∀ j < n, w (j + 1) ≤ w j) (hz : w n = 0)
    (ha : ∀ j < n, 0 ≤ ∑ i ∈ range (j + 1), a i) :
    0 ≤ ∑ i ∈ range n, w i * a i := by
  let s (j : ℕ) := ∑ i ∈ range j, a i
  have he (j : ℕ) : w j * a j =
      (w j - w (j + 1)) * s (j + 1) + (w (j + 1) * s (j + 1) - w j * s j) := by
    unfold s
    rw [sum_range_succ]
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_range_sub (fun j => w j * s j), hz, zero_mul,
    show s 0 = 0 by simp [s], mul_zero, sub_zero, add_zero]
  exact sum_nonneg fun j hj =>
    mul_nonneg (sub_nonneg.mpr (hw j (mem_range.mp hj))) (ha j (mem_range.mp hj))

/-- A greedy basis with these prefix ranks wins against the uniform
fraction (s+1)/(2s) for every nonnegative decreasing price vector. -/
theorem greedy (n : ℕ) (b w : ℕ → ℝ)
    (hw : ∀ j < n, w (j + 1) ≤ w j) (hz : w n = 0)
    (hr : ∀ j < n, (j : ℝ) + 2 ≤ 2 * ∑ i ∈ range (j + 1), b i) :
    ((n : ℝ) + 1) * ∑ i ∈ range n, w i ≤
      2 * (n : ℝ) * ∑ i ∈ range n, w i * b i := by
  let a (i : ℕ) := 2 * (n : ℝ) * b i - (n + 1 : ℝ)
  have ha (j : ℕ) (hj : j < n) : 0 ≤ ∑ i ∈ range (j + 1), a i := by
    unfold a
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    push_cast
    have h : (j : ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n from hj)
    linarith only [h, mul_le_mul_of_nonneg_left (hr j hj) (Nat.cast_nonneg (α := ℝ) n)]
  have h := sorted n a w hw hz ha
  have he (i : ℕ) : w i * a i = 2 * (n : ℝ) * (w i * b i) - (n + 1 : ℝ) * w i := by
    unfold a
    ring
  simp_rw [he] at h
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h
  exact sub_nonneg.mp h

/-- The coefficient left after averaging the canonical divisor inequalities. -/
theorem slack (s h x : ℝ) (hs : 0 < s) (hh : 2 * s + 2 < h)
    (hx : s + 1 ≤ 2 * s * x) : 0 < (h - 2) * x - h / 2 := by
  have hh' : 0 < h - 2 := by linarith
  apply pos_of_mul_pos_right _ (show 0 ≤ 2 * s by linarith)
  linarith [mul_le_mul_of_nonneg_left hx hh'.le]

/-- If a projection can be counted using k free coordinates and consumes
at least twice as many slots, the square of the total count fits the budget. -/
theorem project (n k l b : ℕ) (a x y : ℝ) (hb : 1 ≤ b)
    (hk : 2 * k + l ≤ n) (hx : x ^ 2 ≤ a ^ 2 * (b : ℝ) ^ (2 * k))
    (hy : y ^ 2 ≤ (b : ℝ) ^ l) :
    (x * y) ^ 2 ≤ a ^ 2 * (b : ℝ) ^ n := by
  rw [mul_pow]
  refine (mul_le_mul hx hy (sq_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hb : (1 : ℝ) ≤ b) hk) (sq_nonneg _)

/-- One height must be supported by the other factors when the product
is a square. The first inequality is the supplied truncated height bound. -/
theorem largest (h e x y c R : ℝ)
    (hl : (h - 2 - e) * x ≤ R + c)
    (hu : 2 * R ≤ h * (x + y) + c) :
    (h - 4 - 2 * e) * x ≤ h * y + 3 * c := by
  linarith

/-- A separate cost for square tuples in a finite weighted character
moment. The other input is a uniform nonsquare character estimate. -/
theorem moment {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : ℕ) (f : ι → κ → ℝ) (w : ι → ℝ) (E : Finset (Fin s → κ))
    (A B : ℝ) (hb : 0 ≤ B)
    (he : ∀ t ∈ E, (∑ i, w i * ∏ j, f i (t j)) ≤ A)
    (ho : ∀ t ∉ E, (∑ i, w i * ∏ j, f i (t j)) ≤ B) :
    (∑ i, w i * (∑ x, f i x) ^ s) ≤
      E.card * A + (Fintype.card κ : ℝ) ^ s * B := by
  classical
  simp_rw [Fintype.sum_pow, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ t : Fin s → κ, ((if t ∈ E then A else 0) + B) := by
      refine sum_le_sum fun t _ => ?_
      by_cases ht : t ∈ E
      · rw [ite_eq_left ht]
        exact (he t ht).trans (le_add_of_nonneg_right hb)
      · rw [ite_eq_right ht, zero_add]
        exact ho t ht
    _ = _ := by
      rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow]

#print axioms largest
#print axioms moment
#print axioms contact
#print axioms sorted
#print axioms greedy
#print axioms slack
#print axioms project

end ProximityGap.PaleySquareFibers
