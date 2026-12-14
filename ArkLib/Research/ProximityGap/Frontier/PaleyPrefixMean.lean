/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A signed mean lower bound from decreasing squared responses

The comparison profile may consist of the root mean square in each
target cell. All sums here have counting measure. E is the allowance
on prefix sums, and G is the deficit from the allowed total.
-/
set_option autoImplicit false
open Finset
noncomputable section
namespace ProximityGap.PaleyPrefixMean

def slope (w : ℝ) : ℝ := if w ≤ 1/2 then 10 else 1/(2*w)

theorem support (w c : ℝ) (hw : -2/5 ≤ w) (hc : 1/2 ≤ c) :
    slope w * (w^2-c^2) ≤ w-c := by
  unfold slope
  split
  · rename_i h
    nlinarith only [mul_nonneg (show 0 ≤ c-w by linarith) (show 0 ≤ 10*(c+w)-1 by linarith)]
  · rename_i h
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_iff₀ (by linarith : 0 < 2*w)).mpr (by nlinarith only [sq_nonneg (w-c)])

theorem ordered (x y : ℝ) (h : y^2 ≤ x^2) (hx : -2/5 ≤ x) :
    slope x ≤ slope y := by
  unfold slope
  split <;> split
  · exact le_rfl
  · rename_i ha hb
    exfalso
    nlinarith
  · rename_i ha hb
    exact (div_le_iff₀ (by linarith : 0 < 2*x)).mpr (by linarith)
  · apply one_div_le_one_div_of_le (by linarith)
    nlinarith

theorem range_slope (x : ℝ) (hx : x ≤ 1) : 1/2 ≤ slope x ∧ slope x ≤ 10 := by
  unfold slope
  split
  · constructor <;> norm_num
  · exact ⟨one_div_le_one_div_of_le (by linarith) (by linarith),
      (div_le_iff₀ (by linarith : 0 < 2*x)).mpr (by linarith)⟩

theorem prefix_sum (a v : ℕ → ℝ) (E : ℝ)
    (ha : ∀ i, a i ≤ a (i+1)) (n : ℕ)
    (h : ∀ i ≤ n, ∑ j ∈ range i, v j ≤ E) :
    a 0*E + a n*((∑ j ∈ range n, v j)-E) ≤ ∑ j ∈ range n, a j*v j := by
  induction n with
  | zero => simp only [range_zero, sum_empty]; linarith
  | succ n ih =>
    have prev := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    rw [sum_range_succ,sum_range_succ]
    have he := h (n+1) le_rfl
    rw [sum_range_succ] at he
    linarith only [prev, mul_nonneg (sub_nonneg.mpr (ha n)) (sub_nonneg.mpr he)]

theorem signed_mean (w c : ℕ → ℝ) (n : ℕ) (E G : ℝ)
    (hw : ∀ i, -2/5 ≤ w i ∧ w i ≤ 1) (hc : ∀ i, 1/2 ≤ c i)
    (hs : ∀ i, (w (i+1))^2 ≤ (w i)^2)
    (hE : 0 ≤ E) (hG : 0 ≤ G)
    (hp : ∀ i ≤ n, ∑ j ∈ range i, ((w j)^2 - (c j)^2) ≤ E)
    (ht : E-G ≤ ∑ j ∈ range n, ((w j)^2 - (c j)^2)) :
    (∑ j ∈ range n, c j) + E/2 - 10*G ≤ ∑ j ∈ range n, w j := by
  have hp' := prefix_sum (fun i => slope (w i)) (fun i => (w i)^2 - (c i)^2) E
    (fun i => ordered _ _ (hs i) (hw i).1) n hp
  have hl := sum_le_sum (s := range n)
    (fun i _ => support (w i) (c i) (hw i).1 (hc i))
  rw [sum_sub_distrib] at hl
  have h0 := (range_slope _ (hw 0).2).1
  obtain ⟨hn,hn'⟩ := range_slope _ (hw n).2
  linarith only [hp', hl, mul_le_mul_of_nonneg_right h0 hE,
    mul_le_mul_of_nonneg_right hn' hG,
    mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ slope (w n))]

#print axioms signed_mean
end ProximityGap.PaleyPrefixMean
