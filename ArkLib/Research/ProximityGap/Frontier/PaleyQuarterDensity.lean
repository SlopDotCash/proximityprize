/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A directed quarter-density estimate from triangles and reversed edges

Use the matrix of the undirected union. The final identity for the
directed count is inclusion-exclusion with the transpose. All counts
here are ordered and unnormalized.
-/
set_option autoImplicit false
open Finset
namespace ProximityGap.PaleyQuarterDensity
variable {I : Type*} [Fintype I]

theorem triangles (a : I → I → ℝ) (hs : ∀ i j, a i j = a j i)
    (hn : ∀ i j, 0 ≤ a i j) (hb : ∀ i j, a i j ≤ 1) :
    let n := (Fintype.card I : ℝ)
    let e := ∑ i, ∑ j, a i j
    let t := ∑ i, ∑ j, ∑ k, a i j * (a i k * a j k)
    2 * e ^ 2 ≤ n * (n * e + t) := by
  let d := fun i => ∑ j, a i j
  let n := (Fintype.card I : ℝ)
  have h0 : 0 ≤ n := Nat.cast_nonneg _
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℝ)) d
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hc
  have count : (∑ i, ∑ j, a i j * (d i + d j)) = 2 * ∑ i, d i ^ 2 := by
    have flip : (∑ i, ∑ j, a i j * d j) = ∑ i, ∑ j, a i j * d i := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hs i j]
    simp only [mul_add, sum_add_distrib, flip]
    rw [← two_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, sq]
  have h (i j : I) :
      a i j * (d i + d j) ≤ n * a i j + ∑ k, a i j * (a i k * a j k) := by
    have hsum := sum_le_sum (s := univ) (fun k _ =>
      show a i k + a j k ≤ 1 + a i k * a j k by
        nlinarith [mul_nonneg (sub_nonneg.mpr (hb i k)) (sub_nonneg.mpr (hb j k))])
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hsum
    rw [← mul_sum, mul_comm n, ← mul_add]
    exact mul_le_mul_of_nonneg_left hsum (hn i j)
  change 2 * (∑ i, d i) ^ 2 ≤ n * (n * (∑ i, ∑ j, a i j) + _)
  calc
    _ ≤ 2 * (n * ∑ i, d i ^ 2) := mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = n * (∑ i, ∑ j, a i j * (d i + d j)) := by rw [count]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ h0
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => h i j

theorem directed {n e t u c : ℝ} (ht : 2 * e ^ 2 ≤ n * (n * e + t))
    (hc : 2 * u = e + c) :
    4 * n ^ 2 * u ≤ n ^ 4 + 2 * n * t + 2 * n ^ 2 * c := by
  nlinarith [sq_nonneg (2 * e - n ^ 2), congrArg (fun y => n ^ 2 * y) hc]

#print axioms triangles
#print axioms directed
end ProximityGap.PaleyQuarterDensity
