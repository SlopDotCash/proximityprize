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

/-- A bound on the second moment of the undirected degrees of a link. -/
theorem wedges (a : I → I → ℝ) (hs : ∀ i j, a i j = a j i)
    (hn : ∀ i j, 0 ≤ a i j) (hb : ∀ i j, a i j ≤ 1) :
    let n := (Fintype.card I : ℝ)
    let e := ∑ i, ∑ j, a i j
    let t := ∑ i, ∑ j, ∑ k, a i j * (a i k * a j k)
    2 * (∑ i, (∑ j, a i j) ^ 2) ≤ n * e + t := by
  let d := fun i => ∑ j, a i j
  let n := (Fintype.card I : ℝ)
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
  change 2 * (∑ i, d i ^ 2) ≤ n * (∑ i, ∑ j, a i j) + _
  rw [← count]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => h i j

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
  change 2 * (∑ i, d i) ^ 2 ≤ n * (n * (∑ i, ∑ j, a i j) + _)
  calc
    _ ≤ 2 * (n * ∑ i, d i ^ 2) := mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = n * (2 * ∑ i, d i ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (wedges a hs hn hb) h0

/-- A directed link with reciprocal edges removed. Controlling both
marginals at once saves a factor of two in the single-entry terms. -/
theorem marginals (w : I → I → ℝ) (hn : ∀ i j, 0 ≤ w i j)
    (hb : ∀ i j, w i j + w j i ≤ 1) :
    let a := fun i j => w i j + w j i
    2 * (∑ i, ((∑ j, w i j) ^ 2 + (∑ j, w j i) ^ 2)) ≤
      (Fintype.card I : ℝ) * (∑ i, ∑ j, a i j) +
        ∑ i, ∑ j, ∑ k, a i j * (a i k * a j k) := by
  let a := fun i j => w i j + w j i
  refine le_trans ?_ (wedges a (fun _ _ => add_comm _ _)
    (fun i j => add_nonneg (hn i j) (hn j i)) hb)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
  simp only [a, sum_add_distrib]
  have p : 0 ≤ ∑ j, w i j := sum_nonneg fun j _ => hn i j
  have q : 0 ≤ ∑ j, w j i := sum_nonneg fun j _ => hn j i
  nlinarith [mul_nonneg p q]

/-- In the limiting corner comparison, the two single entries cost
one copy of the norm bound and the remaining five cost its square. -/
theorem corner_gap {x ρ d : ℝ} (hd : d ≤ 1/4) (hd' : 0 ≤ d)
    (hn : 0 ≤ ρ) (hρ : ρ ^ 4 ≤ 40 * (6 / 10^6 : ℝ))
    (hk : x ^ 4 ≤ d/128 + (6/10^6)/32 + (ρ + 5*ρ^2)*d/32 + 54*(6/10^6)) :
    x < 1/4 - 6/10^6 := by
  have hr : ρ ≤ 1/8 := by
    by_contra! h
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) h.le 4
    linarith
  have he := mul_le_mul
    (add_le_add hr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hr 2)
      (by norm_num : (0:ℝ) ≤ 5))) hd hd' (by norm_num)
  by_contra! h
  have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4 - 6/10^6) h 4
  linarith

theorem directed {n e t u c : ℝ} (ht : 2 * e ^ 2 ≤ n * (n * e + t))
    (hc : 2 * u = e + c) :
    4 * n ^ 2 * u ≤ n ^ 4 + 2 * n * t + 2 * n ^ 2 * c := by
  nlinarith [sq_nonneg (2 * e - n ^ 2), congrArg (fun y => n ^ 2 * y) hc]

#print axioms wedges
#print axioms marginals
#print axioms corner_gap
#print axioms triangles
#print axioms directed
end ProximityGap.PaleyQuarterDensity
