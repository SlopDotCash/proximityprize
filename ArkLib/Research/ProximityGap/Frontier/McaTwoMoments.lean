/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic

/-! # Multiplicity of folded vectors

Two reductions of a determinant give squared separation 250. Translating
by twice the center and scaling the vectors by two makes all coordinates
integral. These bounds apply even if the center was half-integral.
-/

set_option autoImplicit false
namespace ProximityGap.McaTwoMoments
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The loss in the squared-distance estimate is a square of a sum. -/
theorem scalar (f : I → ℤ) :
    ∑ i, ∑ k, (f i - f k)^2 ≤ 2 * (Fintype.card I : ℤ) * ∑ i, f i ^ 2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
    sum_const, card_univ, nsmul_eq_mul]
  nlinarith [sq_nonneg (∑ i, f i)]

/-- Pairwise separation versus radius, with the diagonal included. -/
theorem packing (x : I → J → ℤ) (r : ℤ)
    (sep : ∀ i k, i ≠ k → 1000 ≤ ∑ j, (x i j - x k j) ^ 2)
    (rad : ∀ i, ∑ j, x i j ^ 2 ≤ 4 * r) :
    (Fintype.card I : ℤ) * (125 - r) ≤ 125 := by
  classical
  let dist (i k : I) := ∑ j, (x i j - x k j)^2
  let m : ℤ := Fintype.card I
  have lower (i : I) : m*1000-1000 ≤ ∑ k, dist i k := by
    have one (k : I) : 1000 - (if i = k then 1000 else 0) ≤ dist i k := by
      by_cases h : i = k
      · simp [dist, h]
      simpa [h] using sep i k h
    have h := sum_le_sum (s := univ) (fun k _ => one k)
    simpa [sum_sub_distrib, m] using h
  have a := sum_le_sum (s := univ) (fun i _ => lower i)
  rw [sum_const, card_univ, nsmul_eq_mul] at a
  have b : ∑ i, ∑ k, dist i k ≤ 2*m * ∑ i, ∑ j, x i j ^ 2 := by
    unfold dist
    rw [show (∑ i, ∑ k, ∑ j, (x i j - x k j)^2) =
        ∑ j, ∑ i, ∑ k, (x i j - x k j)^2 by
          rw [sum_comm (s := (univ : Finset J))]
          exact sum_congr rfl fun i _ => sum_comm,
        sum_comm (s := (univ : Finset I)) (t := (univ : Finset J)), mul_sum]
    exact sum_le_sum fun j _ => scalar (fun i => x i j)
  have c := sum_le_sum (s := univ) (fun i _ => rad i)
  rw [sum_const, card_univ, nsmul_eq_mul] at c
  have nn : 0 ≤ m := by unfold m; omega
  have h := (a.trans b).trans (mul_le_mul_of_nonneg_left c (by omega))
  change m * (125-r) ≤ 125
  rcases nn.eq_or_lt with h₀|h₀
  · rw [← h₀, zero_mul]
    decide
  apply le_of_mul_le_mul_left _ h₀
  change m * (m*1000-1000) ≤ 2*m * (m * (4*r)) at h
  linarith

/-- Rotation separates the two moments even with an unknown common slope. -/
theorem rotation {F : Type*} [Field F] {a b z x y u v : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hz : z ^ 2 ≠ 1)
    (first : a * x + b * y = 0) (second : a * u + b * z ^ 2 * v = 0)
    (plus : x + u = 0) (minus : y + v = 0) : x = 0 ∧ y = 0 := by
  have h : b * (z^2-1) * y = 0 := by
    linear_combination a * plus + b*z^2 * minus - first - second
  have hy := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hb (sub_ne_zero.mpr hz))
  rw [hy, mul_zero, add_zero] at first
  exact ⟨(mul_eq_zero.mp first).resolve_left ha, hy⟩

set_option exponentiation.threshold 300 in
theorem size :
    let L := 154095187621958656428822154526901524485 - 40
    2^265 * (2^121)^2 < (L^2 - L*2^121)^2 := by decide

#print axioms scalar
#print axioms packing
#print axioms rotation
#print axioms size

end ProximityGap.McaTwoMoments
