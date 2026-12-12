/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting on translated binary spheres

The radius constraint controls the distance sum even for a family indexed
with multiplicity. A second Cauchy inequality aggregates the contributions
of all the centers.
-/

set_option autoImplicit false
namespace ProximityGap.McaSphericalCompression
open Finset

variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z]

/-- Ordered distance, with diagonal included, on one sphere. -/
theorem distance (x : I → J → ℤ) (r : ℤ)
    (bit : ∀ i j, x i j ^ 2 = x i j) (radius : ∀ i, ∑ j, x i j = r) :
    (Fintype.card J : ℤ) * (∑ i, ∑ k, ∑ j, (x i j - x k j) ^ 2) ≤
      2 * r * (Fintype.card J - r) * (Fintype.card I : ℤ) ^ 2 := by
  let a (j : J) := ∑ i, x i j
  let m : ℤ := Fintype.card I
  have one (j : J) :
      ∑ i, ∑ k, (x i j - x k j)^2 = 2*m*a j - 2*(a j)^2 := by
    simp only [sub_sq, bit, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
      sum_const, card_univ, nsmul_eq_mul, m, a]
    ring
  have total : ∑ j, a j = m*r := by
    unfold a
    rw [sum_comm]
    simp [radius, m]
  have cost : (∑ i, ∑ k, ∑ j, (x i j - x k j)^2) =
      2*m*(m*r) - 2*∑ j, (a j)^2 := by
    rw [show (∑ i, ∑ k, ∑ j, (x i j - x k j)^2) =
        ∑ j, ∑ i, ∑ k, (x i j - x k j)^2 by
          rw [sum_comm (s := (univ : Finset J))]
          exact sum_congr rfl fun i _ => sum_comm]
    simp only [one, sum_sub_distrib, ← mul_sum, total]
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := a)
  rw [total, card_univ] at cs
  rw [cost]
  unfold m at *
  linarith

/-- Subtract the ordered distance sum from a uniform pair weight.
The words can depend on the center via a dependent indexing type. -/
theorem localWeight (x : I → J → ℤ) (r d : ℤ)
    (bit : ∀ i j, x i j ^ 2 = x i j) (radius : ∀ i, ∑ j, x i j = r) :
    ((Fintype.card J : ℤ) * d - 2 * r * (Fintype.card J - r)) *
        (Fintype.card I : ℤ) ^ 2 ≤
      (Fintype.card J : ℤ) * ∑ i, ∑ k, (d - ∑ j, (x i j - x k j) ^ 2) := by
  have h := distance x r bit radius
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  linarith

/-- Aggregate the local estimates when all masks lie on the same
number of translated spheres. -/
theorem aggregate (m w : Z → ℤ) (n r d v l : ℤ)
    (pos : 0 ≤ n * d - 2 * r * (n - r))
    (total : ∑ z, m z = v * l)
    (localBound : ∀ z, (n * d - 2 * r * (n - r)) * m z ^ 2 ≤ n * w z) :
    (n * d - 2 * r * (n - r)) * (v * l) ^ 2 ≤
      (Fintype.card Z : ℤ) * (n * ∑ z, w z) := by
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := m)
  rw [total, card_univ] at cs
  have b := sum_le_sum (s := univ) (fun z _ => localBound z)
  rw [← mul_sum, ← mul_sum] at b
  apply (mul_le_mul_of_nonneg_left cs pos).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left b (by omega)

/-- The height comparison uses twice the exponents to accommodate odd minors. -/
theorem conjugates :
    4 * (7 * 3 + 148 * 3) < 2 * 254 * 4 ∧
    8 * (16 * 4 + 148 * 8) < 2 * 254 * 20 ∧
    64 * (127 * 7 + 148 * 63) < 2 * 254 * 1302 := by decide

#print axioms distance
#print axioms localWeight
#print axioms aggregate
#print axioms conjugates

end ProximityGap.McaSphericalCompression
