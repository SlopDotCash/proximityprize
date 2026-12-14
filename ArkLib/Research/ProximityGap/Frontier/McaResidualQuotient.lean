/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Per-witness residual charges for first-order MCA interpolation

These are the discrete summation, degree-six comparison and budget implications
in mca-residual-quotient.md. The polynomial intersection inequalities, dimension
estimates and geometric bounds on the number of rows are inputs.
-/

set_option autoImplicit false

namespace ProximityGap.McaResidualQuotient

/-- The same local orders work for every row. Only the hit indicator varies. -/
theorem weighted_row {ι : Type*} (sites : Finset ι) (hit m I rem : ι → ℕ)
    (r t A R : ℕ)
    (hits : A ≤ ∑ x ∈ sites, hit x)
    (localBound : ∀ x ∈ sites, I x ≤ rem x + m x * hit x)
    (resultant : ∑ x ∈ sites, rem x ≤ R) :
    r * A + t * (∑ x ∈ sites, I x) ≤
      (∑ x ∈ sites, (r + t * m x) * hit x) + t * R := by
  have hb := Finset.sum_le_sum localBound
  rw [Finset.sum_add_distrib] at hb
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hi := Nat.mul_le_mul_left t (hb.trans (Nat.add_le_add_right resultant _))
  rw [mul_add] at hi
  have hn := Nat.mul_le_mul_left r hits
  omega

/-- The two resultant inequalities imply positivity on the whole weight interval.
Here x is twice the excess in total intersection charge, y the excess in the
weighted hit sum in the same units, and u twice the excess in degree. -/
theorem tilt {x y u K N U : ℤ}
    (degree : 0 ≤ u) (plane : x ≤ 11 * u) (residual : x ≤ y + 10 * u)
    (positive : 0 ≤ K) (left : K ≤ U) (right : 11 * U ≤ N + K) :
    U * x ≤ K * y + N * u := by
  have h₁ := mul_le_mul_of_nonneg_left residual positive
  have h₂ := mul_le_mul_of_nonneg_left plane (sub_nonneg.mpr left)
  have h₃ := mul_le_mul_of_nonneg_right right degree
  linarith only [h₁, h₂, h₃]

/-- Transfer the strict surplus at the reference point via both bounds. -/
theorem degree_six {n w I P K N U source cost base : ℤ}
    (weight : 6 * n ≤ w)
    (plane : 2 * I + 36 * n ≤ 11 * w)
    (residual : 2 * I + 35 * n ≤ 2 * P + 10 * w)
    (positive : 0 ≤ K) (left : K ≤ U) (right : 11 * U ≤ N + K)
    (global : base + K * (2 * P - 5 * n) + N * (w - 6 * n) < source)
    (charges : cost ≤ base + U * (2 * I - 30 * n)) :
    cost < source := by
  have h := tilt (x := 2 * I - 30 * n) (y := 2 * P - 5 * n) (u := w - 6 * n)
    (by omega) (by omega) (by omega) positive left right
  linarith only [global, charges, h]

/-- Either the short Taylor estimate or the linear estimate pays at each length. -/
theorem linear {M n : ℕ} (hn : 1 ≤ n)
    (affine : M ≤ 727192105227600 + 261302 * n)
    (short : M ≤ 561600 * n * n + 25000000 * n) :
    M < 2 ^ 35 * n := by
  by_cases h : n ≤ 40000
  · have hh := Nat.mul_le_mul_right n (show 561600 * n ≤ 561600 * 40000 by omega)
    rw [mul_assoc] at short hh
    omega
  · omega

/-- The plane estimate at the benchmark length already suffices at 178 bits. -/
theorem sponsor {M p : ℕ} (hp : 2 ^ 178 ≤ p)
    (affine : M ≤ 727192105227600 + 261302 * 2 ^ 30) :
    M * 2 ^ 128 ≤ p := by omega

#print axioms weighted_row
#print axioms tilt
#print axioms degree_six
#print axioms linear
#print axioms sponsor

end ProximityGap.McaResidualQuotient
