/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

/-! # Scalar degrees after removing a moving center

At covered sites the coefficient of translated value degree i has a further
factor of order (i-k)₊. We check the factor extraction for finite sums and
the resulting cubic saving in the local condition count. The geometric
factor estimates for the second prime are separate inputs.
-/

set_option autoImplicit false

namespace ProximityGap.McaCenterLayers
open Finset

/-- Extract the additional power before taking coordinate jets.
The coefficients include the binomial factors of the translation. -/
theorem extract {R : Type*} [CommRing R] (T : R) (S : Finset ℕ) (f : ℕ → R)
    (k i : ℕ) (low : ∀ j ∈ S, i ≤ j) :
    (∑ j ∈ S, T ^ (j - k) * f j) =
      T ^ (i - k) * ∑ j ∈ S, T ^ (j - k - (i - k)) * f j := by
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have h := low j hj
  rw [← mul_assoc, ← pow_add, show i - k + (j - k - (i - k)) = j - k by omega]

private theorem layer_sum (q k : ℕ) :
    (∑ i ∈ range q, (i - k)) = (q - k).choose 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, ih]
    by_cases hk : k ≤ q
    · rw [show q + 1 - k = q - k + 1 by omega, Nat.choose_succ_succ' _ 1]
      simp [Nat.add_comm]
    · simp [show q + 1 - k = 0 by omega, show q - k = 0 by omega]

/-- Total number of scalar columns saved over all jets of order below q. -/
theorem saving (q k : ℕ) :
    (∑ i ∈ range q, (i - k) * (q - i)) = (q - k + 1).choose 3 := by
  induction q with
  | zero => simp <;> decide
  | succ q ih =>
    have h : (∑ i ∈ range (q+1), (i-k) * (q+1-i)) =
        (∑ i ∈ range (q+1), (i-k)) + ∑ i ∈ range q, (i-k) * (q-i) := by
      rw [sum_range_succ, sum_range_succ (fun i => i-k)]
      have hstep : (∑ i ∈ range q, (i-k) * (q+1-i)) =
          (∑ i ∈ range q, (i-k)) + ∑ i ∈ range q, (i-k) * (q-i) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        rw [show q+1-i = 1 + (q-i) by omega, Nat.mul_add, Nat.mul_one]
      rw [hstep, show q+1-q = 1 by omega, Nat.mul_one]
      omega
    rw [h, layer_sum, ih]
    by_cases hk : k ≤ q
    · rw [show q + 1 - k = q - k + 1 by omega, Nat.choose_succ_succ' (q-k+1) 2]
    · simp [show q + 1 - k = 0 by omega, show q - k = 0 by omega]

/-- The exact scalar row count after the extra division. -/
theorem rows (s q k : ℕ) (hq : q ≤ s) (hk : k ≤ s) :
    (∑ i ∈ range q, (s+1-max i k) * (q-i)) + (q-k+1).choose 3 =
      (s+1-k) * (q+1).choose 2 := by
  have htri : (∑ i ∈ range q, (q-i)) = (q+1).choose 2 := by
    induction q with
    | zero => simp
    | succ q ih =>
      have hsum : (∑ i ∈ range q, (q+1-i)) = q + ∑ i ∈ range q, (q-i) := by
        calc
          _ = ∑ i ∈ range q, (1+(q-i)) := by
            apply sum_congr rfl
            intro i hi
            have := mem_range.mp hi
            omega
          _ = _ := by simp [sum_add_distrib]
      rw [sum_range_succ, hsum, ih (by omega), Nat.choose_succ_succ' (q+1) 1]
      simp only [Nat.choose_one_right, show (1 : ℕ) + 1 = 2 from rfl]
      omega
  rw [← saving, ← sum_add_distrib, ← htri, mul_sum]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [← Nat.add_mul, show s+1-max i k+(i-k) = s+1-k by omega]

#print axioms extract
#print axioms saving
#print axioms rows

end ProximityGap.McaCenterLayers
