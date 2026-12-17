/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A sixth moment test for rank on a short set of conjugate blocks

The input weights are normalized squared norms of character sums of
positive semidefinite Gram matrices. The principal character is separated.
The character estimate and construction of the weights are written.
-/

set_option autoImplicit false
namespace ProximityGap.DyadicSpectralRank

open Finset

/-- A pointwise version of the estimate at scale s. -/
theorem pointwise {s x w : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hw' : w ≤ 1) :
    3 * s * (w * x) ≤ 2 * w + s * (s^2 * x^3) := by
  have ht := mul_nonneg hs hx
  have h1 := mul_nonneg (sq_nonneg (s*x - 1)) (show 0 ≤ s*x+2 by linarith)
  have h2 := mul_nonneg hw h1
  have h3 := mul_nonneg (sub_nonneg.mpr hw') (pow_nonneg ht 3)
  linarith only [h2, h3]

variable {ι : Type*}

/-- The mass at all nonprincipal characters contributes at most one. -/
theorem nonprincipal (C : Finset ι) (w x : ι → ℝ) {s : ℝ} (hs : 0 < s)
    (hx : ∀ i ∈ C, 0 ≤ x i) (hw : ∀ i ∈ C, 0 ≤ w i ∧ w i ≤ 1)
    (hweight : ∑ i ∈ C, w i ≤ s) (hmoment : s^2 * ∑ i ∈ C, x i ^ 3 ≤ 1) :
    ∑ i ∈ C, w i * x i ≤ 1 := by
  have h := sum_le_sum (s := C) (fun i hi =>
    pointwise hs.le (hx i hi) (hw i hi).1 (hw i hi).2)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at h
  have h' := mul_le_mul_of_nonneg_left hmoment hs.le
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3*s by linarith)
  linarith only [h, hweight, h']

/-- The trace inequality and the short character moment yield half the full rank. -/
theorem half (C : Finset ι) (w x : ι → ℝ) {s m z : ℝ} (hs : 0 < s) (hz : 0 ≤ z)
    (hx : ∀ i ∈ C, 0 ≤ x i) (hw : ∀ i ∈ C, 0 ≤ w i ∧ w i ≤ 1)
    (hweight : ∑ i ∈ C, w i ≤ s) (hmoment : s^2 * ∑ i ∈ C, x i ^ 3 ≤ 1)
    (htrace : m ≤ z * (1 + ∑ i ∈ C, w i * x i)) :
    m ≤ 2*z := by
  have h := nonprincipal C w x hs hx hw hweight hmoment
  linarith only [htrace, mul_le_mul_of_nonneg_left h hz]

/-- The gain from one dyadic shell, before taking sixth roots. -/
theorem shell (q K u : ℝ) (hq : 0 ≤ q) (hk : 0 ≤ K) (hu : 1 ≤ u) :
    q * (u*K)^3 + (u*K)^6 ≤ u^6 * (q*K^3 + K^6) := by
  have h := pow_le_pow_right₀ hu (show 3 ≤ (6:ℕ) by decide)
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hq (pow_nonneg hk 3))]

#print axioms pointwise
#print axioms nonprincipal
#print axioms half
#print axioms shell

end ProximityGap.DyadicSpectralRank
