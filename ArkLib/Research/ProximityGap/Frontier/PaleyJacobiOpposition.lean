/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Opposing masses and the two-anchor comparison for Jacobi blocks

Use the mixed Jacobi contributions for b. The energy estimate and
the complete cubic character bound are separate arithmetic inputs.
The two-anchor comparison uses the real numerator 2x(x-h) with x
the real part of the Jacobi sum and h equal to one or two.
-/

set_option autoImplicit false
open Finset
namespace ProximityGap.PaleyJacobiOpposition

variable {I J : Type*}

/-- The two-anchor model has at most h²/2 negative mass per ordinary
frequency in numerator units, even after arbitrary regrouping. -/
theorem coherent (s : Finset I) (T : I → Finset J) (x : J → ℝ) (h : ℝ) :
    (∑ i ∈ s, |∑ j ∈ T i, 2 * x j * (x j - h)|) ≤
      (∑ i ∈ s, ∑ j ∈ T i, 2 * x j * (x j - h)) +
      ∑ i ∈ s, ((T i).card : ℝ) * h ^ 2 := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => abs_le.mpr ⟨?_, ?_⟩
  · have ht := sum_nonneg (s := T i) (fun j _ =>
      show 0 ≤ 2 * (2 * x j * (x j - h)) + h ^ 2 by
        nlinarith [sq_nonneg (2 * x j - h)])
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at ht
    linarith
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg h))

/-- The signed square expansion for a weighted law. The kernel on the
right is the one estimated by a complete cubic character sum. -/
theorem signedSquare (s : Finset I) (T : Finset J) (w : J → ℂ)
    (c : I → ℂ) (f : I → J → ℂ) :
    (∑ i ∈ s, (c i * ∑ j ∈ T, w j * f i j) ^ 2) =
      ∑ j ∈ T, ∑ k ∈ T, w j * w k * ∑ i ∈ s, c i ^ 2 * f i j * f i k := by
  simp only [sq, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  exact sum_congr rfl fun i _ => by ring

/-- Each of the two parts of the real mass is large whenever the
energy of a capped complex sequence dominates its signed square
and its net real sum. -/
theorem opposing (s : Finset I) (w : I → ℝ) (b : I → ℂ) (B E R K : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hB : 0 ≤ B) (hb : ∀ i ∈ s, ‖b i‖ ≤ B)
    (he : E ≤ ∑ i ∈ s, w i * ‖b i‖ ^ 2)
    (hr : -R ≤ ∑ i ∈ s, w i * (b i ^ 2).re)
    (hk : |∑ i ∈ s, w i * (b i).re| ≤ K) :
    E - R - 2 * B * K ≤ 4 * B * ∑ i ∈ s, w i * max (b i).re 0 ∧
    E - R - 2 * B * K ≤ 4 * B * ∑ i ∈ s, w i * max (-(b i).re) 0 := by
  have hp (i : I) (hi : i ∈ s) :
      ‖b i‖ ^ 2 + (b i ^ 2).re ≤ 2 * B * |(b i).re| := by
    have hx := (Complex.abs_re_le_norm (b i)).trans (hb i hi)
    have ha := mul_le_mul_of_nonneg_right hx (abs_nonneg (b i).re)
    rw [← sq, sq_abs] at ha
    rw [Complex.sq_norm, Complex.normSq_apply, sq (b i), Complex.mul_re]
    nlinarith
  have ht (i : I) (hi : i ∈ s) :
      w i * ‖b i‖ ^ 2 + w i * (b i ^ 2).re ≤ 2 * B * (w i * |(b i).re|) := by
    rw [← mul_add, mul_left_comm (2 * B) (w i)]
    exact mul_le_mul_of_nonneg_left (hp i hi) (hw i hi)
  have hs := sum_le_sum ht
  rw [sum_add_distrib, ← mul_sum] at hs
  have ha : (∑ i ∈ s, w i * |(b i).re|) =
      2 * (∑ i ∈ s, w i * max (b i).re 0) - ∑ i ∈ s, w i * (b i).re := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total 0 (b i).re with h | h
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
    · rw [abs_of_nonpos h, max_eq_right h]
      ring
  have hn : (∑ i ∈ s, w i * |(b i).re|) =
      2 * (∑ i ∈ s, w i * max (-(b i).re) 0) + ∑ i ∈ s, w i * (b i).re := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total 0 (b i).re with h | h
    · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]
      ring
    · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]
      ring
  constructor
  · rw [ha] at hs
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hk).1 hB]
  · rw [hn] at hs
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hk).2 hB]

#print axioms coherent
#print axioms signedSquare
#print axioms opposing
end ProximityGap.PaleyJacobiOpposition
