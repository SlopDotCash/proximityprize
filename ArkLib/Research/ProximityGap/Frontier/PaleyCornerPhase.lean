/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Weighted phase alignment for a Paley corner

The four unit phases are divided by the directions of their individual means.
Use the conjugated phases in the two off-diagonal positions. The conclusion
bounds the real projection of the resulting product in this chosen direction.
-/
set_option autoImplicit false
open Finset
namespace ProximityGap.PaleyCornerPhase

theorem two (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    2 * a.re + 2 * b.re - 3 ≤ (a * b).re := by
  have h1 := Complex.sq_norm_sub_sq_re a
  have h2 := Complex.sq_norm_sub_sq_re b
  rw [ha] at h1
  rw [hb] at h2
  rw [Complex.mul_re]
  nlinarith [sq_nonneg (2 - a.re - b.re), sq_nonneg (a.im - b.im)]

theorem four (a b c d : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    4 * a.re + 4 * b.re + 4 * c.re + 4 * d.re - 15 ≤ ((a * b) * (c * d)).re := by
  have hab : ‖a * b‖ = 1 := by rw [Complex.norm_mul, ha, hb, one_mul]
  have hcd : ‖c * d‖ = 1 := by rw [Complex.norm_mul, hc, hd, one_mul]
  linarith [two a b ha hb, two c d hc hd, two (a * b) (c * d) hab hcd]

variable {ι : Type*}

theorem weighted (s : Finset ι) (w : ι → ℝ) (a b c d : ι → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (ha : ∀ i ∈ s, ‖a i‖ = 1) (hb : ∀ i ∈ s, ‖b i‖ = 1)
    (hc : ∀ i ∈ s, ‖c i‖ = 1) (hd : ∀ i ∈ s, ‖d i‖ = 1)
    (h1 : 94 ≤ 100 * ∑ i ∈ s, w i * (a i).re)
    (h2 : 94 ≤ 100 * ∑ i ∈ s, w i * (b i).re)
    (h3 : 94 ≤ 100 * ∑ i ∈ s, w i * (c i).re)
    (h4 : 94 ≤ 100 * ∑ i ∈ s, w i * (d i).re) :
    4 ≤ 100 * ∑ i ∈ s, w i * ((a i * b i) * (c i * d i)).re := by
  have hp (i : ι) (hi : i ∈ s) :
      4 * (w i * (a i).re) + 4 * (w i * (b i).re) +
        4 * (w i * (c i).re) + 4 * (w i * (d i).re) - 15 * w i ≤
      w i * ((a i * b i) * (c i * d i)).re := by
    have h := mul_le_mul_of_nonneg_left
      (four (a i) (b i) (c i) (d i) (ha i hi) (hb i hi) (hc i hi) (hd i hi)) (hw i hi)
    linarith
  have hsum := sum_le_sum hp
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hs] at hsum
  linarith

#print axioms weighted
end ProximityGap.PaleyCornerPhase
