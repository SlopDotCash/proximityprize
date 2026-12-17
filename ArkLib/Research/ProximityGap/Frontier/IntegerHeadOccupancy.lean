/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Integer head occupancy and fractional site corrections

The integer occupation count supplies two adjacent-root quadratics. Their
convex combination improves the continuous variance test used to force a
negative curve into two rich heads. These are universal finite inequalities;
the surface geometry and full production allocation remain written proofs.
-/
set_option autoImplicit false
namespace ProximityGap.IntegerHeadOccupancy
open Finset

/-- An integer misses the open interval between two consecutive integers. -/
theorem adjacent_product_nonneg (w a : ℤ) :
    0 ≤ ((w : ℝ) - a) * ((w : ℝ) - a - 1) := by
  by_cases h : w ≤ a
  · have hc : (w : ℝ) ≤ a := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hc : (a : ℝ) + 1 ≤ w := by
      have : a + 1 ≤ w := by omega
      exact_mod_cast this
    exact mul_nonneg (by linarith) (by linarith)

/-- Sharp pointwise inequality, with equality at the adjacent integer pairs
`u,u+1` when `y=1`, and `v,v+1` when `y=0`. -/
theorem occupancy_pointwise (w u v : ℤ) (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ ((w : ℝ) - v) * ((w : ℝ) - v - 1)+
      ((v : ℝ) - u) * (2 * w - u - v - 1) * y := by
  have hu := adjacent_product_nonneg w u
  have hv := adjacent_product_nonneg w v
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hy1) hv) (mul_nonneg hy hu)
  nlinarith only [h]

/-- Sum the pointwise bound without replacing integer occupancy by a real
random variable. The weights may be arbitrary numbers in `[0,1]`. -/
theorem occupancy_sum {I : Type*} (S : Finset I) (w : I → ℤ) (y : I → ℝ)
    (u v : ℤ) (hy : ∀ x ∈ S, 0 ≤ y x) (hy1 : ∀ x ∈ S, y x ≤ 1) :
    ((v : ℝ) - u) * (u + v + 1) * (∑ x ∈ S, y x) ≤
      2 * ((v : ℝ) - u) * (∑ x ∈ S, (w x : ℝ) * y x)+
      (∑ x ∈ S, (w x : ℝ) * ((w x : ℝ) - 1))-
      2 * v * (∑ x ∈ S, (w x : ℝ)) + v * (v + 1) * (S.card : ℝ) := by
  have h := sum_nonneg (fun x hx => occupancy_pointwise (w x) u v (y x)
    (hy x hx) (hy1 x hx))
  have he : (∑ x ∈ S, (((w x : ℝ) - v) * ((w x : ℝ) - v - 1)+
      ((v : ℝ) - u) * (2 * w x - u - v - 1) * y x)) =
      2 * ((v : ℝ) - u) * (∑ x ∈ S, (w x : ℝ) * y x)+
      (∑ x ∈ S, (w x : ℝ) * ((w x : ℝ) - 1))-
      2 * v * (∑ x ∈ S, (w x : ℝ)) + v * (v + 1) * (S.card : ℝ)-
      ((v : ℝ) - u) * (u + v + 1) * (∑ x ∈ S, y x) := by
    calc
      _ = ∑ x ∈ S, (2 * ((v : ℝ) - u) * ((w x : ℝ) * y x)+
          (w x : ℝ) * ((w x : ℝ) - 1) - 2 * v * (w x : ℝ) + v * (v + 1)-
          ((v : ℝ) - u) * (u + v + 1) * y x) := by
        apply sum_congr rfl
        intro x hx
        ring
      _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum,
          sum_const, nsmul_eq_mul]; ring
  rw [he] at h
  linarith

/-- A certificate forces failure of the small weighted-head sum. In the
geometric application its contrapositive forces two rich heads to contain
the proposed negative curve. All geometric input is explicit here. -/
theorem occupancy_exclusion {I : Type*} (S : Finset I) (w : I → ℤ) (y : I → ℝ)
    (u v : ℤ) (r C d f : ℝ)
    (huv : u < v) (hf : 0 < f)
    (hdelta : 0 < (u : ℝ) + v + 1 - 2 * r * f)
    (hy : ∀ x ∈ S, 0 ≤ y x) (hy1 : ∀ x ∈ S, y x ≤ 1)
    (mean : (∑ x ∈ S, (w x : ℝ)) = r * C)
    (pairs : (∑ x ∈ S, (w x : ℝ) * ((w x : ℝ) - 1)) ≤ r * (r - 1) * d)
    (mass : d < f * (∑ x ∈ S, y x))
    (certificate : f * (r * (r - 1) * d - 2 * v * r * C + v * (v + 1) * (S.card : ℝ)) ≤
      ((v : ℝ) - u) * ((u : ℝ) + v + 1 - 2 * r * f) * d) :
    r * f * (∑ x ∈ S, y x) ≤ ∑ x ∈ S, (w x : ℝ) * y x := by
  have h := occupancy_sum S w y u v hy hy1
  rw [mean] at h
  have hvu : 0 < (v : ℝ) - u := by exact_mod_cast (sub_pos.mpr huv)
  have hd : 0 < ((v : ℝ) - u) * ((u : ℝ) + v + 1 - 2 * r * f) := mul_pos hvu hdelta
  have hm := mul_lt_mul_of_pos_left mass hd
  by_contra hn
  have hn' := lt_of_not_ge hn
  have hb := mul_lt_mul_of_pos_left hn' (show 0 < 2 * ((v : ℝ) - u) by positivity)
  have hs : ((v : ℝ) - u) * ((u : ℝ) + v + 1 - 2 * r * f) * (∑ x ∈ S, y x) <
      r * (r - 1) * d - 2 * v * r * C + v * (v + 1) * (S.card : ℝ) := by nlinarith [pairs]
  have hs' := mul_lt_mul_of_pos_left hs hf
  nlinarith only [hm, hs', certificate]

/-- Below the elementary head cutoff, each rich head contains any proposed
negative curve. Here `a` is its normalized degree and `s` its site mass. -/
theorem elementary_head_forcing (n C d f a s : ℝ)
    (hf : 0 < f) (hf1 : f < 1) (ha : d ≤ a) (negative : a < f * s)
    (cutoff : f * (n - C + d) < d) : n - C < s - a := by
  have h := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 - f by linarith)
  nlinarith

/-- Once two heads contain the curve, its covered-site mass and primitive
direction height give the nef test, also when the height lower bound is zero. -/
theorem covered_nef_test (m b W d f n L h hmin mass : ℝ)
    (hm : 1 ≤ m) (hb : 1 ≤ b) (hf : 0 ≤ f)
    (weight : b * d ≤ W) (height : hmin ≤ h) (covered : mass ≤ n - L)
    (certificate : (b - 1) * (f * (n - L) - d) ≤ (m - 1) * hmin) :
    f * (b - 1) * mass ≤ (m - 1) * h + (W - d) := by
  have hh := mul_le_mul_of_nonneg_left height (show 0 ≤ m - 1 by linarith)
  have hs := mul_le_mul_of_nonneg_left covered (mul_nonneg hf (sub_nonneg.mpr hb))
  nlinarith only [hh, hs, weight, certificate]

/-- At height zero the correction need not be discarded. -/
theorem zero_height_certificate (b f n L d : ℝ) (hb : 1 ≤ b)
    (cap : f * (n - L) ≤ d) : (b - 1) * (f * (n - L) - d) ≤ 0 := by
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) (sub_nonpos.mpr cap)

/-- Replacing integer occupancy by real occupancy invalidates the inequality. -/
theorem noninteger_failure :
    ((1 / 2 : ℝ) - 2) * ((1 / 2 : ℝ) - 2 - 1) + 2 * (2 * (1 / 2 : ℝ) - 2 - 1) = -1 / 4 := by
  norm_num

/-- At the new production core size, five rich heads permit correction
`179/500` by the integer certificate. The continuous variance test fails. -/
theorem five_head_strict_gain :
    let n : ℚ := 1073741824
    let d : ℚ := 268435455
    let C : ℚ := 537711823
    let f : ℚ := 179 / 500
    2 * (5 - 8 * f) * d ≥ f * (12 * d - 24 * C + 12 * n) ∧
    d * 16 * (C - f * n) ^ 2 < (f * n - d) * (n * (4 * C + 12 * d) - (4 * C) ^ 2) := by
  norm_num

/-- The four-atom extremizer uses only rational masses. Its first two
moments, selected mass and weighted sum exactly meet the sharp boundary. -/
theorem sharp_four_atom_moments :
    let a : ℚ := 2127301776 / 5
    let b : ℚ := 1620703662 / 5
    let c : ℚ := 1097287368 / 5
    let d : ℚ := 523416314 / 5
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    a + b + c + d = 1073741824 ∧
    a + 2 * b + 3 * c + 4 * d = 4 * 537711823 ∧
    2 * b + 6 * c + 12 * d = 12 * 268435455 ∧
    a + 2 * b = 4 * 268435455 ∧
    (447392425 / 1249335146 : ℚ) * (a + b) = 268435455 := by
  norm_num

#print axioms adjacent_product_nonneg
#print axioms occupancy_pointwise
#print axioms occupancy_sum
#print axioms occupancy_exclusion
#print axioms elementary_head_forcing
#print axioms covered_nef_test
#print axioms zero_height_certificate
#print axioms noninteger_failure
#print axioms five_head_strict_gain
#print axioms sharp_four_atom_moments
end ProximityGap.IntegerHeadOccupancy
