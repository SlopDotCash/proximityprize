/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A signed logarithmic bound for the locator problem

An exact collision has no finite log distance. A polynomial majorant
lets us include those pairs and pay a known price to remove them.
This file proves the analytic kernel estimates and the cancellation
in the sampling argument. The cyclotomic reduction, the moment bounds
and the multiplicities of exact collisions are separate inputs.
-/

set_option autoImplicit false
namespace ProximityGap.ListUniformAnchor
open Finset

/-- The minimum of two nonnegative entries is a positive semidefinite
kernel. Remove a row of least weight and subtract its weight everywhere. -/
theorem min_kernel {ι : Type*} (S : Finset ι) (a w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, a i * a j * min (w i) (w j) := by
  classical
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨k, hk, low⟩ := S.exists_min_image w h
    let d (i : ι) := w i - w k
    have hd (i : ι) (hi : i ∈ S) : 0 ≤ d i := sub_nonneg.mpr (low i hi)
    let g (i j : ι) := a i * a j * min (d i) (d j)
    have small : 0 ≤ ∑ i ∈ S.erase k, ∑ j ∈ S.erase k, g i j :=
      ih _ (erase_ssubset hk) d (fun i hi => hd i (mem_of_mem_erase hi))
    have dk : d k = 0 := sub_self _
    have restore : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, g i j := by
      have row : (∑ j ∈ S, g k j) = 0 := by
        refine sum_eq_zero fun j hj => ?_
        simp [g, dk, min_eq_left (hd j hj)]
      rw [← sum_erase_add _ _ hk, row, add_zero]
      have eq : (∑ i ∈ S.erase k, ∑ j ∈ S, g i j) =
          ∑ i ∈ S.erase k, ∑ j ∈ S.erase k, g i j := by
        refine sum_congr rfl fun i hi => ?_
        rw [← sum_erase_add S (g i) hk]
        simp [g, dk, min_eq_right (hd i (mem_of_mem_erase hi))]
      exact eq.symm ▸ small
    have dec (i j : ι) :
        a i * a j * min (w i) (w j) = g i j + a i * a j * w k := by
      dsimp [g, d]
      rcases le_total (w i) (w j) with hij | hij
      · rw [min_eq_left hij, min_eq_left (by simpa using hij : _ - w k ≤ _ - w k)]
        ring
      · rw [min_eq_right hij, min_eq_right (by simpa using hij : _ - w k ≤ _ - w k)]
        ring
    simp only [dec, sum_add_distrib, ← sum_mul, ← mul_sum]
    exact add_nonneg restore (mul_nonneg (mul_self_nonneg _) (hw k hk))

/-- A signed ratio of two lengths, written with the smaller squared
length in the numerator. -/
noncomputable def ratio {ι : Type*} (u s : ι → ℝ) (i j : ι) : ℝ :=
  (s i / u i) * (s j / u j) * min (u i ^ 2) (u j ^ 2)

/-- Every integral power has nonnegative total, including the odd powers. -/
theorem power_sum {ι : Type*} (S : Finset ι) (u s : ι → ℝ) (k : ℕ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, ratio u s i j ^ k := by
  have h := min_kernel S (fun i => (s i / u i)^k) (fun i => (u i ^ 2)^k)
    (fun _ _ => by positivity)
  have mn (i j : ι) : min (u i ^ 2) (u j ^ 2) ^ k = min ((u i ^ 2)^k) ((u j ^ 2)^k) := by
    rcases le_total (u i ^ 2) (u j ^ 2) with hij | hij
    · rw [min_eq_left hij, min_eq_left (pow_le_pow_left₀ (sq_nonneg _) hij _)]
    · rw [min_eq_right hij, min_eq_right (pow_le_pow_left₀ (sq_nonneg _) hij _)]
  simpa only [ratio, mul_pow, mn] using h

/-- The nonconstant part of the polynomial subtracted from the upper bound. -/
noncomputable def loss (x : ℝ) : ℝ :=
  31/32*x + 13/32*x^2 + 1/6*x^3 + 3/64*x^4 + 1/160*x^5

theorem diagonal_cost : loss 1 = 1531/960 := by norm_num [loss]

theorem log_majorant (x : ℝ) (lo : -1 ≤ x) (hi : x < 1) :
    Real.log (1-x) ≤ Real.log 2 - 661/960 - loss x := by
  let y := (1+x)/2
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hy' : y < 1 := by dsimp [y]; linarith
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := y) (by rwa [abs_of_nonneg hy])
  have hh := h.summable.sum_le_tsum (range 5) (fun i _ => by positivity)
  rw [h.tsum_eq] at hh
  norm_num [sum_range_succ] at hh
  rw [show 1-x = 2*(1-y) by dsimp [y]; ring,
    Real.log_mul (by norm_num) (by linarith : 1-y ≠ 0)]
  have eq : 661/960 + loss x = y + y^2/2 + y^3/3 + y^4/4 + y^5/5 := by
    dsimp [loss, y]
    ring
  linarith

/-- Apply the polynomial to every ordered pair before removing coincidences. -/
theorem loss_sum {ι : Type*} (S : Finset ι) (u s : ι → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, loss (ratio u s i j) := by
  simp only [loss, sum_add_distrib, ← mul_sum]
  have h1 := power_sum S u s 1
  simp only [pow_one] at h1
  linarith only [h1, power_sum S u s 2, power_sum S u s 3, power_sum S u s 4,
    power_sum S u s 5]

/-- Shrinking the estimator cancels the square of the unknown population
mean. Here d² is the sampling variance factor, and n is the population. -/
theorem shrink (n c d second meanSq : ℝ) (h : c + d ≠ 0) :
    (1 - c/(c+d))^2 * n^2 * meanSq +
      (n/(c+d))^2 * d^2 * (second - meanSq) =
      (n*d/(c+d))^2 * second := by
  field_simp
  ring

#print axioms min_kernel
#print axioms power_sum
#print axioms diagonal_cost
#print axioms log_majorant
#print axioms loss_sum
#print axioms shrink
end ProximityGap.ListUniformAnchor
