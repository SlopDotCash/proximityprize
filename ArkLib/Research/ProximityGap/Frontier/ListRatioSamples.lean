/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Two anchors sampled at all large split primes

The opposite ordering used to average products, the high-bias inequality
and a tangent bound for the cross terms between distinct levels.
The accompanying note supplies the character estimates and graph argument.
-/

set_option autoImplicit false
namespace ProximityGap.ListRatioSamples
open Finset

/-- For a list of site weights and the elementary symmetric sums
omitting each site, the difference products have opposite signs. -/
theorem opposite {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, (x i - x j) * (y i - y j) ≤ 0) :
    (s.card : ℝ) * ∑ i ∈ s, x i*y i ≤ (∑ i ∈ s, x i)*(∑ i ∈ s, y i) := by
  have e : ∑ i ∈ s, ∑ j ∈ s, (x i*y i+x j*y j) ≤
      ∑ i ∈ s, ∑ j ∈ s, (x i*y j+x j*y i) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    nlinarith [h i hi j hj]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum] at e
  linarith

/-- At the upper end of the bias interval only the sixth moment is needed.
The left endpoint corresponds to a mean chord of 1.61. -/
theorem large_bias (x : ℝ) (lo : 0.29605 ≤ x) (hi : x ≤ 1) :
    ((1+x)/2)^17 ≤ x^6 := by
  have convert_power (y : ℝ) (hy : 0 ≤ y) :
      (y ^ (6/17 : ℝ))^17 = y^6 := by
    rw [← Real.rpow_mul_natCast hy]
    norm_num
  have endpoint : (1+(0.29605 : ℝ))/2 ≤ (0.29605 : ℝ) ^ (6/17 : ℝ) := by
    by_contra! bad
    have p := pow_lt_pow_left₀ bad (by positivity) (show (17 : ℕ) ≠ 0 by decide)
    rw [convert_power _ (by norm_num)] at p
    norm_num at p
  let a : ℝ := (1-x)/(1-0.29605)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hi) (by norm_num)
  have hb : 0 ≤ 1-a := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1-0.29605)).mpr
    linarith
  have c := (Real.concaveOn_rpow (p := 6/17) (by norm_num) (by norm_num)).2
    (show (0.29605 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) ha hb (by ring)
  simp only [smul_eq_mul, Real.one_rpow] at c
  have mix : a * 0.29605 + (1-a)*1 = x := by unfold a; ring
  rw [mix] at c
  have le : (1+x)/2 ≤ x ^ (6/17 : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left endpoint ha]
  exact (pow_le_pow_left₀ (by linarith) le 17).trans_eq (convert_power _ (by linarith))

/-- Summing over all other levels only loses the largest individual
level and the total number of excluded antipodal pairs. -/
theorem cross_terms {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (h e : ι → ℝ) (x : ℝ) (hh : ∀ i ∈ s, 0 ≤ h i)
    (total : x - 110 ≤ ∑ i ∈ s, e i) (single : ∀ i ∈ s, e i ≤ 300) :
    (∑ i ∈ s, h i)*(x-410) ≤ ∑ i ∈ s, h i * ∑ j ∈ s.erase i, e j := by
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hh i hi)
  have := sum_erase_add _ e hi
  linarith [single i hi]

/-- A single tangent works also for messages with very few equal-level pairs. -/
theorem charge_tangent (x a r h cost : ℝ) (ha : 0 ≤ a)
    (hi : r ≤ 1501) (hp : 0 ≤ cost)
    (h₁ : a * (x - r) ≤ h) (h₂ : h * (x - 410) ≤ cost) :
    a*((1501-r)*(1501-410)+(2*1501-r-410)*(x-1501)) ≤ cost := by
  by_cases hx : 410 ≤ x
  · have e := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hx)
    nlinarith [mul_nonneg ha (sq_nonneg (x-1501))]
  · have neg : (1501-r)*(1501-410)+(2*1501-r-410)*(x-1501) ≤ 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*1501-r-410 by linarith)
        (show x-410 ≤ 0 by linarith)]
    exact (mul_nonpos_of_nonneg_of_nonpos ha neg).trans hp

/-- The average reciprocal charge leaves many changes of product
after allowing for the excess above the truncation threshold. -/
theorem ordinary (capped excess edges : ℝ)
    (h₁ : capped < 1501) (h₂ : excess < 64)
    (h₃ : 2086.5 < capped + excess + edges / 2) : 1043 < edges := by
  linarith

#print axioms opposite
#print axioms large_bias
#print axioms cross_terms
#print axioms charge_tangent
#print axioms ordinary

end ProximityGap.ListRatioSamples
