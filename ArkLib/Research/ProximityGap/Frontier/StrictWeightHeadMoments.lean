/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Height-sensitive head moments and strict weight intervals

Local universal ingredients for the written quarter-rate allocation. No
operational MCA bound is asserted here. The surface geometry and the finite
allocation are separate from these polynomial and finite-sum inequalities.
-/
set_option autoImplicit false
namespace ProximityGap.StrictWeightHeadMoments
open Finset Polynomial

/-- A nonzero scalar difference loses the degree of its nonzero direction
component. This is the source of the improved head-intersection bound. -/
theorem scalar_degree_budget {F : Type*} [Field F] (s a : F[X]) (d h : ℕ)
    (hs : s ≠ 0) (ha : a ≠ 0) (degree : (s * a).natDegree ≤ d)
    (height : h ≤ a.natDegree) : s.natDegree + h ≤ d := by
  rw [natDegree_mul hs ha] at degree
  omega

/-- Distinct sites on which the scalar difference vanishes consume at most
`d-h` roots, without a coefficient-height hypothesis. -/
theorem scalar_collision_budget {F : Type*} [Field F] (s a : F[X])
    (Z : Finset F) (d h : ℕ) (hs : s ≠ 0) (ha : a ≠ 0)
    (degree : (s * a).natDegree ≤ d) (height : h ≤ a.natDegree)
    (zeros : ∀ x ∈ Z, s.eval x = 0) : Z.card + h ≤ d := by
  have hc : Z.card ≤ s.natDegree := by
    by_contra hn
    exact hs (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' s Z zeros
      (lt_of_not_ge hn))
  have hd := scalar_degree_budget s a d h hs ha degree height
  omega

/-- Any quadratic majorant of a local row cost can use an independently
bounded second factorial moment. Its coefficient need only be nonnegative. -/
theorem quadratic_row_bound {I : Type*} (S : Finset I) (w F : I → ℝ)
    (a b c mean pairs : ℝ) (hc : 0 ≤ c)
    (majorant : ∀ x ∈ S, F x ≤ a + b * w x + c * (w x * (w x - 1)))
    (first : (∑ x ∈ S, w x) = mean)
    (second : (∑ x ∈ S, w x * (w x - 1)) ≤ pairs) :
    (∑ x ∈ S, F x) ≤ (S.card : ℝ) * a + b * mean + c * pairs := by
  have hs := sum_le_sum majorant
  have hm := mul_le_mul_of_nonneg_left second hc
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hs
  rw [first] at hs
  linarith

/-- The mass lower bound and pair-moment upper bound are different inputs.
In particular the pair bound may use `d-h` while the mass still uses `d`. -/
theorem refined_occupancy_exclusion (s weighted r d f u v A : ℝ)
    (huv : u < v) (hf : 0 < f) (hd : 0 < u + v + 1 - 2 * r * f)
    (moment : (v - u) * (u + v + 1) * s ≤ 2 * (v - u) * weighted + A)
    (mass : d < f * s)
    (certificate : f * A ≤ (v - u) * (u + v + 1 - 2 * r * f) * d) : r * f * s ≤ weighted := by
  have hpos : 0 < (v - u) * (u + v + 1 - 2 * r * f) := mul_pos (sub_pos.mpr huv) hd
  have hm := mul_lt_mul_of_pos_left mass hpos
  by_contra hn
  have hw := mul_lt_mul_of_pos_left (lt_of_not_ge hn)
    (show 0 < 2 * (v - u) by positivity)
  have hs : (v - u) * (u + v + 1 - 2 * r * f) * s < A := by nlinarith
  have hf' := mul_lt_mul_of_pos_left hs hf
  nlinarith only [hm, hf', certificate]

/-- Retaining a weight lower bound gives the full covered-site nef test. -/
theorem strict_weight_nef (m b W Wmin d f n L h hmin mass : ℝ)
    (hm : 1 ≤ m) (hb : 1 ≤ b) (hf : 0 ≤ f)
    (weight : Wmin ≤ W) (height : hmin ≤ h) (covered : mass ≤ n - L)
    (certificate : f * (b - 1) * (n - L) ≤ (m - 1) * hmin + (Wmin - d)) :
    f * (b - 1) * mass ≤ (m - 1) * h + (W - d) := by
  have hh := mul_le_mul_of_nonneg_left height (show 0 ≤ m - 1 by linarith)
  have hs := mul_le_mul_of_nonneg_left covered (mul_nonneg hf (sub_nonneg.mpr hb))
  nlinarith only [hh, hs, weight, certificate]

/-- Integer strictness supplies the extra unit at a proper-resultant cutoff. -/
theorem strict_integer_weight (W cutoff : ℤ) (h : cutoff < W) : cutoff + 1 ≤ W := by
  omega

/-- An affine lower envelope may be maximized on smaller closed intervals;
this endpoint bound retains correlation between its two coefficients. -/
theorem affine_interval_bound (a b lo hi x cap : ℝ) (hl : lo ≤ x) (hh : x ≤ hi)
    (left : a * lo + b ≤ cap) (right : a * hi + b ≤ cap) : a * x + b ≤ cap := by
  by_cases ha : 0 ≤ a
  · have := mul_le_mul_of_nonneg_left hh ha
    linarith
  · have := mul_le_mul_of_nonpos_left hl (le_of_not_ge ha)
    linarith

/-- Exact affine surplus inversion, with strict positivity at the chosen
integer plane degree. The verifier checks this after proposing a board. -/
theorem affine_surplus (s base step : ℝ) (hstep : 0 < step)
    (certificate : -base / step < s) : 0 < base + step * s := by
  have hs : -base < s * step := (div_lt_iff₀ hstep).mp certificate
  nlinarith

/-- Integer occupancy constrains the number of covered sites at the actual
primitive height. Thus a positive height lower bound also tightens the
uncovered-site upper bound; it must not be replaced by the height-zero cap. -/
theorem covered_head_height_bound {I : Type*} (S : Finset I) (w : I → ℕ)
    (j C d h : ℝ) (a : ℕ)
    (mean : (∑ x ∈ S, (w x : ℝ)) = j * C)
    (pairs : (∑ x ∈ S, (w x : ℝ) * ((w x : ℝ) - 1)) ≤ j * (j - 1) * (d - h)) :
    2 * (a : ℝ) * j * C - j * (j - 1) * (d - h) ≤ (a : ℝ) * (a + 1) * (S.card : ℝ) := by
  have pointwise : ∀ x ∈ S, 0 ≤ ((w x : ℝ) - a) * ((w x : ℝ) - a - 1) := by
    intro x hx
    by_cases ha : w x ≤ a
    · have hc : (w x : ℝ) ≤ a := by exact_mod_cast ha
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hc : (a : ℝ) + 1 ≤ w x := by
        have hn : a + 1 ≤ w x := by omega
        exact_mod_cast hn
      exact mul_nonneg (by linarith) (by linarith)
  have hs := sum_nonneg pointwise
  have identity : (∑ x ∈ S, ((w x : ℝ) - a) * ((w x : ℝ) - a - 1)) =
      (∑ x ∈ S, (w x : ℝ) * ((w x : ℝ) - 1))-
      2 * (a : ℝ) * (∑ x ∈ S, (w x : ℝ)) + (S.card : ℝ) * a * (a + 1) := by
    calc
      _ = ∑ x ∈ S, ((w x : ℝ) * ((w x : ℝ) - 1) - 2 * (a : ℝ) * (w x : ℝ) + a * (a + 1)) := by
        apply sum_congr rfl
        intro x hx
        ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        ring
  rw [identity, mean] at hs
  nlinarith only [hs, pairs]

set_option format.width 240
#print axioms scalar_degree_budget
#print axioms scalar_collision_budget
#print axioms quadratic_row_bound
#print axioms refined_occupancy_exclusion
#print axioms strict_weight_nef
#print axioms strict_integer_weight
#print axioms affine_interval_bound
#print axioms affine_surplus
#print axioms covered_head_height_bound
end ProximityGap.StrictWeightHeadMoments
