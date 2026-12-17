/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Common misses of an independent set of columns

The missing fractions of individual sites can differ. The lower
bound for survival is a product of positive parts of affine functions.
A supporting line for this product permits averaging only after the
last independent column has been selected.
-/

set_option autoImplicit false

namespace ProximityGap.ListLocatorRank
open Finset

/-- Unnormalised lower bound, with one threshold per choice. -/
def survival (w : List ℝ) (x : ℝ) : ℝ :=
  (w.map fun a => max 0 (x-a)).prod

theorem nonneg (w : List ℝ) (x : ℝ) : 0 ≤ survival w x := by
  induction w with
  | nil => simp [survival]
  | cons a w ih =>
    change 0 ≤ max 0 (x-a) * survival w x
    exact mul_nonneg (le_max_left _ _) ih

theorem increasing (w : List ℝ) : Monotone (survival w) := by
  induction w with
  | nil => intro x y _; simp [survival]
  | cons a w ih =>
    intro x y h
    change max 0 (x-a) * survival w x ≤ max 0 (y-a) * survival w y
    exact mul_le_mul (max_le_max le_rfl (sub_le_sub_right h _)) (ih h)
      (nonneg w x) (le_max_left _ _)

/-- Global lower support at any prescribed mean, including a kink. -/
theorem supporting (w : List ℝ) (z : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x, survival w z + b * (x-z) ≤ survival w x := by
  induction w with
  | nil => exact ⟨0, le_rfl, by intro x; simp [survival]⟩
  | cons a w ih =>
    by_cases h : z ≤ a
    · refine ⟨0, le_rfl, fun x => ?_⟩
      change max 0 (z-a) * survival w z + 0 * (x-z) ≤ survival (a :: w) x
      rw [max_eq_left (sub_nonpos.mpr h), zero_mul, zero_mul, add_zero]
      exact nonneg _ _
    obtain ⟨b,hb,hs⟩ := ih
    have hp := sub_nonneg.mpr (le_of_not_ge h)
    refine ⟨(z-a)*b + survival w z, add_nonneg (mul_nonneg hp hb) (nonneg _ _), ?_⟩
    intro x
    have cross : 0 ≤ (x-z)*(survival w x - survival w z) := by
      rcases le_total x z with h'|h'
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h')
          (sub_nonpos.mpr (increasing w h'))
      · exact mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr (increasing w h'))
    change max 0 (z-a) * survival w z + ((z-a)*b + survival w z) * (x-z) ≤
      max 0 (x-a) * survival w x
    rw [max_eq_right hp]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) (x-a)) (nonneg w x))
    linarith only [cross, mul_le_mul_of_nonneg_left (hs x) hp]

/-- Sitewise survival can be replaced by survival at the mean. -/
theorem average {ι : Type*} (s : Finset ι) (x : ι → ℝ) (w : List ℝ) (z : ℝ)
    (h : s.card * z ≤ ∑ i ∈ s, x i) :
    s.card * survival w z ≤ ∑ i ∈ s, survival w (x i) := by
  obtain ⟨b,hb,hs⟩ := supporting w z
  have hm : 0 ≤ ∑ i ∈ s, (x i - z) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    exact sub_nonneg.mpr h
  calc
    _ ≤ s.card * survival w z + b * ∑ i ∈ s, (x i - z) :=
      le_add_of_nonneg_right (mul_nonneg hb hm)
    _ = ∑ i ∈ s, (survival w z + b * (x i - z)) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
    _ ≤ _ := sum_le_sum fun i _ => hs _

/-- The telescoping estimate after the sitewise average. -/
theorem factor (v a b δ : ℝ) (hv : a < v) (hδ : a ≤ δ * b) :
    δ * ((v-b)/(v-a)) ≤ (δ*v-a)/(v-a) := by
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hv.le)

/-- Final incidence bound under differential closure. -/
theorem closed (v u t l c s d : ℝ) (hl : l < t)
    (excess : u - t ≤ c * s * d)
    (hits : v * (t - l) ≤ u - l + c * s * (t - d - l)) :
    v ≤ 1+c*s := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hl)
  linarith only [excess, hits]

#print axioms nonneg
#print axioms increasing
#print axioms supporting
#print axioms average
#print axioms factor
#print axioms closed

end ProximityGap.ListLocatorRank
