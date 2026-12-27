/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# At most 17 successful parameters on any Cauchy line (`quarter-cauchy-lines.md`)

Standalone Mathlib-only formalization of the arithmetic-genus blowup, `h = 3` translated
quadratic independence, combined fiber inequality, `18`-parameter contradiction (`3 ∤ e`), and
`12`-parameter contradiction (`3 ∣ e`) in `docs/research/proximity-gap/quarter-cauchy-lines.md`:

1. **`cauchy_lines_genus_after_blowup`:** `(a - 1) * (2 * a - 1) - a * (a - 1) = (a - 1)^2`
   for all `a : ℤ`.
2. **`translated_quadratics_independent`:** over any field `K` with `(2 : K) ≠ 0`, for pairwise
   distinct `c₁, c₂, c₃ : K`, `α (Y - c₃)^2 + β (Y - c₂)^2 + γ (Y - c₁)^2 = 0` for all `Y`
   implies `α = β = γ = 0` (excluding `h = 3`).
3. **`cauchy_lines_combined_bound`:** summing `2 * R_f + C_f ≥ 2 * h / 3` against `R_f ≥ 0`
   together with `∑ R_f (R_f - 1) ≤ 2 * (a - 1)^2` and `∑ R_f C_f ≤ 2 * a * (2 * h - 2 - 2 * a)`
   yields `(2 * h / 3 - 2) * ∑ R_f ≤ 4 * a * h - 12 * a + 4`.
4. **`cauchy_lines_at_most_17`:** for `h ≥ 6` and `2 * a > h`,
   `18 * (2 * h / 3 - 2) * (a - h / 3 + 1) - (4 * a * h - 12 * a + 4) =`
   `4 * (h - 3) * (2 * a - h + 3) - 4 > 0`, ruling out `18` parameters (`3 ∤ e`).
5. **`cauchy_lines_three_div_e_le_11`:** for `0 < a`, `h < 2 * a`, `M' = a - h / 3 + 1 / 3`,
   and `(L : ℝ) * M' ≤ 4 * a`, we have `L ≤ 11` (`< 12`, ruling out `12` parameters when `3 ∣ e`).

Note: Standalone algebraic and counting theorems only. They do not formalize Lüroth descent,
the branch-multiplicity genus accounting on `P^1 × P^1`, the zero-count inequality
`∑ R C ≤ 2 a (2 h - 2 - 2 a)`, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.QuarterCauchyLines

open Finset
open scoped BigOperators

/-- Arithmetic genus remaining after the two blowups at `(∞, ∞)`. -/
theorem cauchy_lines_genus_after_blowup (a : ℤ) :
    (a - 1) * (2 * a - 1) - a * (a - 1) = (a - 1) ^ 2 := by
  ring

/-- Excluding `h = 3`: for pairwise distinct `c₁, c₂, c₃` in a field of char `≠ 2`,
`(Y - c₃)^2`, `(Y - c₂)^2`, `(Y - c₁)^2` are linearly independent. -/
theorem translated_quadratics_independent {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (c1 c2 c3 α β γ : K)
    (h12 : c1 ≠ c2) (h23 : c2 ≠ c3) (h13 : c1 ≠ c3)
    (hrel : ∀ Y : K, α * (Y - c3) ^ 2 + β * (Y - c2) ^ 2 + γ * (Y - c1) ^ 2 = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  have e0 := hrel 0
  have e1 := hrel 1
  have em1 := hrel (-1)
  have hs0 : α + β + γ = 0 := by
    have : 2 * (α + β + γ) = 0 := by linear_combination e1 + em1 - 2 * e0
    exact (mul_eq_zero.mp this).resolve_left h2
  have hs1 : α * c3 + β * c2 + γ * c1 = 0 := by
    have : -4 * (α * c3 + β * c2 + γ * c1) = 0 := by linear_combination e1 - em1
    have h4 : (-4 : K) ≠ 0 := by
      have : (-4 : K) = -(2 * 2) := by norm_num
      rw [this]; exact neg_ne_zero.mpr (mul_ne_zero h2 h2)
    exact (mul_eq_zero.mp this).resolve_left h4
  have hs2 : α * c3 ^ 2 + β * c2 ^ 2 + γ * c1 ^ 2 = 0 := by linear_combination e0
  have hv_ab : α * (c3 - c1) + β * (c2 - c1) = 0 := by linear_combination hs1 - c1 * hs0
  have hv_ab2 : α * (c3 - c1) * c3 + β * (c2 - c1) * c2 = 0 := by
    linear_combination hs2 - c1 * hs1
  have hα_prod : α * (c3 - c1) * (c3 - c2) = 0 := by linear_combination hv_ab2 - c2 * hv_ab
  have hα : α = 0 := by
    have h31 : c3 - c1 ≠ 0 := sub_ne_zero.mpr h13.symm
    have h32 : c3 - c2 ≠ 0 := sub_ne_zero.mpr h23.symm
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hα_prod).resolve_right h32)).resolve_right h31
  have hβ_prod : β * (c2 - c1) = 0 := by rw [hα, zero_mul, zero_add] at hv_ab; exact hv_ab
  have hβ : β = 0 := (mul_eq_zero.mp hβ_prod).resolve_right (sub_ne_zero.mpr h12.symm)
  have hγ : γ = 0 := by rw [hα, hβ, zero_add, zero_add] at hs0; exact hs0
  exact ⟨hα, hβ, hγ⟩

/-- Combining the genus bound and the `D`-weighted zero count. -/
theorem cauchy_lines_combined_bound {ι : Type*}
    (F : Finset ι) (R C : ι → ℝ) (h a : ℝ)
    (hR_nn : ∀ f ∈ F, 0 ≤ R f)
    (hfib : ∀ f ∈ F, 2 * h / 3 ≤ 2 * R f + C f)
    (hgen : ∑ f ∈ F, R f * (R f - 1) ≤ 2 * (a - 1) ^ 2)
    (hRC : ∑ f ∈ F, R f * C f ≤ 2 * a * (2 * h - 2 - 2 * a)) :
    (2 * h / 3 - 2) * ∑ f ∈ F, R f ≤ 2 * (∑ f ∈ F, R f * (R f - 1)) + ∑ f ∈ F, R f * C f ∧
    (2 * h / 3 - 2) * ∑ f ∈ F, R f ≤ 4 * a * h - 12 * a + 4 := by
  have hpt : ∀ f ∈ F, (2 * h / 3 - 2) * R f ≤ 2 * (R f * (R f - 1)) + R f * C f := by
    intro f hf
    have h1 := mul_le_mul_of_nonneg_right (hfib f hf) (hR_nn f hf)
    linarith
  have hsum : (2 * h / 3 - 2) * ∑ f ∈ F, R f ≤
      2 * (∑ f ∈ F, R f * (R f - 1)) + ∑ f ∈ F, R f * C f := by
    have := sum_le_sum hpt
    rw [← mul_sum, sum_add_distrib, ← mul_sum] at this
    exact this
  refine ⟨hsum, ?_⟩
  have hrhs : 2 * (2 * (a - 1) ^ 2) + 2 * a * (2 * h - 2 - 2 * a) = 4 * a * h - 12 * a + 4 := by
    ring
  linarith

/-- Eighteen-parameter contradiction in the `3 ∤ e` case (`h ≥ 6`, `h < 2 * a`). -/
theorem cauchy_lines_at_most_17 (h a sumR : ℝ)
    (hh6 : 6 ≤ h) (ha_gt : h < 2 * a)
    (hR18 : 18 * (a - h / 3 + 1) ≤ sumR)
    (hbound : (2 * h / 3 - 2) * sumR ≤ 4 * a * h - 12 * a + 4) :
    False := by
  have hgap : 18 * (2 * h / 3 - 2) * (a - h / 3 + 1) - (4 * a * h - 12 * a + 4) =
      4 * (h - 3) * (2 * a - h + 3) - 4 := by ring
  have hmul : 18 * (2 * h / 3 - 2) * (a - h / 3 + 1) ≤ (2 * h / 3 - 2) * sumR := by
    have hcoef : 0 ≤ 2 * h / 3 - 2 := by linarith
    nlinarith
  have hpos : 0 < 4 * (h - 3) * (2 * a - h + 3) - 4 := by nlinarith
  linarith

/-- Eleven-parameter bound in the `3 ∣ e` case (`M' = a - h / 3 + 1 / 3 > a / 3`). -/
theorem cauchy_lines_three_div_e_le_11 (L : ℕ) (h a : ℝ)
    (ha_pos : 0 < a) (ha_gt : h < 2 * a)
    (hL : (L : ℝ) * (a - h / 3 + 1 / 3) ≤ 4 * a) :
    L ≤ 11 := by
  have hM_gt : a / 3 < a - h / 3 + 1 / 3 := by linarith
  by_contra hge
  have hL12 : (12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 12 ≤ L by omega)
  have h1 : 12 * (a / 3) < (L : ℝ) * (a - h / 3 + 1 / 3) := by nlinarith
  linarith

end ProximityGap.QuarterCauchyLines
