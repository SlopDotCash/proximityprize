/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Exclusion of three full seven-point fibers on every complex dyadic grid
(`dyadic-seven-fiber-descent.md`)

Standalone Mathlib-only formalization of the parity-split count constraints, the three-nonzero-label
`δ_j + δ_k = 0` norm contradiction, the unitary-circle identity `|z - rU|^2 = |z - U/r|^2 = 1`
forcing `U / z ∈ {0, r + r⁻¹}`, and the reflection-sum elimination identity from
`docs/research/proximity-gap/dyadic-seven-fiber-descent.md`:

1. **`three_odd_deltas_impossible`:** for `d1 d2 d3 : ℤ`, if `Odd d1`,
   `d2 + d3 = 0`, `d1 + d3 = 0`, `d1 + d2 = 0`, yields `False` (since `d1 = 0` contradicts
   `Odd d1`).
2. **`two_label_parity_split_cases`:** for `h1 h2 h3 : ℕ`, if `h1 = 4`, `h2 ≤ 4`, `h3 ≤ 4`,
   `h2 % 2 = h1 % 2`, `h3 % 2 = h1 % 2`, `1 ≤ h2`, `1 ≤ h3` (since `5` half-grid sites with at
   most `4` in each parity class forces `1 ≤ h ≤ 4`), proves
   `(h2 = 2 ∨ h2 = 4) ∧ (h3 = 2 ∨ h3 = 4)`.
3. **`unit_circle_root_dichotomy`:** over any field `K`, for `r rc w wc : K` with `r * rc = 1`,
   `r ≠ 1`, `r ≠ -1`, `(1 - r * w) * (1 - rc * wc) = 1`, and `(1 - rc * w) * (1 - r * wc) = 1`,
   proves `w = 0 ∨ w = r + rc`.
4. **`shell_reflection_elimination`:** over any field `K`, for `tj tk Si Sj Sk Vbar_diff z : K`
   with `tj ≠ 0`, `tk ≠ 0`, `Vbar_diff = -(tj⁻¹ - tk⁻¹) * (Si + z)`, and
   `Vbar_diff = tj⁻¹ * Sk - tk⁻¹ * Sj - (tj⁻¹ - tk⁻¹) * Si`, proves
   `tj * (Sj + z) = tk * (Sk + z)`.

This file does NOT formalize the complex cyclotomic power basis remainder uniqueness, the
three-center parity lemma, or the antipodal-cancellation casework on dyadic roots of unity.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.DyadicSevenFiberDescent

/-! ### 1. Three nonzero labels force all `δ_s = 0`, contradicting oddness -/

theorem three_odd_deltas_impossible (d1 d2 d3 : ℤ)
    (h1 : Odd d1) (h23 : d2 + d3 = 0) (h13 : d1 + d3 = 0) (h12 : d1 + d2 = 0) :
    False := by
  have hz : d1 = 0 := by omega
  rcases h1 with ⟨k, hk⟩
  omega

/-! ### 2. Two-label parity-class split counts -/

theorem two_label_parity_split_cases (h1 h2 h3 : ℕ)
    (hh1 : h1 = 4) (h2lo : 1 ≤ h2) (h2hi : h2 ≤ 4) (h3lo : 1 ≤ h3) (h3hi : h3 ≤ 4)
    (hp2 : h2 % 2 = h1 % 2) (hp3 : h3 % 2 = h1 % 2) :
    (h2 = 2 ∨ h2 = 4) ∧ (h3 = 2 ∨ h3 = 4) := by
  omega

/-! ### 3. Algebraic unit-circle dichotomy `w = 0 ∨ w = r + r⁻¹` -/

theorem unit_circle_root_dichotomy {K : Type*} [Field K] (r rc w wc : K)
    (hinv : r * rc = 1) (hr1 : r ≠ 1) (hrm1 : r ≠ -1)
    (heq1 : (1 - r * w) * (1 - rc * wc) = 1)
    (heq2 : (1 - rc * w) * (1 - r * wc) = 1) :
    w = 0 ∨ w = r + rc := by
  have h1 : r * w + rc * wc = w * wc := by
    have : 1 - r * w - rc * wc + (r * rc) * (w * wc) = 1 := by linear_combination heq1
    rw [hinv] at this; linear_combination -this
  have h2 : rc * w + r * wc = w * wc := by
    have : 1 - rc * w - r * wc + (r * rc) * (w * wc) = 1 := by linear_combination heq2
    rw [hinv] at this; linear_combination -this
  have hdiff : (r - rc) * (w - wc) = 0 := by linear_combination h1 - h2
  have hrr : r - rc ≠ 0 := by
    intro hz
    have hsq : r ^ 2 - 1 = 0 := by
      have : r * (r - rc) = r ^ 2 - r * rc := by ring
      rw [hz, mul_zero, hinv] at this
      linear_combination -this
    have hfac : (r - 1) * (r + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with hm | hp
    · exact hr1 (sub_eq_zero.mp hm)
    · exact hrm1 (eq_neg_of_add_eq_zero_left hp)
  have hwc : w = wc := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hrr)
  subst hwc
  have hquad : w * (w - (r + rc)) = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp hquad with hw | hwr
  · exact Or.inl hw
  · exact Or.inr (sub_eq_zero.mp hwr)

/-! ### 4. Elimination identity `t_j * (S_j + z) = t_k * (S_k + z)` -/

theorem shell_reflection_elimination {K : Type*} [Field K]
    (tj tk Si Sj Sk Vbar_diff z : K) (htj : tj ≠ 0) (htk : tk ≠ 0)
    (h1 : Vbar_diff = -(tj⁻¹ - tk⁻¹) * (Si + z))
    (h2 : Vbar_diff = tj⁻¹ * Sk - tk⁻¹ * Sj - (tj⁻¹ - tk⁻¹) * Si) :
    tj * (Sj + z) = tk * (Sk + z) := by
  have heq : tj⁻¹ * Sk - tk⁻¹ * Sj = -(tj⁻¹ - tk⁻¹) * z := by
    linear_combination h1 - h2
  have hmul : tj * tk * (tj⁻¹ * Sk - tk⁻¹ * Sj) = tj * tk * (-(tj⁻¹ - tk⁻¹) * z) :=
    congrArg (tj * tk * ·) heq
  field_simp [htj, htk] at hmul
  linear_combination -hmul

end ArkLib.Research.ProximityGap.Frontier.DyadicSevenFiberDescent
