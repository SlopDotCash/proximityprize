/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# An exact subfield obstruction to recovering the original chart (`paley-square-field-charts.md`)

Standalone Mathlib-only formalization of the chart-bias fraction inequality, the exact quartic
(`2r = 4`) and quadratic (`2r = 2`) branch-sum means over `F_{s^2}`, and the degree/root checks of
the generating polynomial `(1 - X) * (1 - X^2)^k` from
`docs/research/proximity-gap/paley-square-field-charts.md`:

1. **`chart_bias_fraction_bound`:** for `s B : ℝ` with `0 < s` and `s ≤ B`, proves
   `(s + (2 * Real.sqrt s + 1) * B) / (s * B) ≤ 2 / Real.sqrt s + 2 / s`.
2. **`quartic_mean_square_field`:** over `ℚ`, for `s : ℚ` with `5 ≤ s`, proves:
   - `(s * (s - 1) * (s - 3) * (s ^ 2 - 3 * s + 5)) /
      (24 * (s * (s - 1) * (s - 2) * (s - 3) / 24)) = s - 1 + 3 / (s - 2)`
   - and the `r = 2` specialization of the `2r`-branch mean formula equals `s - 1 + 3 / (s - 2)`.
3. **`quadratic_mean_r1`:** over `ℚ`, for `s : ℚ` with `2 ≤ s`, proves the `r = 1`
   specialization of the `2r`-branch mean formula equals `-1`.
4. **`generating_poly_checks`:** for `k : ℕ` (`1 ≤ k`), setting `s = 2 * k + 1` and
   `g = (1 - Polynomial.X) * (1 - Polynomial.X ^ 2) ^ k : Polynomial ℚ`, verifies:
   - `g.eval 1 = 0`, `g.eval (-1) = 0`,
   - `g.natDegree = s`,
   - `g.coeff 1 = -1`.

This file does NOT formalize Euler's criterion `χ_{s^2}(x) = χ_s(N(x))`, the Hasse bound
`≤ 2 √s + 1` on the genus-one double cover, the quartic partition expansion, or
`scripts/probes/probe_paley_square_field_charts.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleySquareFieldCharts

/-! ### 1. Off-subfield chart bias bound -/

theorem chart_bias_fraction_bound (s B : ℝ) (hs : 0 < s) (hsB : s ≤ B) :
    (s + (2 * Real.sqrt s + 1) * B) / (s * B) ≤ 2 / Real.sqrt s + 2 / s := by
  have hBpos : 0 < B := lt_of_lt_of_le hs hsB
  have hrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have h1 : s / (s * B) ≤ 1 / s := by
    have : s / (s * B) = 1 / B := by field_simp [hs.ne', hBpos.ne']
    rw [this]
    exact div_le_div_of_nonneg_left zero_le_one hs hsB
  have h2 : (2 * Real.sqrt s + 1) * B / (s * B) = 2 / Real.sqrt s + 1 / s := by
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
    field_simp [hs.ne', hBpos.ne', hrt.ne']
    nlinarith [hsq]
  rw [add_div, h2]
  have hsum : 1 / s + (2 / Real.sqrt s + 1 / s) = 2 / Real.sqrt s + 2 / s := by ring
  linarith

/-! ### 2. Exact `r = 2` and `r = 1` branch-sum mean formulas -/

theorem quartic_mean_square_field (s : ℚ) (hs : 5 ≤ s) :
    (s * (s - 1) * (s - 3) * (s ^ 2 - 3 * s + 5)) /
      (24 * (s * (s - 1) * (s - 2) * (s - 3) / 24)) = s - 1 + 3 / (s - 2) ∧
    (s - 4) + (s ^ 2 - s) * (((s - 1) / 2) * ((s - 1) / 2 - 1) / 2) /
      (s * (s - 1) * (s - 2) * (s - 3) / 24) = s - 1 + 3 / (s - 2) := by
  have h0 : s ≠ 0 := by linarith
  have h1 : s - 1 ≠ 0 := by linarith
  have h2 : s - 2 ≠ 0 := by linarith
  have h3 : s - 3 ≠ 0 := by linarith
  constructor <;> field_simp [h0, h1, h2, h3] <;> ring

theorem quadratic_mean_r1 (s : ℚ) (hs : 2 ≤ s) :
    (s - 2) + (s ^ 2 - s) * (-1) * ((s - 1) / 2) / (s * (s - 1) / 2) = -1 := by
  have h0 : s ≠ 0 := by linarith
  have h1 : s - 1 ≠ 0 := by linarith
  field_simp [h0, h1]
  ring

/-! ### 3. Generating polynomial `(1 - X) * (1 - X^2)^k` checks -/

theorem generating_poly_checks (k : ℕ) (hk : 1 ≤ k) :
    let g : Polynomial ℚ := (1 - Polynomial.X) * (1 - Polynomial.X ^ 2) ^ k
    g.eval 1 = 0 ∧ g.eval (-1) = 0 ∧ g.natDegree = 2 * k + 1 ∧ g.coeff 1 = -1 := by
  dsimp only
  have hpow_deg : ((1 - Polynomial.X ^ 2 : Polynomial ℚ) ^ k).natDegree = 2 * k := by
    have h1 : (1 - Polynomial.X ^ 2 : Polynomial ℚ).natDegree = 2 := by
      have : (1 - Polynomial.X ^ 2 : Polynomial ℚ) = -(Polynomial.X ^ 2) + 1 := by ring
      rw [this, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simp
    rw [Polynomial.natDegree_pow, h1, mul_comm]
  have hlin_deg : (1 - Polynomial.X : Polynomial ℚ).natDegree = 1 := by
    have : (1 - Polynomial.X : Polynomial ℚ) = -Polynomial.X + 1 := by ring
    rw [this, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have hlin_ne : (1 - Polynomial.X : Polynomial ℚ) ≠ 0 := by
    intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this
  have hpow_ne : ((1 - Polynomial.X ^ 2 : Polynomial ℚ) ^ k) ≠ 0 := by
    intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this
  have hcoeff0 : ((1 - Polynomial.X ^ 2 : Polynomial ℚ) ^ k).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; norm_num
  have hcoeff1 : ((1 - Polynomial.X ^ 2 : Polynomial ℚ) ^ k).coeff 1 = 0 := by
    have hderiv : Polynomial.derivative ((1 - Polynomial.X ^ 2 : Polynomial ℚ) ^ k) =
        Polynomial.C (k : ℚ) * (1 - Polynomial.X ^ 2 : Polynomial ℚ) ^ (k - 1) *
        (-Polynomial.C (2 : ℚ) * Polynomial.X) := by
      rw [Polynomial.derivative_pow]
      have hd : Polynomial.derivative (1 - Polynomial.X ^ 2 : Polynomial ℚ) =
          -Polynomial.C (2 : ℚ) * Polynomial.X := by
        simp [Polynomial.derivative_pow]
      rw [hd]
    have hc1 := congrArg (fun p : Polynomial ℚ => p.coeff 0) hderiv
    rw [Polynomial.coeff_derivative] at hc1
    have hmul0 : (Polynomial.C (k : ℚ) * (1 - Polynomial.X ^ 2 : Polynomial ℚ) ^ (k - 1) *
        (-Polynomial.C (2 : ℚ) * Polynomial.X)).coeff 0 = 0 := by
      rw [show Polynomial.C (k : ℚ) * (1 - Polynomial.X ^ 2 : Polynomial ℚ) ^ (k - 1) *
          (-Polynomial.C (2 : ℚ) * Polynomial.X) =
          (Polynomial.C (k : ℚ) * (1 - Polynomial.X ^ 2 : Polynomial ℚ) ^ (k - 1) *
          (-Polynomial.C (2 : ℚ))) * Polynomial.X by ring, Polynomial.coeff_mul_X_zero]
    rw [hmul0] at hc1
    simpa only [Nat.cast_zero, zero_add, mul_one] using hc1
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp [zero_pow (by omega : k ≠ 0)]
  · rw [Polynomial.natDegree_mul hlin_ne hpow_ne, hlin_deg, hpow_deg]; ring
  · have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [Polynomial.coeff_mul, hanti, Finset.sum_pair (by decide)]
    have ha0 : (1 - Polynomial.X : Polynomial ℚ).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; norm_num
    have ha1 : (1 - Polynomial.X : Polynomial ℚ).coeff 1 = -1 := by
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_one,
        one_ne_zero, ite_false]
      norm_num
    simp only [ha0, ha1, hcoeff0, hcoeff1]
    norm_num

end ArkLib.Research.ProximityGap.Frontier.PaleySquareFieldCharts
