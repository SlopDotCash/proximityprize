/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Rounding Short Integer Reed-Solomon Lifts

Core algebraic and moment-gap inequalities from
`paley-integral-concentration.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PaleyIntegralConcentration

/-- Elementary cosine upper bound used in the characteristic-function test:
if `1 - cos(pi * s) >= 2 * s^2`, then `cos(pi * s) <= exp(-2 * s^2)`. -/
theorem cos_le_exp_neg_two_sq {s c : ℝ} (h : 2 * s ^ 2 ≤ 1 - c) :
    c ≤ Real.exp (-2 * s ^ 2) := by
  have hexp := Real.add_one_le_exp (-2 * s ^ 2)
  linarith

/-- Moment-gap inequality: if `h > 24 * K^2` and
`p * h^3 / (4 * K^2) <= 3 * p * h^2 + 21 * sqrt(p) * h^4` with `p, K, h > 0`,
then `sqrt(p) <= 168 * K^2 * h`. -/
theorem squared_length_gap {p K h : ℝ}
    (hp : 0 < p) (hK : 0 < K) (hh : 24 * K ^ 2 < h)
    (hmom : p * h ^ 3 / (4 * K ^ 2) ≤ 3 * p * h ^ 2 + 21 * Real.sqrt p * h ^ 4) :
    Real.sqrt p ≤ 168 * K ^ 2 * h := by
  have hK2 : 0 < K ^ 2 := sq_pos_of_pos hK
  have hh0 : 0 < h := by linarith
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh0
  have hmul : p * h ≤ 12 * K ^ 2 * p + 84 * K ^ 2 * Real.sqrt p * h ^ 2 := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * K ^ 2)).mp hmom
    nlinarith
  have hhalf : p * h / 2 ≤ 84 * K ^ 2 * Real.sqrt p * h ^ 2 := by
    nlinarith
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (le_of_lt hp)
  have hsr : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hfact : Real.sqrt p * (Real.sqrt p * h) ≤ (168 * K ^ 2 * h) * (Real.sqrt p * h) := by
    have hl : Real.sqrt p * (Real.sqrt p * h) = p * h := by
      calc Real.sqrt p * (Real.sqrt p * h) = (Real.sqrt p * Real.sqrt p) * h := by ring
        _ = p * h := by rw [hsq]
    linarith
  exact le_of_mul_le_mul_right hfact (mul_pos hsr hh0)

/-- Cardinality bounds on `B = {t : |y_t| >= h / (4 * K)}`:
if `p * h / 2 <= |B| * h^2`, then `p / (2 * h) <= |B|`. -/
theorem heavy_set_lower_bound {p h B : ℝ}
    (hh : 0 < h) (henergy : p * h / 2 ≤ B * h ^ 2) :
    p / (2 * h) ≤ B := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Upper bound on `B = {t : |y_t| >= h / (4 * K)}`:
if `B * (h / (4 * K)) <= 2 * K * p`, then `B <= 8 * K^2 * p / h`. -/
theorem heavy_set_upper_bound {p K h B : ℝ}
    (hK : 0 < K) (hh : 0 < h) (hl1 : B * (h / (4 * K)) ≤ 2 * K * p) :
    B ≤ 8 * K ^ 2 * p / h := by
  rw [le_div_iff₀ hh]
  have h1 : B * h ≤ 8 * K ^ 2 * p := by
    have := mul_le_mul_of_nonneg_right hl1 (by positivity : (0 : ℝ) ≤ 4 * K)
    have hsimp : B * (h / (4 * K)) * (4 * K) = B * h := by field_simp
    linarith
  exact h1

/-- Rounded-vector norm check: if `|v_i| <= 4 * |b_i|` and `sum |b_i| <= K`,
then `sum |v_i| <= 4 * K`. -/
theorem rounded_l1_bound {v_sum b_sum K : ℝ}
    (hv : v_sum ≤ 4 * b_sum) (hb : b_sum ≤ K) :
    v_sum ≤ 4 * K := by
  linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyIntegralConcentration
