/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# A Variational Estimate for the Paley Cut Tail

Core algebraic and optimization inequalities from `paley-inclusion-cost.md`:
the AM-GM step yielding the two-sided leading-constant bound (5), the
transition bound on `rho` and `min (alpha_i, alpha_j)` away from `lambda`,
and the parameter-hierarchy check on `d`, `tau`, `xi`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PaleyInclusionCost

/-- AM-GM form used in the extraction step: for positive `x, y, rho`,
if `rho / (x * y) >= 1 / (A * B)`, then `2 * sqrt(x * y / rho) <= A + B`. -/
theorem am_gm_cut_rate {x y rho A B : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hrho : 0 < rho)
    (hA : 0 < A) (hB : 0 < B)
    (hbound : 1 / (A * B) ≤ rho / (x * y)) :
    2 * Real.sqrt (x * y / rho) ≤ A + B := by
  have hxy : 0 < x * y := mul_pos hx hy
  have hAB : 0 < A * B := mul_pos hA hB
  have hprod : x * y / rho ≤ A * B := by
    rw [div_le_iff₀ hrho]
    have h1 := (div_le_div_iff₀ hAB hxy).mp hbound
    linarith
  have hsq : (2 * Real.sqrt (x * y / rho)) ^ 2 ≤ (A + B) ^ 2 := by
    have hs : Real.sqrt (x * y / rho) ^ 2 = x * y / rho :=
      Real.sq_sqrt (div_nonneg (le_of_lt hxy) (le_of_lt hrho))
    nlinarith [sq_nonneg (A - B)]
  nlinarith [Real.sqrt_nonneg (x * y / rho)]

/-- In the converse construction, setting
`s = c0 * sqrt(y / (rho * x))` and `t = c0 * sqrt(x / (rho * y))` gives
exact product `s * t = c0^2 / rho`. -/
theorem converse_mass_product {c0 x y rho : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hrho : 0 < rho) :
    (c0 * Real.sqrt (y / (rho * x))) * (c0 * Real.sqrt (x / (rho * y))) =
      c0 ^ 2 / rho := by
  have h1 : 0 ≤ y / (rho * x) := by positivity
  have h2 : 0 ≤ x / (rho * y) := by positivity
  have hprod : y / (rho * x) * (x / (rho * y)) = (1 / rho) ^ 2 := by
    field_simp
  calc
    (c0 * Real.sqrt (y / (rho * x))) * (c0 * Real.sqrt (x / (rho * y)))
        = c0 ^ 2 * (Real.sqrt (y / (rho * x)) * Real.sqrt (x / (rho * y))) := by ring
    _ = c0 ^ 2 * Real.sqrt (y / (rho * x) * (x / (rho * y))) := by
        rw [← Real.sqrt_mul h1]
    _ = c0 ^ 2 * Real.sqrt ((1 / rho) ^ 2) := by rw [hprod]
    _ = c0 ^ 2 * (1 / rho) := by rw [Real.sqrt_sq (by positivity)]
    _ = c0 ^ 2 / rho := by ring

/-- When `2 * sqrt(x * y / rho) <= lam + delta` with `x, y <= lam / 2` and
`0 < lam`, the bias satisfies `rho >= lam^2 / (lam + delta)^2` whenever
`x` and `y` both approach `lam / 2`: exact algebraic version at `x = y = lam / 2`. -/
theorem near_perfect_bias_lower {lam delta rho : ℝ}
    (hlam : 0 < lam) (hdelta : 0 ≤ delta) (hrho : 0 < rho)
    (h : 2 * Real.sqrt ((lam / 2) * (lam / 2) / rho) ≤ lam + delta) :
    lam ^ 2 / (lam + delta) ^ 2 ≤ rho := by
  have hsum : 0 < lam + delta := by linarith
  have hsq : (2 * Real.sqrt ((lam / 2) * (lam / 2) / rho)) ^ 2 ≤ (lam + delta) ^ 2 :=
    sq_le_sq' (by linarith [Real.sqrt_nonneg ((lam / 2) * (lam / 2) / rho)]) h
  have hs : Real.sqrt ((lam / 2) * (lam / 2) / rho) ^ 2 = (lam / 2) * (lam / 2) / rho :=
    Real.sq_sqrt (by positivity)
  have hmul : lam ^ 2 / rho ≤ (lam + delta) ^ 2 := by
    have heq : (2 * Real.sqrt ((lam / 2) * (lam / 2) / rho)) ^ 2 = lam ^ 2 / rho := by
      rw [mul_pow, hs]
      ring
    linarith
  rw [div_le_iff₀ (sq_pos_of_pos hsum)]
  have := (div_le_iff₀ hrho).mp hmul
  linarith

/-- Lower bound on the single-side entropy factor in (3): for `H <= (11/20) * L`
and `log(q * s / M) >= 0.96 * L`, the difference is at least `0.4 * L`. -/
theorem entropy_cost_lower_factor {L H log_term : ℚ}
    (hL : 0 ≤ L) (hH : H ≤ (11 / 20) * L) (hlog : (96 / 100) * L ≤ log_term) :
    (4 / 10) * L ≤ log_term - H := by
  linarith

/-- For the exponent ratios in the theorem statement,
`1 / 300 < 1 / 200` and `2 / 200 = 1 / 100 > 1 / 200 + 1 / 300`, confirming
`tau / d = d = o(xi)` as `q -> infinity`. -/
theorem threshold_exponent_order :
    (1 : ℚ) / 300 < 1 / 200 ∧ (1 : ℚ) / 200 + 1 / 300 < 1 / 100 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.PaleyInclusionCost
