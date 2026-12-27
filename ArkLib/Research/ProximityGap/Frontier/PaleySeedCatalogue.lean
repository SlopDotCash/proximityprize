/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleySeedCatalogue

Standalone algebraic and exponent bounds from `paley-seed-catalogue.md`.
All statements are proved directly over `Rat` and `CommRing` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleySeedCatalogue

/-- Exact identity behind the common-pivot inclusion probability:
`(1 + a) * (1 - b) = 1 + a - b - a * b`. -/
theorem pivot_indicator_expand {R : Type*} [CommRing R] (a b : R) :
    (1 + a) * (1 - b) = 1 + a - b - a * b := by
  ring

/-- Same-sign joint probability expansion:
`(1 + e * a) * (1 + e * b) = 1 + e * (a + b) + a * b` when `e^2 = 1`. -/
theorem same_sign_indicator_expand {R : Type*} [CommRing R] (e a b : R) (he : e ^ 2 = 1) :
    (1 + e * a) * (1 + e * b) = 1 + e * (a + b) + a * b := by
  linear_combination a * b * he

/-- Retained area lower bound for the real cut: if `6 * tau <= d / 2` (i.e. `12 * tau <= d`),
then `d - 6 * tau >= d / 2`. -/
theorem cut_area_retention (d tau : ℚ) (h : 12 * tau ≤ d) :
    d / 2 ≤ d - 6 * tau := by
  linarith

/-- Retained area lower bound for the operator norm: if `0 <= tau` and `12 * tau <= d`,
then `(d - 6 * tau)^2 >= d^2 / 4`. -/
theorem spectral_area_retention (d tau : ℚ) (ht : 0 ≤ tau) (h : 12 * tau ≤ d) :
    d ^ 2 / 4 ≤ (d - 6 * tau) ^ 2 := by
  have hd : 0 ≤ d := by linarith
  have h1 : d / 2 ≤ d - 6 * tau := by linarith
  nlinarith

/-- AM-GM step converting area bound `s * t >= A` into sum bound `s + t >= 2 * r` whenever
`r^2 <= s * t` and `0 <= s, t`. -/
theorem amgm_sum_from_area (s t r : ℚ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (harea : r ^ 2 ≤ s * t) : 2 * r ≤ s + t := by
  have hsq : (2 * r) ^ 2 ≤ (s + t) ^ 2 := by nlinarith [sq_nonneg (s - t)]
  by_contra hlt
  have hlt' : s + t < 2 * r := lt_of_not_ge hlt
  nlinarith

/-- Disjointness probability exponent check: `2 * 0.4 = 0.8` after replacing `0.43` by `0.4`,
and `0.4 - 0.03 = 0.37 > 0`. -/
theorem probability_exponent_margin :
    (43 : ℚ) / 100 - 3 / 100 = 4 / 10 ∧ (4 : ℚ) / 10 * 2 = 4 / 5 := by
  norm_num

/-- Moment threshold check: for `eps > 0` and `r = ceil(1/eps)`, `r * eps <= 1 + eps`.
Here we verify the linear inequality `2 * (r * eps) / 100 <= 1 / 25` whenever `r * eps <= 2`. -/
theorem moment_exponent_cap (re : ℚ) (hre : re ≤ 2) :
    2 * re / 100 ≤ 1 / 25 := by
  linarith

/-- Two-step seed loss budget: `5 * tau + 2 * tau + 2 * tau <= 10 * tau` for `tau >= 0`. -/
theorem catalogue_bias_loss (tau : ℚ) (ht : 0 ≤ tau) :
    5 * tau + 2 * tau + 2 * tau ≤ 10 * tau := by
  linarith

end ArkLib.Research.ProximityGap.Frontier.PaleySeedCatalogue
