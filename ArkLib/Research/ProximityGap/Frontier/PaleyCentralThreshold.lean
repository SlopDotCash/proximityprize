/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyCentralThreshold

Standalone algebraic and exponent checks from `paley-central-threshold.md`.
All statements are proved directly over `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyCentralThreshold

/-- Balanced-sample completing-the-square inequality:
`theta * d * u - theta^2 * u^2 / 2 <= d^2 / 2` for all `theta, d, u : Rat`. -/
theorem balanced_sample_quadratic (theta d u : ℚ) :
    theta * d * u - theta ^ 2 * u ^ 2 / 2 ≤ d ^ 2 / 2 := by
  have hsq : 0 ≤ (theta * u - d) ^ 2 := sq_nonneg _
  linarith

/-- One-sided threshold inequality: for `theta >= 0` and `u <= (1 - 1 / s) * theta`
with `s > 0`, `(theta - u)^2 >= theta^2 / s^2`. Here we prove the exact case
`u <= (1 - r) * theta` implies `r * theta <= theta - u` and `r^2 * theta^2 <= (theta - u)^2`. -/
theorem one_sided_margin_sq (theta u r : ℚ) (ht : 0 ≤ theta) (hr : 0 ≤ r)
    (hu : u ≤ (1 - r) * theta) :
    r ^ 2 * theta ^ 2 ≤ (theta - u) ^ 2 := by
  have h1 : r * theta ≤ theta - u := by linarith
  have h2 : 0 ≤ r * theta := mul_nonneg hr ht
  nlinarith

/-- Inclusion-exclusion exponent check: with `r = ceil(4 / eta)`, `tau = min(eta, beta) / 8`,
and `m = 2 * r`, we have `1 + 2 * r * tau - r * eta < 0`. -/
theorem related_pair_exponent_neg (eta beta r : ℚ)
    (he : 0 < eta) (hr : 4 / eta ≤ r) :
    let tau := min eta beta / 8
    1 + 2 * r * tau - r * eta < 0 := by
  dsimp only
  have ht : min eta beta ≤ eta := min_le_left eta beta
  have hrpos : 0 < r := lt_of_lt_of_le (div_pos (by norm_num) he) hr
  have h4 : 4 ≤ r * eta := by rwa [div_le_iff₀ he] at hr
  nlinarith

/-- Pruning exponent check: with `kappa = tau / (8 * R)`,
`-tau + 2 * R * kappa = -(3 / 4) * tau`. -/
theorem pruning_exponent_exact (tau R : ℚ) (hR : R ≠ 0) :
    -tau + 2 * R * (tau / (8 * R)) = -(3 / 4) * tau := by
  field_simp [hR]
  ring

/-- Singleton pruning exponent term: `2 * R * (tau / (8 * R)) = tau / 4`. -/
theorem singleton_kappa_term (tau R : ℚ) (hR : R ≠ 0) :
    2 * R * (tau / (8 * R)) = tau / 4 := by
  field_simp [hR]
  ring

end ArkLib.Research.ProximityGap.Frontier.PaleyCentralThreshold
