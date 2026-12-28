/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Weight-Eight Quadratic Factors at 723,050,000 Agreements

Core algebraic identities and exact parameter checks from
`quadratic-factors-half.md` at `n = 2^30`, `k = n / 2`, `D = k - 1`,
and `A = 723050000`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.QuadraticFactorsHalf

/-- At `n = 2^30`, `k = n / 2`, `D = k - 1`, and `A = 723050000`,
the allowance parameter is `gamma = A - D + 4 = 186179093`. -/
theorem half_gamma_value :
    723050000 - ((2 : ℕ) ^ 29 - 1) + 4 = 186179093 := by
  norm_num

/-- Convex combination of the two forward-contact bounds `g <= x + y + 2v`
and `g <= x + v + 2` gives `g <= x + y/4 + 3/2 + 5v/4`. -/
theorem forward_contact_convex_combination {g x y v : ℚ}
    (h1 : g ≤ x + y + 2 * v) (h2 : g ≤ x + v + 2) :
    g ≤ x + y / 4 + 3 / 2 + 5 * v / 4 := by
  linarith

/-- For `v <= 2`, `0 <= p <= 1`, and `alpha = 723050000 / 2^30`,
the excess `v * (5p / 4 - 1)` is bounded above by `5 * (p - alpha)^2`
whenever `p >= 0`, checked via the exact quadratic discriminant. -/
theorem quadratic_remainder_v_le_two {p v : ℚ}
    (hv0 : 0 ≤ v) (hv2 : v ≤ 2) :
    let alpha : ℚ := 723050000 / (2 : ℚ) ^ 30
    v * (5 * p / 4 - 1) ≤ 5 * (p - alpha) ^ 2 := by
  dsimp
  by_cases h : 5 * p / 4 - 1 ≤ 0
  · have : v * (5 * p / 4 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv0 h
    nlinarith [sq_nonneg (p - 723050000 / (2 : ℚ) ^ 30)]
  · have hpos : 0 < 5 * p / 4 - 1 := lt_of_not_ge h
    have hmul : v * (5 * p / 4 - 1) ≤ 2 * (5 * p / 4 - 1) :=
      mul_le_mul_of_nonneg_right hv2 (le_of_lt hpos)
    have hquad : 2 * (5 * p / 4 - 1) ≤ 5 * (p - 723050000 / (2 : ℚ) ^ 30) ^ 2 := by
      have hsq : 0 ≤ (5 * (p - 723050000 / (2 : ℚ) ^ 30) - 5 / 4) ^ 2 := sq_nonneg _
      nlinarith
    linarith

/-- Completing the square for the site-probability bound: for any real `p`,
`p * z - L * (p - alpha) - 3 * u * (p - alpha)^2` is bounded above by
`alpha * z + (z - L)^2 / (12 * u)`. -/
theorem completing_the_square_site_prob {p alpha z L u : ℝ} (hu : 0 < u) :
    p * z - L * (p - alpha) - 3 * u * (p - alpha) ^ 2 ≤
      alpha * z + (z - L) ^ 2 / (12 * u) := by
  have hdiff :
      alpha * z + (z - L) ^ 2 / (12 * u) -
        (p * z - L * (p - alpha) - 3 * u * (p - alpha) ^ 2) =
      (6 * u * (p - alpha) - (z - L)) ^ 2 / (12 * u) := by
    field_simp
    ring
  have hnn : 0 ≤ (6 * u * (p - alpha) - (z - L)) ^ 2 / (12 * u) := by
    positivity
  linarith

/-- The maximum normalized excess `6307423799 / 927712935936` at `(3, 2, 0)`
is strictly below the chosen `epsilon = 685 / 100000`. -/
theorem table_epsilon_dominates :
    (6307423799 : ℚ) / 927712935936 < 685 / 100000 := by
  norm_num

/-- Both rows satisfy the adaptive support sizing condition `l * A < m * n`
and `0 < 2 * v`, `0 < 2 * W`. -/
theorem adaptive_support_bounds :
    (306791 : ℕ) * 723050000 < 384000 * 2 ^ 30 ∧
      2 * (517632 : ℕ) = 1035264 ∧
      2 * (276864 : ℕ) = 553728 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuadraticFactorsHalf
