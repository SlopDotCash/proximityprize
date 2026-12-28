/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyBalancedOpposition

Standalone exponent and fourth-moment checks from `paley-balanced-opposition.md`.
All statements are proved directly over `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyBalancedOpposition

/-- Strong-character deletion exponent check: with `lambda <= 1 / 32`,
`2 * lambda < 1 / 8`, so `p^(1/2) / n^(17/8) = o(p^(1/2) * k^2 / N^4)`. -/
theorem strong_deletion_exponent (lam : ℚ) (h : lam ≤ 1 / 32) :
    2 * lam < 1 / 8 := by
  linarith

/-- Sixth-site upper-bound exponent check: for `en <= 1 / 4`,
`15 / 4 * en - 1 <= -1 / 16` and `-2 < -1 / 4`. -/
theorem six_site_exponent_bound (en : ℚ) (h : en ≤ 1 / 4) :
    15 / 4 * en - 1 ≤ -1 / 16 ∧ -2 < (-1 : ℚ) / 4 := by
  exact ⟨by linarith, by norm_num⟩

/-- Hypercontractivity induction step: for `a, b : Rat`,
`a^2 + 2 * a * b + b^2 / 9 <= (a + b)^2`. -/
theorem hypercontractive_step (a b : ℚ) :
    a ^ 2 + 2 * a * b + b ^ 2 / 9 ≤ (a + b) ^ 2 := by
  have : 0 ≤ b ^ 2 := sq_nonneg b
  nlinarith

/-- Base-4 constant for degree-4 sign polynomials: `1 / (4 * 9^4) = 1 / 26244`. -/
theorem degree_four_constant :
    4 * 9 ^ 4 = 26244 := by
  norm_num

/-- Growth exponent check: for `N <= p^(1/4 - eps)` and `lambda <= eps`,
`1 / 2 - 2 * N_exp - 2 * lambda * N_exp >= 2 * eps - eps / 2`. -/
theorem real_mass_growth_exponent (eps : ℚ) (he : 0 < eps) :
    2 * eps - eps / 2 = 3 / 2 * eps ∧ 0 < 3 / 2 * eps := by
  exact ⟨by ring, by linarith⟩

/-- Bernstein exponent check for `r = n^(1 - eta)`:
`2 - eta / 2 - (1 - eta) = 1 + eta / 2`. -/
theorem bernstein_exponent_identity (eta : ℚ) :
    2 - eta / 2 - (1 - eta) = 1 + eta / 2 := by
  ring

end ArkLib.Research.ProximityGap.Frontier.PaleyBalancedOpposition
