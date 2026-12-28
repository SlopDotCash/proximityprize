/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Sparse Paley Thresholds on an Arbitrary Fixed Generating Set

Core analytic and algebraic inequalities from `paley-fixed-support.md`:
the complex hyperbolic cosine identity `|cosh (a + i z)|^2 = cosh^2 a - sin^2 z`,
the Gaussian-tail decay factor `cosh a * exp (-sin^2 z / 4)` for small `|a|`,
and the parameter-hierarchy inequalities for `r, m, tau, nu`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PaleyFixedSupport

/-- Real-and-imaginary decomposition of `cosh(a + i z)^2`:
`cosh(a)^2 * cos(z)^2 + sinh(a)^2 * sin(z)^2 = cosh(a)^2 - sin(z)^2`. -/
theorem abs_cosh_sq_eq (a z : ℝ) :
    (Real.cosh a * Real.cos z) ^ 2 + (Real.sinh a * Real.sin z) ^ 2 =
      Real.cosh a ^ 2 - Real.sin z ^ 2 := by
  have htrig : Real.cos z ^ 2 = 1 - Real.sin z ^ 2 := by
    have := Real.sin_sq_add_cos_sq z
    linarith
  have hhyp : Real.cosh a ^ 2 - Real.sinh a ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq a
  nlinarith

/-- For `cosh a <= 2` and any `z : ℝ`,
`cosh a ^ 2 - sin z ^ 2 <= cosh a ^ 2 * (1 - sin z ^ 2 / 4)`. -/
theorem cosh_sq_sub_sin_sq_le {a z : ℝ} (ha : Real.cosh a ≤ 2) :
    Real.cosh a ^ 2 - Real.sin z ^ 2 ≤ Real.cosh a ^ 2 * (1 - Real.sin z ^ 2 / 4) := by
  have hpos : 0 ≤ Real.cosh a := le_of_lt (Real.cosh_pos a)
  have hsq : Real.cosh a ^ 2 ≤ 4 := by nlinarith
  have hs : 0 ≤ Real.sin z ^ 2 := sq_nonneg _
  nlinarith

/-- For `0 <= t <= 1`, `1 - t <= exp (-t)`, linking the algebraic decay
factor above to the paper's `exp (-sin^2 z / 4)`. -/
theorem one_sub_le_exp_neg (t : ℝ) :
    1 - t ≤ Real.exp (-t) := by
  have h := Real.add_one_le_exp (-t)
  linarith

/-- The Walsh variance budget bound: `4 * nu <= beta / 8` holds under the
paper's choice `tau = min eta beta / 8`, `nu = tau / 32`. -/
theorem variance_budget_slack {eta beta : ℚ} (hbeta : 0 < beta) :
    let tau := min eta beta / 8
    let nu := tau / 32
    4 * nu < beta / 8 := by
  dsimp
  have h1 : min eta beta ≤ beta := min_le_right _ _
  linarith

/-- In the extended regime `nu = min eta beta / 256`, `7 * nu < beta / 8`
holds strictly for all positive `beta`. -/
theorem extended_budget_slack {eta beta : ℚ} (hbeta : 0 < beta) :
    let nu := min eta beta / 256
    7 * nu < beta / 8 := by
  dsimp
  have h1 : min eta beta ≤ beta := min_le_right _ _
  linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyFixedSupport
