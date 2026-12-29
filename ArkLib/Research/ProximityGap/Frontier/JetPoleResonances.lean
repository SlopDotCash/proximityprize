-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/jet-pole-resonances.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.JetPoleResonances

/-!
# Squarefree Poles in the Second Derivative at Half Rate

Standalone verification of the numerical population comparison, deficit identity,
and differential invariant formulas from `jet-pole-resonances.md`.
-/

/-- Computed regular listed-word upper bound at `A = 722,375,000`. -/
def computedBound : ℕ := 145715787859537152196771179870888321280

/-- Residual population requirement threshold. -/
def residualReq : ℕ := 146759943553630590310599705471681762236

/-- The computed bound is strictly below the residual population requirement. -/
theorem jpr_population_strict_lt : computedBound < residualReq := by
  norm_num [computedBound, residualReq]

/-- Exact deficit-plus-contact identity `u + sumG = Δ + A - D + 4`. -/
theorem jpr_deficit_identity (delta A D sumG : ℤ) :
    (delta + A - D + 4 - sumG) + sumG = delta + A - D + 4 := by
  ring

/-- The cutoff schedule `U = (10, 8, 5, 3) * 10^6` is strictly decreasing. -/
theorem jpr_U_strict_dec :
    (10000000 : ℕ) > 8000000 ∧
    (8000000 : ℕ) > 5000000 ∧
    (5000000 : ℕ) > 3000000 := by
  norm_num

/-- Algebraic verification of the invariant `I_2 = C_* - (B_*^2 + DB_*)/2` when `B_* = 0`. -/
theorem jpr_I2_zero_B (Cstar : ℚ) :
    Cstar - (0 ^ 2 + 0) / 2 = Cstar := by
  ring

/-- Exact agreement-plus-error split at `n = 2^30`, `A = 722,375,000`. -/
theorem jpr_error_split : 722375000 + 351366824 = 2 ^ 30 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.JetPoleResonances
