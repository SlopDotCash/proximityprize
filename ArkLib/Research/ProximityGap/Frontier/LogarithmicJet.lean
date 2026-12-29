-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/logarithmic-jet.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LogarithmicJet

/-!
# Logarithmic Derivative for a Linear Factor in the Second Jet

Standalone verification of the half-rate parameters and Hasse-to-ordinary
jet normalization constants from `logarithmic-jet.md`.
-/

/-- Block length `n = 2^30`, dimension `k = 2^29`, `D = k - 1`, `L = k + 4`. -/
theorem lj_params :
    (2 : ℕ) ^ 30 = 2 * 2 ^ 29 ∧
    (2 : ℕ) ^ 29 - 1 = 536870911 ∧
    (2 : ℕ) ^ 29 + 4 = 536870916 := by
  norm_num

/-- Exact agreement-plus-error split at `A = 722,375,000`. -/
theorem lj_error_split : 722375000 + 351366824 = 2 ^ 30 := by
  norm_num

/-- Exact factorial conversion `2! = 2`, `3! = 6`, `4! = 24`. -/
theorem lj_factorial_factors :
    Nat.factorial 2 = 2 ∧ Nat.factorial 3 = 6 ∧ Nat.factorial 4 = 24 := by
  norm_num

/-- Agreement excess `A - D` and allowance `γ = A - D + 4` at `A = 722,375,000`. -/
theorem lj_gamma_val :
    (722375000 : ℤ) - (2 ^ 29 - 1) = 185504089 ∧
    (722375000 : ℤ) - (2 ^ 29 - 1) + 4 = 185504093 := by
  norm_num

/-- Clearing the denominator `24` in `B * Y_4 = (C_2 s^2 + C_1 s + C_0) / 24`. -/
theorem lj_clear_denom {K : Type*} [Field K] [CharZero K] (B Y4 C2 C1 C0 s : K)
    (h : B * Y4 = (C2 * s ^ 2 + C1 * s + C0) / 24) :
    24 * (B * Y4) = C2 * s ^ 2 + C1 * s + C0 := by
  rw [h]
  field_simp

end ArkLib.Research.ProximityGap.Frontier.LogarithmicJet
