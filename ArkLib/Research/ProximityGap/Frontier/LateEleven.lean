-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/late-eleven.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LateEleven

/-!
# Keeping the Height Information at Weight Eleven

Standalone verification of the population bounds, discounted-degree identities,
and shift-cap inequalities from `late-eleven.md`.
-/

/-- Block length `n = 2^30`. -/
def nLen : ℕ := 2 ^ 30

/-- Degree bound `D = 2^29 - 1`. -/
def degBound : ℕ := 2 ^ 29 - 1

/-- Degree-27 upper bound on regular population at `A = 722,346,876`. -/
def bound27 : ℕ := 43297655869568184513286316379495464960

/-- Degree-28 upper bound on regular population at `A = 722,350,000`. -/
def bound28 : ℕ := 58291022578424257196234280294023168000

/-- Degree-28 bound strictly exceeds degree-27 bound. -/
theorem le_bounds_ordered : bound27 < bound28 := by
  norm_num [bound27, bound28]

/-- Exact error splits for both rows in `late-eleven.md`. -/
theorem le_error_splits :
    722346876 + 351394948 = nLen ∧ 722350000 + 351391824 = nLen := by
  norm_num [nLen]

/-- Shifted degree cap `bt + (bd + a)l ≤ ⌊b(mA + W + γ)/D⌋` when `j + γ > lγ`. -/
theorem le_shifted_cap (b t d a l m A W gamma e D j : ℤ)
    (hD : 0 < D) (hb : 0 ≤ b) (hl : 0 ≤ l)
    (hslope : a * D ≤ b * (gamma + e))
    (hdef : D * t + j + l * (d * D + e) ≤ m * A + W)
    (hceil : l * gamma < j + gamma) :
    (b * t + (b * d + a) * l) * D ≤ b * (m * A + W + gamma) := by
  have _ := hD
  have h1 : a * D * l ≤ b * (gamma + e) * l :=
    mul_le_mul_of_nonneg_right hslope hl
  have h2 : b * (D * t + j + l * (d * D + e)) ≤ b * (m * A + W) :=
    mul_le_mul_of_nonneg_left hdef hb
  have h3 : b * (l * gamma) ≤ b * (j + gamma) :=
    mul_le_mul_of_nonneg_left (le_of_lt hceil) hb
  linarith

/-- Allowance `γ = A - D + 4` values for degrees 27 and 28. -/
theorem le_gamma_values :
    (722346876 : ℤ) - degBound + 4 = 185475969 ∧
    (722350000 : ℤ) - degBound + 4 = 185479093 := by
  norm_num [degBound]

/-- Monotonicity of `Δ = dD - 11 + e` in the excess `e ≥ 0`. -/
theorem le_delta_mono (d D e1 e2 : ℤ) (h : e1 ≤ e2) :
    d * D - 11 + e1 ≤ d * D - 11 + e2 := by
  linarith

end ArkLib.Research.ProximityGap.Frontier.LateEleven
