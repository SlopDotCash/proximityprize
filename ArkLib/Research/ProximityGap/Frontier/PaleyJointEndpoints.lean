/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyJointEndpoints

Standalone exponent and Euler-characteristic checks from `paley-joint-endpoints.md`.
All statements are proved directly over `Nat` and `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyJointEndpoints

/-- Cross-ratio size threshold check: in `J / (p^2 * tau^(15/2))` with `J = m^4` and
`tau = (J / p^2)^(2/15)`, we have `(15/2) * (2/15) = 1`. -/
theorem tau_first_branch_exponent :
    ((15 : ℚ) / 2) * (2 / 15) = 1 ∧ ((3 : ℚ) / 2) * (2 / 3) = 1 := by
  norm_num

/-- Threshold ratios: `(23 / 30) / (38 / 15) = 23 / 76` and `(3 / 2) / (14 / 3) = 9 / 28`. -/
theorem first_threshold_ratio :
    (23 : ℚ) / 30 / (38 / 15) = 23 / 76 ∧
    (3 : ℚ) / 2 / (14 / 3) = 9 / 28 := by
  norm_num

/-- Comparing the two threshold exponents: `9 / 28 < 77 / 228` and `9 / 28 < 7 / 20`,
and `23 / 76 < 9 / 28`. -/
theorem exponent_improvements :
    (23 : ℚ) / 76 < 9 / 28 ∧ (9 : ℚ) / 28 < 77 / 228 ∧ (9 : ℚ) / 28 < 7 / 20 := by
  norm_num

/-- Second-branch `m`-exponent for `p / (m^2 * T)` with `T = (m^4 / p^(3/2))^(2/3)`:
`1/2 - (2/3) * (4 * a - 3/2) - 2 * a = 3/2 - (14/3) * a`, with root `a = 9 / 28`. -/
theorem second_branch_exponent (a : ℚ) :
    1 / 2 - (2 / 3) * (4 * a - 3 / 2) - 2 * a = 3 / 2 - 14 / 3 * a := by
  ring

/-- Grothendieck-Ogg-Shafarevich Euler characteristic magnitude on `P^1` minus 4 punctures:
`(4 - 2) * R = 2 * R`. -/
theorem tame_euler_char_four_punctures (R : ℕ) :
    (4 - 2) * R = 2 * R := by
  norm_num

/-- Product rank of four symmetric powers `Sym^{2 j_i}` is positive for all `j_i : Nat`. -/
theorem tensor_rank_pos (j1 j2 j3 j4 : ℕ) :
    1 ≤ (2 * j1 + 1) * (2 * j2 + 1) * (2 * j3 + 1) * (2 * j4 + 1) := by
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

end ArkLib.Research.ProximityGap.Frontier.PaleyJointEndpoints
