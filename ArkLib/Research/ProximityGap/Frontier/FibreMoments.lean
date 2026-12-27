/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# FibreMoments

Standalone quadratic-moment and exact parameter checks from `fibre-moments.md`.
All statements are proved directly over `Nat` and `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.FibreMoments

/-- Parameters for `fibre-moments.md`: `n = 2^30`, `D = 2^29 - 1`, `A = 722298000`. -/
def n : ℕ := 2 ^ 30
def D : ℕ := 2 ^ 29 - 1
def A : ℕ := 722298000

/-- Advancing content order adds `M * (1 - x) >= 0` to the local quadratic certificate
for all `0 <= x <= 1` and `0 <= M`. -/
theorem content_advance_nonneg (M x : ℚ) (hM : 0 ≤ M) (hx : x ≤ 1) :
    0 ≤ M * (1 - x) := by
  exact mul_nonneg hM (by linarith)

/-- Full-state check count sum: `3581 + 7849 + 43 = 11473` across the three retained patterns. -/
theorem full_state_check_total :
    3581 + 7849 + 43 = 11473 := by
  norm_num

/-- Retained degree checks `d0 = r + sum(lambda_i * t_i)` for the three certificate rows:
`8 + (8 * 1 + 3 * 2) = 22`, `6 + (11 * 1 + 3 * 2) = 23`, and `4 + 5 * 4 = 24`. -/
theorem retained_degrees_exact :
    8 + (8 * 1 + 3 * 2) = 22 ∧
    6 + (11 * 1 + 3 * 2) = 23 ∧
    4 + 5 * 4 = 24 := by
  norm_num

/-- Section count sum across the three new schedules: `6 + 29 + 9 = 44`. -/
theorem schedule_section_total :
    6 + 29 + 9 = 44 := by
  norm_num

/-- For `t_i >= 1`, the diagonal column coefficient `2 * (t_i - 1)` is nonnegative and
satisfies `u + 2 * (t - 1) * z <= M * lam` implies `u <= M * lam` when `0 <= z`. -/
theorem height_column_slack (u z M lam : ℕ) (t : ℕ)
    (h : u + 2 * (t - 1) * z ≤ M * lam) : u ≤ M * lam := by
  omega

/-- Half-rate agreement check: `D < A < n` and `A - D = 185427089`. -/
theorem agreement_bounds :
    D < A ∧ A < n ∧ A - D = 185427089 := by
  decide

end ArkLib.Research.ProximityGap.Frontier.FibreMoments
