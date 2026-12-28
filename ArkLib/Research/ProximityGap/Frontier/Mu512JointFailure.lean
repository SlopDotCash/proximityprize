/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# First Dyadic Failure of Joint Locator Transfer at 512 Roots

Exact pullback-degree checks, the cubic distance-certificate expansion,
and pigeonhole distance bounds from `mu512-joint-failure.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.Mu512JointFailure

/-- Exact pullback degrees from order `512` to length `2^30` via `X^(2^21)`:
`121 * 2^21 = 253755392`, `116 * 2^21 = 243269632`, and two full fibers
total `2 * 2^21 = 4194304`. -/
theorem pullback_degrees_and_fibers :
    121 * (2 : ℕ) ^ 21 = 253755392 ∧
      116 * (2 : ℕ) ^ 21 = 243269632 ∧
      2 * (2 : ℕ) ^ 21 = 4194304 := by
  norm_num

/-- Exact algebraic expansion of the cubic distance polynomial at `h = 128`:
`(t - 22) * (t + 23)^2 = t * (t^2 - 510) + 27 * t + 24 * (t^2 - 510) + 602`. -/
theorem cubic_krawtchouk_expansion (t : ℤ) :
    (t - 22) * (t + 23) ^ 2 =
      t * (t ^ 2 - 510) + 27 * t + 24 * (t ^ 2 - 510) + 602 := by
  ring

/-- Diagonal value `f(510) = 138635432`, and the resulting code-size upper
bound `M <= floor(138635432 / 602) = 230291 < 608830`. -/
theorem h128_code_size_bound :
    ((510 : ℤ) - 22) * (510 + 23) ^ 2 = 138635432 ∧
      (138635432 : ℕ) / 602 = 230291 ∧
      230291 < 608830 := by
  norm_num

/-- For `h = 64`, the fiber lower bound `142410130` exceeds the degree-seven
Delsarte floor `123094846`, forcing an even distance `d <= 232` (reduced
locator degree at most `232 / 2 = 116`). -/
theorem h64_distance_beats_floor :
    123094846 < (142410130 : ℕ) ∧ (232 : ℕ) / 2 = 116 ∧ (242 : ℕ) / 2 = 121 := by
  norm_num

/-- For `t = 510 - 2 * d` and `244 <= d <= 510`, we have `t <= 22` and
therefore `(t - 22) * (t + 23)^2 <= 0`. -/
theorem cubic_nonpos_on_high_distance {d : ℕ} (hd : 244 ≤ d) :
    let t : ℤ := 510 - 2 * (d : ℤ)
    (t - 22) * (t + 23) ^ 2 ≤ 0 := by
  dsimp
  have h1 : (510 : ℤ) - 2 * (d : ℤ) - 22 ≤ 0 := by omega
  have h2 : 0 ≤ ((510 : ℤ) - 2 * (d : ℤ) + 23) ^ 2 := sq_nonneg _
  exact mul_nonpos_of_nonpos_of_nonneg h1 h2

end ArkLib.Research.ProximityGap.Frontier.Mu512JointFailure
