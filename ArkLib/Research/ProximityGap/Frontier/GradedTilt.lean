/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Graded Tilt

Exact half- and quarter-rate graded-tilt agreement tables, safe error counts,
and quotient-support monotonicity from
`docs/research/proximity-gap/graded-tilt.md`.

Main results:
- `gt_half_table`: exact half-rate identity `A + E = 2^30`, `E + 1 = 349847039`,
  and positive gain `9639`.
- `gt_quarter_table`: exact quarter-rate identity `A + E = 2^30`,
  `E + 1 = 598215732`, and positive gain `368`.
- `gt_quotient_monotone`: any lower bound `mu0 <= mu` relaxes the graded cap
  `C - i * mu <= C - i * mu0` in truncated natural subtraction.
- `gt_step_caps_antitone`: each shifted cap `(v - i*d, W - i*w, c - i*q)` is
  antitone in the step index `i`.
- `gt_additivity_lower`: if `mu0_1 <= mu_1` and `mu0_2 <= mu_2`, then
  `mu0_1 + mu0_2 <= mu_1 + mu_2`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate graded-tilt table row at `n = 2^30`. -/
theorem gt_half_table :
    723894786 + 349847038 = (2 ^ 30 : ℕ) ∧
    349847038 + 1 = 349847039 ∧ (0 : ℕ) < 9639 := by
  norm_num

/-- Exact quarter-rate graded-tilt table row at `n = 2^30`. -/
theorem gt_quarter_table :
    475526093 + 598215731 = (2 ^ 30 : ℕ) ∧
    598215731 + 1 = 598215732 ∧ (0 : ℕ) < 368 := by
  norm_num

/-- Lower bound `mu0 <= mu` enlarges the quotient graded cap `C - i*mu <= C - i*mu0`. -/
theorem gt_quotient_monotone (C i mu0 mu : ℕ) (h : mu0 ≤ mu) :
    C - i * mu ≤ C - i * mu0 := by
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left i h) C

/-- All three ungraded quotient caps are antitone in the step index `i`. -/
theorem gt_step_caps_antitone (v W c d w q i : ℕ) :
    v - (i + 1) * d ≤ v - i * d ∧
    W - (i + 1) * w ≤ W - i * w ∧
    c - (i + 1) * q ≤ c - i * q := by
  refine ⟨Nat.sub_le_sub_left ?_ v, Nat.sub_le_sub_left ?_ W, Nat.sub_le_sub_left ?_ c⟩ <;>
    exact Nat.mul_le_mul_right _ (Nat.le_succ i)

/-- Additivity of certified grade lower bounds under product formation. -/
theorem gt_additivity_lower (m1 m2 mu1 mu2 : ℕ) (h1 : m1 ≤ mu1) (h2 : m2 ≤ mu2) :
    m1 + m2 ≤ mu1 + mu2 := by
  omega

end ArkLib.Research.ProximityGap.Frontier
