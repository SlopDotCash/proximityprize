/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# McaScalarPencil

Standalone algebraic and parameter-bound checks from `mca-scalar-pencil.md`.
All statements are proved directly over `Nat` and `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaScalarPencil

/-- Algebraic identity for the variance bracket in the joint root/hit/empty-column cost:
`beta * (1 - s)^2 + gamma * s^2 + (beta * (1 - s) - gamma * s)^2 / (n - beta - gamma)`
equals `beta + (t0 - beta)^2 / (n - beta - gamma) - t0^2 / n` when `s = t0 / n`. -/
theorem variance_bracket_identity (n t0 beta gamma : ℚ)
    (hn : n ≠ 0) (hd : n - beta - gamma ≠ 0) :
    let s := t0 / n
    beta * (1 - s) ^ 2 + gamma * s ^ 2 +
      (beta * (1 - s) - gamma * s) ^ 2 / (n - beta - gamma)
    = beta + (t0 - beta) ^ 2 / (n - beta - gamma) - t0 ^ 2 / n := by
  dsimp only
  field_simp [hn, hd]
  ring

/-- Candidate dimension bound after a fresh pivot: if `u <= 7`, then `u + 2 <= 9` before
and `u + 1 <= 8` afterward. -/
theorem candidate_dim_caps (u : ℕ) (hu : u ≤ 7) :
    u + 2 ≤ 9 ∧ u + 1 ≤ 8 := by
  omega

/-- Reduced agreement count after primitive reduction: `t - beta - gamma - u <= t - beta`. -/
theorem reduced_agreement_le (t beta gamma u : ℕ) :
    t - beta - gamma - u ≤ t - beta := by
  omega

/-- Multiplier degree bound in the outsider exclusion:
`(u + beta) + r = d` when `u = d - r - beta`. -/
theorem multiplier_degree_exact (d r beta : ℕ) (h : r + beta ≤ d) :
    (d - r - beta + beta) + r = d := by
  omega

/-- Mean-surplus ceiling floors from the BLS table: `Delta / R` caps of `2.008, 8.345, 5.872,
24.097` imply failure at agreement counts `t0 + 3, t0 + 9, t0 + 6, t0 + 25` respectively. -/
theorem surplus_integer_ceilings :
    (2008 : ℚ) / 1000 < 3 ∧
    (8345 : ℚ) / 1000 < 9 ∧
    (5872 : ℚ) / 1000 < 6 ∧
    (24097 : ℚ) / 1000 < 25 := by
  norm_num

/-- Nonnegative box bound: `u + beta * (1 - s)^2 + gamma * s^2 < 8` implies `u < 8`
whenever `0 <= beta` and `0 <= gamma`. -/
theorem u_cap_from_joint_bound (u beta gamma s : ℚ)
    (hb : 0 ≤ beta) (hg : 0 ≤ gamma)
    (h : u + beta * (1 - s) ^ 2 + gamma * s ^ 2 < 8) :
    u < 8 := by
  have h1 : 0 ≤ beta * (1 - s) ^ 2 := mul_nonneg hb (sq_nonneg _)
  have h2 : 0 ≤ gamma * s ^ 2 := mul_nonneg hg (sq_nonneg _)
  linarith

end ArkLib.Research.ProximityGap.Frontier.McaScalarPencil
