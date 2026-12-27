/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyTwoDirections

Standalone exponent and trace-identity checks from `paley-two-directions.md`.
All statements are proved directly over `Nat` and `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyTwoDirections

/-- Exponent comparison in (5): with `S <= p^(7*eps/8)`, `M * R >= p^(2*eps)`, and
`delta = eps / (12 * r)`, the exponent `(7*eps/8 - 2*eps) / (4*r)` equals
`-9 * eps / (32 * r) <= -3 * delta`. -/
theorem operator_norm_exponent (eps r : ℚ) (he : 0 < eps) (hr : 0 < r) :
    (7 * eps / 8 - 2 * eps) / (4 * r) = -9 * eps / (32 * r) ∧
    -9 * eps / (32 * r) ≤ -3 * (eps / (12 * r)) := by
  constructor
  · field_simp [ne_of_gt hr]; ring
  · have hpos : 0 < r := hr
    have hdiff : -3 * (eps / (12 * r)) - (-9 * eps / (32 * r)) = eps / (32 * r) := by
      field_simp [ne_of_gt hpos]; ring
    have hnn : 0 ≤ eps / (32 * r) := div_nonneg (le_of_lt he) (by linarith)
    linarith

/-- Markov failure-probability exponent in (3): `2 * (eps / 3) - 7 * eps / 8 = -5 * eps / 24`. -/
theorem markov_failure_exponent (eps : ℚ) :
    2 * (eps / 3) - 7 * eps / 8 = -5 * eps / 24 := by
  ring

/-- Exception-term suppression check: with `H = p^(eps/3)` and `r >= 5 / eps`,
`r * (eps / 3) >= 5 / 3`. -/
theorem exceptional_term_exponent (eps r : ℚ) (he : 0 < eps) (hr : 5 / eps ≤ r) :
    5 / 3 ≤ r * (eps / 3) := by
  have h1 : 5 ≤ r * eps := by
    rwa [div_le_iff₀ he] at hr
  linarith

/-- Exact repeated-index subtraction in the fourth-trace formula:
`M * n * (M + n - 1)` splits into repeated rows, repeated columns, minus their intersection. -/
theorem fourth_trace_repeats (M n : ℕ) (hM : 1 ≤ M) (hn : 1 ≤ n) :
    M * n ^ 2 + M ^ 2 * n - M * n = M * n * (M + n - 1) := by
  have hle1 : M * n ≤ M * n ^ 2 := by
    rw [pow_two, ← mul_assoc]
    exact Nat.le_mul_of_pos_right (M * n) hn
  have hle : M * n ≤ M * n ^ 2 + M ^ 2 * n := le_trans hle1 (Nat.le_add_right _ _)
  have hmn : 1 ≤ M + n := by omega
  zify [hmn, hle]
  ring

/-- Replay test-case count sum across the three verification groups. -/
theorem replay_case_total :
    374280 + 75112 + 16368 = 465760 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.PaleyTwoDirections
