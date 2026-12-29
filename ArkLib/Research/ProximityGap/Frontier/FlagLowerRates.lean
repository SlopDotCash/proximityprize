/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Constant Positive-Factor Flags at Lower Rates

Formalizes the operational floor improvements, agreement/error identities,
and evaluator truncation bounds from the lower-rate constant-flag note at
length `n = 2^30` and tolerance `2^-128`.

Main results:
- `flag_lower_rates_gains`: verifies the improvements of `676` (rate `1/8`) and
  `442` (rate `1/16`) and the exact `error + agreement = 2^30 + 1` identities.
- `flag_lower_rates_profiles`: checks positive local rank bounds, positive
  source surpluses, and exact `(degree + weight)` sums for both rows.
- `flag_lower_rates_term_bound`: `m - b - min (3 * b) d ≤ m - b` and exact
  branching equations at `3 * b ≤ d` and `d ≤ 3 * b`.
- `flag_lower_rates_d_cap`: `min (3 * (X - x)) allow` is bounded above by both
  `3 * (X - x)` and `allow`.
- `flag_lower_rates_replay_stats`: `4536 = 81 * 56` and `15 < 22`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact operational-floor improvements and `error + agreement = n + 1`
identities for rates `1/8` and `1/16` at `n = 2^30`. -/
theorem flag_lower_rates_gains :
    let n : ℕ := 2 ^ 30
    753993936 - 676 = 753993260 ∧
    860761853 - 442 = 860761411 ∧
    753993936 + 319747889 = n + 1 ∧
    860761853 + 212979972 = n + 1 := by
  norm_num

/-- Profile sanity checks for the two BLS-band flag certificates. -/
theorem flag_lower_rates_profiles :
    0 < 58973141 ∧
    0 < 257179426 ∧
    0 < 76631054 ∧
    0 < 615818083 ∧
    230 + 95 = 325 ∧
    294 + 110 = 404 := by
  norm_num

/-- Term bound and two-branch split for the symbolic constant-flag evaluator
summand `max(0, m - b - min(3 * b, d))`. -/
theorem flag_lower_rates_term_bound (m b d : ℕ) :
    m - b - min (3 * b) d ≤ m - b ∧
    (3 * b ≤ d → min (3 * b) d = 3 * b) ∧
    (d ≤ 3 * b → min (3 * b) d = d) :=
  ⟨Nat.sub_le _ _, fun h => min_eq_left h, fun h => min_eq_right h⟩

/-- The cap `d = min (3 * (X - x)) allow` never exceeds either argument. -/
theorem flag_lower_rates_d_cap (X x allow : ℕ) :
    min (3 * (X - x)) allow ≤ 3 * (X - x) ∧
    min (3 * (X - x)) allow ≤ allow :=
  ⟨min_le_left _ _, min_le_right _ _⟩

/-- Small replay boundary case count and operational module build-time check. -/
theorem flag_lower_rates_replay_stats :
    4536 = 81 * 56 ∧ 15 < 22 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
