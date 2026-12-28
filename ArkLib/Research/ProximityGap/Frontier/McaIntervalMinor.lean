/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Eighth-Rate MCA Interval Minor Parameters

Core arithmetic identities and inequalities from `mca-interval-minor.md`.
All statements are exact rational or integer checks matching the paper's
parameters at `n = 2^30`, `k = n / 8`, `D = k - 1`, and `A = 322235000`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.McaIntervalMinor

/-- For nonnegative integers `i, j, l` with `i + 2j + 3l <= 6` and `l <= 1`,
integrality forces `j + 2l <= 3`. -/
theorem jet_weight_bound {i j l : ℕ} (hidx : i + 2 * j + 3 * l ≤ 6) (hl : l ≤ 1) :
    j + 2 * l ≤ 3 := by
  omega

/-- Agreement count `A = 322235000` and safe error count `751506824` partition
the grid length `n = 2^30`. -/
theorem agreement_error_partition :
    322235000 + 751506824 = (2 : ℕ) ^ 30 := by
  norm_num

/-- At `n = 2^30`, `k = n / 8`, `D = k - 1`, the extended upper weighted-degree
endpoint is `T = floor(53 * D / 4) = 1778384882`. -/
theorem extended_endpoint_value :
    (53 * ((2 : ℕ) ^ 30 / 8 - 1)) / 4 = 1778384882 := by
  norm_num

/-- The signed-minor inequality numerator splits cleanly into the `b_0` linear
slope term, the reduced jet term, and the evaluation-order penalty. -/
theorem signed_minor_split (b0 m iota b A delta eta Np D J Jp n lam : ℤ) :
    b0 * ((m + iota * b) * A - iota * (delta + eta)) + Np * delta - D * (J - Jp) - n * lam =
      b0 * (m + iota * b) * A - b0 * iota * (delta + eta) +
        Np * delta - D * (J - Jp) - n * lam := by
  ring

/-- The two `z = 2` capped parameters for `E1`/`E6` and `E3x` stay below `W`
and match the stated floors `59W / 100` and `55W / 100`. -/
theorem z2_cap_ordering {W : ℕ} :
    (5 * W) / 10 ≤ (55 * W) / 100 ∧ (55 * W) / 100 ≤ (59 * W) / 100 := by
  constructor <;> omega

/-- The larger of the Ordinary and Reserved row sums is strictly below the
stated BLS target budget by `767811569403317215751958779738282474`. -/
theorem row_sum_budget_margin :
    let ord := (12087928256836413157122808160407665761 : ℕ) +
      141239447795718926055947387586755576250
    let res := (10105359028214811531353811814184008801 : ℕ) +
      142987138309268296484434792757907077414
    res ≤ ord ∧ ord + 767811569403317215751958779738282474 =
      (154095187621958656428822154526901524485 : ℕ) := by
  dsimp
  norm_num

end ArkLib.Research.ProximityGap.Frontier.McaIntervalMinor
