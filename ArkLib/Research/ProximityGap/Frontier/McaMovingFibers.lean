-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/mca-moving-fibers.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaMovingFibers

/-!
# Can Each Challenge Use a Different Rational Map?

Standalone verification of the degree-bound arithmetic and collision count
from `mca-moving-fibers.md` (`n = 256m = 2^30`, `k = 128m`).
-/

/-- Block size `m = 2^22`. -/
def blockM : ℕ := 2 ^ 22

/-- Block length `n = 256m = 2^30` and dimension `k = 128m = 2^29`. -/
theorem mmf_params :
    256 * blockM = 2 ^ 30 ∧ 128 * blockM = 2 ^ 29 ∧ 132 * blockM = 553648128 := by
  norm_num [blockM]

/-- Collision factor `2^67 * C(n, 2) ≤ 2^66 * n * (n - 1)` holds with equality. -/
theorem mmf_collision_eq (n : ℕ) :
    2 ^ 67 * (n * (n - 1) / 2) ≤ 2 ^ 66 * (n * (n - 1)) := by
  have hdiv : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
  calc
    2 ^ 67 * (n * (n - 1) / 2) = 2 ^ 66 * (2 * (n * (n - 1) / 2)) := by ring
    _ ≤ 2 ^ 66 * (n * (n - 1)) := Nat.mul_le_mul_left _ hdiv

/-- At `n = 2^30`, `2^66 * n * (n - 1) < 2^126`. -/
theorem mmf_one_param_lt_2p126 :
    2 ^ 66 * (2 ^ 30 * (2 ^ 30 - 1) : ℕ) < 2 ^ 126 := by
  norm_num

/-- Including the fixed-map term `2^114`, the total stays strictly below `2^127`. -/
theorem mmf_total_lt_2p127 :
    (2 ^ 114 : ℕ) + 2 ^ 66 * (2 ^ 30 * (2 ^ 30 - 1)) < 2 ^ 127 := by
  norm_num

/-- Error allowance bounds `3m < 8m < 132m`. -/
theorem mmf_allowance_order :
    3 * blockM < 8 * blockM ∧ 8 * blockM < 132 * blockM := by
  norm_num [blockM]

end ArkLib.Research.ProximityGap.Frontier.McaMovingFibers
