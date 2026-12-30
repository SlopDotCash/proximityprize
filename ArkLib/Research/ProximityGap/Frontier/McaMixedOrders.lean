-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/mca-mixed-orders.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaMixedOrders

/-!
# Third-Order Interpolant Lowering the Cost of an Order-Two Graph

Standalone verification of the half-rate MCA parameters, error split,
excess `γ`, and gain over `mca-shared-clip` from `mca-mixed-orders.md`.
-/

/-- Block length `n = 2^30`, `A = 731,700,000`, `safeErrors = 342,041,824`. -/
def nLen : ℕ := 2 ^ 30

/-- Exact agreement-plus-safe-error split at half rate. -/
theorem mmo_error_split : 731700000 + 342041824 = nLen := by
  norm_num [nLen]

/-- Gain of `105,350` over `mca-shared-clip`. -/
theorem mmo_gain_over_shared_clip :
    342041824 - 105350 = 341936474 := by
  norm_num

/-- Exact excess `γ = A - D` at `A = 731,700,000`, `D = 2^29 - 1`. -/
theorem mmo_gamma_val :
    (731700000 : ℤ) - (2 ^ 29 - 1) = 194829089 := by
  norm_num

/-- Primary cutoff ratio check: `6600 * A > 8992 * D`. -/
theorem mmo_primary_cutoff_pos :
    8992 * (2 ^ 29 - 1 : ℕ) < 6600 * 731700000 := by
  norm_num

/-- First-failure lower bound `342,041,825` strictly exceeds safe errors by `1`. -/
theorem mmo_first_failure_succ : 342041824 + 1 = 342041825 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.McaMixedOrders
