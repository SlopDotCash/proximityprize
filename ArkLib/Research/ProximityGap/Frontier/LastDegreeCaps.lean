-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/last-degree-caps.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LastDegreeCaps

/-!
# Keeping the Last Degree in the Deletion Count

Standalone verification of the rate-`1/16` parameters, agreement-error split,
and squarefree exceptional-product degree caps from `last-degree-caps.md`.
-/

/-- Block length `n = 2^30`. -/
def nLen : ℕ := 2 ^ 30

/-- Required agreements `A = 206,192,233`. -/
def hits : ℕ := 206192233

/-- Safe errors `867,549,591` (first failure at least `867,549,592`). -/
def safeErrors : ℕ := 867549591

/-- Exact agreement-plus-safe-error identity at `n = 2^30`. -/
theorem ldc_error_split : hits + safeErrors = nLen := by
  norm_num [hits, safeErrors, nLen]

/-- Squarefree product degree caps `(d_0, w_0, q_0) = (⌊6485/46⌋, ⌊3081/46⌋, ⌊454/46⌋)`. -/
theorem ldc_product_caps :
    6485 / 46 = 140 ∧ 3081 / 46 = 66 ∧ 454 / 46 = 9 := by
  norm_num

/-- Primary multiplicity bound: `ℓ = 46` times each cap does not exceed the primary support. -/
theorem ldc_cap_mul_le :
    46 * 140 ≤ 6485 ∧ 46 * 66 ≤ 3081 ∧ 46 * 9 ≤ 454 := by
  norm_num

/-- Primary strict cutoff `L_4 = 2148 * A - 45 * (A - D) - 4907602` (contact margin `4907602`). -/
theorem ldc_primary_cutoff :
    (2148 : ℤ) * 206192233 - 45 * (206192233 - (2 ^ 26 - 1)) - 4907602 = 436637257232 := by
  norm_num

/-- Auxiliary support strictly dominates the primary support in every coordinate. -/
theorem ldc_aux_gt_primary :
    (2148 : ℕ) < 16200 ∧
    (3081 : ℕ) < 23164 ∧
    (6485 : ℕ) < 49774 ∧
    (454 : ℕ) < 3201 ∧
    (2659 : ℕ) < 20662 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.LastDegreeCaps
