-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/kernel-common-factor.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.KernelCommonFactor

/-!
# Two Independent Equations Can Share the Highest Jet

Standalone arithmetic and degree-bound verification for the dyadic family
from `kernel-common-factor.md` (`n = 4t`, `t ≥ 17`, `k = t`, `D = t - 1`).
-/

/-- The cutoff range `7t < 4A ≤ 8t - 16` is nonempty whenever `t ≥ 17`. -/
theorem kcf_range_nonempty (t : ℕ) (ht : 17 ≤ t) :
    7 * t + 1 ≤ 8 * t - 16 := by
  omega

/-- At `n = 2^30` (`t = 2^28`), `A = 469,762,049` is the smallest integer with `4A > 7t`. -/
theorem kcf_prod_lower :
    7 * (2 ^ 28 : ℕ) < 4 * 469762049 ∧ 4 * 469762048 ≤ 7 * (2 ^ 28 : ℕ) := by
  norm_num

/-- At `n = 2^30` (`t = 2^28`), `A = 536,870,908` is the largest integer with `4A ≤ 8t - 16`. -/
theorem kcf_prod_upper :
    4 * 536870908 = 8 * (2 ^ 28 : ℕ) - 16 := by
  norm_num

/-- Coarse degree of the two cofactors `G(X^{2t} - Y)` and `G(1 - Y^2)` fits in `7t`. -/
theorem kcf_cofactor_degree (t : ℕ) :
    5 * t + 2 * t = 7 * t := by
  ring

/-- Algebraic contact identity modulo `T^3`:
`J * (4α^2 - 8αβ) - 8tαβ + 16tβ^2 = 0` when `α = 2tT` and `β = TJ`. -/
theorem kcf_contact_mod_T3 {R : Type*} [CommRing R] (t T J : R) :
    let α := 2 * t * T
    let β := T * J
    J * (4 * α ^ 2 - 8 * α * β) - 8 * t * α * β + 16 * t * β ^ 2 = 0 := by
  dsimp
  ring

end ArkLib.Research.ProximityGap.Frontier.KernelCommonFactor
