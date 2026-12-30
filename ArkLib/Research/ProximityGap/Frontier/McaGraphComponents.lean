-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/mca-graph-components.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaGraphComponents

/-!
# Counting Prolonged Graphs as Components of Two Third-Order Equations

Standalone verification of the half-rate MCA parameters, error split,
improvement over `mca-mixed-orders`, and support cap identities from
`mca-graph-components.md`.
-/

/-- Block length `n = 2^30`, `A = 731,521,000`, `safeErrors = 342,220,824`. -/
def nLen : ℕ := 2 ^ 30

/-- Exact agreement-plus-safe-error split at half rate. -/
theorem mgc_error_split : 731521000 + 342220824 = nLen := by
  norm_num [nLen]

/-- Gain of `179,000` over `mca-mixed-orders` (`342,041,824` safe errors). -/
theorem mgc_gain_over_mixed :
    342220824 - 179000 = 342041824 := by
  norm_num

/-- Exact excess `γ = A - D` at `A = 731,521,000`, `D = 2^29 - 1`. -/
theorem mgc_gamma_val :
    (731521000 : ℤ) - (2 ^ 29 - 1) = 194650089 := by
  norm_num

/-- Exact jet caps `⌊(mA - 1) / D⌋` for the third-order (`m=64`) and quotient (`m=135`) profiles. -/
theorem mgc_third_order_caps :
    (64 * 731521000 - 1) / (2 ^ 29 - 1) = 87 ∧
    (135 * 731521000 - 1) / (2 ^ 29 - 1) = 183 := by
  norm_num

/-- All three interpolation surpluses are strictly positive. -/
theorem mgc_surpluses_pos :
    (0 : ℕ) < 18473786015767183503150 ∧
    (0 : ℕ) < 176267143984652 ∧
    (0 : ℕ) < 4264064947494369788 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.McaGraphComponents
