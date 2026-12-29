-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/isolated-low.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.IsolatedLow

/-!
# Isolated Solutions on Factors at Low Rates

Standalone verification of the exact rate-`1/8` and rate-`1/16` parameter tables,
error splits, and contact-margin identities from `isolated-low.md`.
-/

/-- Block length `n = 2^30`. -/
def nLen : ℕ := 2 ^ 30

/-- Exact agreement-plus-safe-error identity at rate `1/8`. -/
theorem il_rate8_split : 311056383 + 762685441 = nLen := by
  norm_num [nLen]

/-- Exact agreement-plus-safe-error identity at rate `1/16`. -/
theorem il_rate16_split : 204768720 + 868973104 = nLen := by
  norm_num [nLen]

/-- Rate `1/8` strict cutoff `L_4 = 2352 * A - 29 * (A - D) - 1103` (contact margin `1103`). -/
theorem il_rate8_cutoff :
    (2352 : ℤ) * 311056383 - 29 * (311056383 - (2 ^ 27 - 1)) - 1103 = 726476290689 := by
  norm_num

/-- Rate `1/16` strict cutoff `L_4 = 1962 * A - 21 * (A - D) - 1845` (contact margin `1845`). -/
theorem il_rate16_cutoff :
    (1962 : ℤ) * 204768720 - 21 * (204768720 - (2 ^ 26 - 1)) - 1845 = 398865369798 := by
  norm_num

/-- The threshold parameter `θ = 2γ - 1` satisfies `θ + 1 = 2 * (A - D + 4)`. -/
theorem il_theta_identity (A D : ℤ) :
    (2 * (A - D + 4) - 1) + 1 = 2 * (A - D + 4) := by
  ring

end ArkLib.Research.ProximityGap.Frontier.IsolatedLow
