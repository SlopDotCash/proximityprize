-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/linear-mca-occupancy.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LinearMcaOccupancy

/-!
# Linear MCA Bound Beyond Johnson at Three Rates

Standalone verification of the `s^2 < R` beyond-Johnson condition and
the `2^55` certified-bound ceiling across all three rates from
`linear-mca-occupancy.md`.
-/

/-- Rate `1/2`: `s = 181/256` satisfies `s^2 < 1/2`. -/
theorem lmo_beyond_johnson_half :
    (181 : ℕ) ^ 2 * 2 < 256 ^ 2 := by
  norm_num

/-- Rate `1/8`: `s = 3533/10000` satisfies `s^2 < 1/8`. -/
theorem lmo_beyond_johnson_eighth :
    (3533 : ℕ) ^ 2 * 8 < 10000 ^ 2 := by
  norm_num

/-- Rate `1/16`: `s = 2499/10000` satisfies `s^2 < 1/16`. -/
theorem lmo_beyond_johnson_sixteenth :
    (2499 : ℕ) ^ 2 * 16 < 10000 ^ 2 := by
  norm_num

/-- All three certified bounds divided by `n` are strictly below `2^55`. -/
theorem lmo_bounds_lt_2p55 :
    (25638900051791644 : ℕ) < 2 ^ 55 ∧
    (6394123518113248 : ℕ) < 2 ^ 55 ∧
    (3201182730542808 : ℕ) < 2 ^ 55 := by
  norm_num

/-- Field-size target at `n = 2^30`: `2^55 * 2^30 * 2^128 = 2^213`. -/
theorem lmo_field_size_exp : (2 : ℕ) ^ 55 * 2 ^ 30 * 2 ^ 128 = 2 ^ 213 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.LinearMcaOccupancy
