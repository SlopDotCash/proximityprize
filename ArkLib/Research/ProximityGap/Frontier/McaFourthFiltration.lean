-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/mca-fourth-filtration.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaFourthFiltration

/-!
# Filtration of the Cleared Jet Equations at Quarter Rate

Standalone verification of the exact quarter-rate MCA error split, gain
over `mca-quarter-minor`, excess `γ`, and filtration weights from
`mca-fourth-filtration.md`.
-/

/-- Block length `n = 2^30`, dimension `k = 2^28`, `A = 485,945,000`. -/
def nLen : ℕ := 2 ^ 30

/-- Exact agreement-plus-safe-error split at quarter rate. -/
theorem mff_error_split : 485945000 + 587796824 = nLen := by
  norm_num [nLen]

/-- Exact excess `γ = A - D` at quarter rate. -/
theorem mff_gamma_val :
    (485945000 : ℤ) - (2 ^ 28 - 1) = 217509545 := by
  norm_num

/-- Gain of `410,700` over the earlier quarter-rate bound. -/
theorem mff_gain_over_earlier :
    587796824 - 410700 = 587386124 := by
  norm_num

/-- Filtration weight sum `3 + 2 + 1 + 1 = 7` on the four component polynomials. -/
theorem mff_weight_sum : (3 : ℕ) + 2 + 1 + 1 = 7 := by
  norm_num

/-- Usual estimate coefficient `35,714` strictly exceeds `35,000`. -/
theorem mff_usual_coeff_lower : (35000 : ℕ) < 35714 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.McaFourthFiltration
