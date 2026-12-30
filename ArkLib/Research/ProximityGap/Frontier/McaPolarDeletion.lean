-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/mca-polar-deletion.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaPolarDeletion

/-!
# Repeating the Polar Count After Deleting Regular Assignments

Standalone verification of the exact half-rate parameters, error split,
gain over `mca-polar-compression`, and primary support inequalities from
`mca-polar-deletion.md`.
-/

/-- Block length `n = 2^30`, `k = 2^29`, `D = k - 1`, `A = 727,650,000`. -/
def nLen : ℕ := 2 ^ 30

/-- Exact agreement-plus-safe-error split at half rate. -/
theorem mpd_error_split : 727650000 + 346091824 = nLen := by
  norm_num [nLen]

/-- Exact excess `γ = A - D = 190,779,089`. -/
theorem mpd_gamma_val :
    (727650000 : ℤ) - (2 ^ 29 - 1) = 190779089 := by
  norm_num

/-- Gain of `40,000` over the first compression argument (`346,051,824`). -/
theorem mpd_gain_over_first :
    346091824 - 40000 = 346051824 := by
  norm_num

/-- Primary jet cap check: `⌊(177 * A - 1) / D⌋ = 239`. -/
theorem mpd_primary_jet_cap :
    (177 * 727650000 - 1) / (2 ^ 29 - 1) = 239 := by
  norm_num

/-- Primary index and ceiling bound: `t + 2⌈x/2⌉ ≤ 301` when `t ≤ 239` and `x ≤ 62`. -/
theorem mpd_primary_extra_cap (t x : ℕ) (ht : t ≤ 239) (hx : x ≤ 62) :
    t + 2 * ((x + 1) / 2) ≤ 301 := by
  omega

end ArkLib.Research.ProximityGap.Frontier.McaPolarDeletion
