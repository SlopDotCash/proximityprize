-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/locator-product-rank.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LocatorProductRank

/-!
# Product Rank at Combined Dimension 132

Standalone verification of the `r + s = 132` split range, balanced-split
product-relation count, and half-rate parameters from `locator-product-rank.md`.
-/

/-- Balanced split `(r, s) = (66, 66)`: `66 * 67 = 4422` basis products and `4219` relations. -/
theorem lpr_balanced_relations :
    66 + 66 = 132 ∧
    66 * (66 + 1) = 4422 ∧
    4422 - 203 = 4219 := by
  norm_num

/-- At `r + s = 132` and `60 ≤ r ≤ 72`, `s` lies in `[60, 72]`. -/
theorem lpr_split_range (r s : ℕ) (hsum : r + s = 132) (hlo : 60 ≤ r) (hhi : r ≤ 72) :
    60 ≤ s ∧ s ≤ 72 := by
  omega

/-- Product-space dimension `P` in `[133, 203]` satisfies `P > r + s` and `203 - P ≥ 0`. -/
theorem lpr_P_bounds (P : ℕ) (hlo : 133 ≤ P) (hhi : P ≤ 203) :
    132 < P ∧ P ≤ 203 := by
  omega

/-- For any `r, s ≥ 0` with `r + s = 132` and `P ≤ 203`, at least `r*(s+1) - 203` relations hold. -/
theorem lpr_relation_count (r s P : ℕ) (hP : P ≤ 203) (hdim : P ≤ r * (s + 1)) :
    r * (s + 1) - 203 ≤ r * (s + 1) - P := by
  omega

/-- Exact half-rate error and excess identity at `A = 549,453,955`. -/
theorem lpr_half_params :
    (2 ^ 30 : ℕ) - 549453955 = 524287869 ∧
    (549453955 : ℕ) - (2 ^ 29 - 1) = 12583044 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.LocatorProductRank
