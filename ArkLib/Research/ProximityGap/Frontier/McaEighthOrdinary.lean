-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/mca-eighth-ordinary.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaEighthOrdinary

/-!
# Eighth-Rate Ordinary MCA Bounds and Local Orders

Standalone verification of the eighth-rate parameters, weighted-index
assignments, and BLS scalar budget from `mca-eighth-ordinary.md`.
-/

/-- Block length `n = 2^30`, eighth-rate `D = 2^27 - 1`. -/
theorem meo_params :
    (2 : ℕ) ^ 30 = 8 * 2 ^ 27 ∧ (2 : ℕ) ^ 27 - 1 = 134217727 := by
  norm_num

/-- Weighted indices of `v, u, w` are `1, 2, 3`;
checking `Q = [vuw]f`, `R = [u^3]f`, `C = [uw]f`. -/
theorem meo_monomial_weights :
    1 + 2 + 3 = 6 ∧ 3 * 2 = 6 ∧ 2 + 3 = 5 := by
  norm_num

/-- Degree in `(u, w)` checked by `j + 2 * ℓ = 3` admits `(j, ℓ) = (3, 0)` or `(1, 1)`. -/
theorem meo_uw_solutions (j l : ℕ) (h : j + 2 * l = 3) :
    (j = 3 ∧ l = 0) ∨ (j = 1 ∧ l = 1) := by
  omega

/-- BLS scalar budget `B` strictly exceeds `2^126` and is strictly below `2^128`. -/
theorem meo_budget_range :
    2 ^ 126 < (154095187621958656428822154526901524485 : ℕ) ∧
    (154095187621958656428822154526901524485 : ℕ) < 2 ^ 128 := by
  norm_num

/-- Exponent of `w` in `[w^2]f` gives weighted index `2 * 3 = 6`. -/
theorem meo_w2_weight : 2 * 3 = 6 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.McaEighthOrdinary
