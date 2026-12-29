-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/leading-misses.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LeadingMisses

/-!
# Leading Coefficients at Missed High Sites

Standalone verification of the grading bounds, additivity, and miss-count
table from `leading-misses.md` at `n = 2^30`, `D = 2^29 - 1`, `A = 722,000,000`.
-/

/-- Block length `n = 2^30` and agreement count `A = 722,000,000`. -/
theorem lm_error_split : 722000000 + 351741824 = 2 ^ 30 := by
  norm_num

/-- Total misses outside `A = 722,000,000` chosen hits bound every table entry. -/
theorem lm_high_miss_bounds :
    (196036912 : ℕ) ≤ 351741824 ∧
    (57416175 : ℕ) ≤ 351741824 ∧
    (88278020 : ℕ) ≤ 351741824 := by
  norm_num

/-- From `g_a ≤ σ + v + 2u` and `0 ≤ u`, we obtain `g_a - σ - v ≤ 2u`. -/
theorem lm_order_lower (ga sigma v u : ℤ) (h : ga ≤ sigma + v + 2 * u) :
    ga - sigma - v ≤ 2 * u := by
  linarith

/-- Additivity of `σ + v` on products: `q = 1` (`≥ 5`) and `q = 2` (`≥ 10`)
yield `q = 3` (`≥ 15`). -/
theorem lm_split_cubic_sum (s1 v1 s2 v2 : ℤ) (h1 : 5 ≤ s1 + v1) (h2 : 10 ≤ s2 + v2) :
    15 ≤ (s1 + s2) + (v1 + v2) := by
  linarith

/-- For `q = 3, w = 17`, `v = w - 4q = 5`, so `d ≥ 18 - v = 13`. -/
theorem lm_cubic_v_and_d :
    (17 : ℤ) - 4 * 3 = 5 ∧ (18 : ℤ) - (17 - 4 * 3) = 13 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.LeadingMisses
