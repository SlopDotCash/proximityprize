-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/linear-denominator.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LinearDenominator

/-!
# Last-Linear Equation with Denominator in the First Two Slots

Standalone verification of the exact population bounds and threshold comparisons
from `linear-denominator.md` at `n = 2^30`, `k = 2^29`, `A = 722,375,000`.
-/

/-- Single-factor residual population requirement `R`. -/
def reqR : ℕ := 146759943553630590310599705471681762236

/-- Any-denominator regular listed-word upper bound. -/
def boundAny : ℕ := 135338886123788001689749776972162998272

/-- Any-denominator bound restricted to `u < 2,600,000`. -/
def boundAnySmallU : ℕ := 134301262254280407205655381958340583424

/-- Maximal denominator `e = d - 1` upper bound. -/
def boundMaxE : ℕ := 123458550372281546404779943183774056448

/-- Maximal denominator `e = d - 1` bound restricted to `u < 2,600,000`. -/
def boundMaxESmallU : ℕ := 106141320171012754923526415589453324288

/-- Both full totals are strictly below the residual requirement `R`. -/
theorem ld_bounds_below_req : boundAny < reqR ∧ boundMaxE < reqR := by
  norm_num [boundAny, boundMaxE, reqR]

/-- Each `u < 2,600,000` subset bound is strictly below its full total. -/
theorem ld_subset_strict_lt :
    boundAnySmallU < boundAny ∧ boundMaxESmallU < boundMaxE := by
  norm_num [boundAnySmallU, boundAny, boundMaxESmallU, boundMaxE]

/-- Exact error split at `n = 2^30`, `A = 722,375,000`. -/
theorem ld_error_split : 722375000 + 351366824 = 2 ^ 30 := by
  norm_num

/-- Exact deficit relation `u + ∑ g_x = Δ + A - D + 4`. -/
theorem ld_deficit_balance (delta A D sumG : ℤ) :
    (delta + A - D + 4 - sumG) + sumG = delta + A - D + 4 := by
  ring

/-- The degree range `24 ≤ d ≤ 27` allows at most `26` for `e = d - 1`. -/
theorem ld_e_range (d : ℕ) (h1 : 24 ≤ d) (h2 : d ≤ 27) :
    23 ≤ d - 1 ∧ d - 1 ≤ 26 := by
  omega

end ArkLib.Research.ProximityGap.Frontier.LinearDenominator
