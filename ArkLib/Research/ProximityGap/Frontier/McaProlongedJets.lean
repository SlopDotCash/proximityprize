-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/mca-prolonged-jets.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaProlongedJets

/-!
# Counting Bad Challenges with One Additional Derivative

Standalone verification of the four-rate MCA agreement/error splits and
gains over shortened cuts from `mca-prolonged-jets.md`.
-/

/-- Block length `n = 2^30`. -/
def nLen : ℕ := 2 ^ 30

/-- Exact `A + (first_failure - 1) = 2^30` splits across all four rates. -/
theorem mpj_error_splits :
    733202552 + 340539272 = nLen ∧
    489941524 + 583800300 = nLen ∧
    327989645 + 745752179 = nLen ∧
    220596046 + 853145778 = nLen := by
  norm_num [nLen]

/-- First-failure lower bounds strictly exceed safe errors by `1` at every rate. -/
theorem mpj_first_failure_succ :
    340539272 + 1 = 340539273 ∧
    583800300 + 1 = 583800301 ∧
    745752179 + 1 = 745752180 ∧
    853145778 + 1 = 853145779 := by
  norm_num

/-- Gains over shortened cuts are strictly positive and increase monotonically (`1/2 -> 1/16`). -/
theorem mpj_gains_strict_inc :
    (247394 : ℕ) < 308867 ∧
    (308867 : ℕ) < 314628 ∧
    (314628 : ℕ) < 465268 := by
  norm_num

/-- Exact agreement excess `A - D` at all four rates. -/
theorem mpj_excess_values :
    (733202552 : ℤ) - (2 ^ 29 - 1) = 196331641 ∧
    (489941524 : ℤ) - (2 ^ 28 - 1) = 221506069 ∧
    (327989645 : ℤ) - (2 ^ 27 - 1) = 193771918 ∧
    (220596046 : ℤ) - (2 ^ 26 - 1) = 153487183 := by
  norm_num

/-- Earlier safe-error bounds recovered by subtracting reported gains. -/
theorem mpj_earlier_bounds :
    340539272 - 247394 = 340291878 ∧
    583800300 - 308867 = 583491433 ∧
    745752179 - 314628 = 745437551 ∧
    853145778 - 465268 = 852680510 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.McaProlongedJets
