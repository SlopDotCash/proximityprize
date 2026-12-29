-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/list-moving-sites.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListMovingSites

/-!
# What Has to Break When the Sites Move?

Standalone verification of the four-rate agreement, codimension, and
differential-closure population table from `list-moving-sites.md`.
-/

/-- Block length `n = 2^30`. -/
def nLen : ℕ := 2 ^ 30

/-- Exact agreement-plus-error splits across all four rates. -/
theorem lms_error_splits :
    549453858 + 524287966 = nLen ∧
    278921216 + 794820608 = nLen ∧
    142606336 + 931135488 = nLen ∧
    71303168 + 1002438656 = nLen := by
  norm_num [nLen]

/-- Codimension lower bounds decrease strictly as rate decreases (`1/2 -> 1/16`). -/
theorem lms_codim_strict_dec :
    (152834 : ℕ) > 69627 ∧
    (69627 : ℕ) > 37957 ∧
    (37957 : ℕ) > 8793 := by
  norm_num

/-- Population upper bounds increase strictly as rate decreases (`1/2 -> 1/16`). -/
theorem lms_pop_strict_inc :
    (1709 : ℕ) < 5685 ∧
    (5685 : ℕ) < 12210 ∧
    (12210 : ℕ) < 56882 := by
  norm_num

/-- Exact excess `d = t - k` at all four rates. -/
theorem lms_excess_values :
    549453858 - 2 ^ 29 = 12582946 ∧
    278921216 - 2 ^ 28 = 10485760 ∧
    142606336 - 2 ^ 27 = 8388608 ∧
    71303168 - 2 ^ 26 = 4194304 := by
  norm_num

/-- The codimension lower bound at each rate is strictly positive and below `t - k`. -/
theorem lms_codim_lt_excess :
    (152834 : ℕ) < 12582946 ∧
    (69627 : ℕ) < 10485760 ∧
    (37957 : ℕ) < 8388608 ∧
    (8793 : ℕ) < 4194304 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.ListMovingSites
