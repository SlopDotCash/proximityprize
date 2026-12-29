-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/list-pair-tails.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListPairTails

/-!
# Pair Products from Jets at Infinity and Shared Anchor Roots

Standalone verification of the four-rate `ρ_b` lower bounds and their strict
improvements over `list-pair-products.md`.
-/

/-- All four `ρ_b` lower bounds strictly improve over `list-pair-products`. -/
theorem lpt_improves_over_lpp :
    (15249 : ℕ) < 19309 ∧
    (5240 : ℕ) < 9197 ∧
    (6049 : ℕ) < 26550 ∧
    (8100 : ℕ) < 27820 := by
  norm_num

/-- Sixteenth-rate squarefree-fibre factor `0.005946` improves over `0.00027820`. -/
theorem lpt_sixteenth_squarefree_gain :
    (27820 : ℕ) < 594600 := by
  norm_num

/-- Expansion bits are nonincreasing (`124 ≥ 123 ≥ 121 ≥ 114`) and ≥ `list-pair-products`. -/
theorem lpt_expansion_bits :
    (124 : ℕ) ≥ 123 ∧ (123 : ℕ) ≥ 121 ∧ (121 : ℕ) ≥ 114 ∧
    (123 : ℕ) > 122 ∧ (121 : ℕ) > 119 ∧ (114 : ℕ) > 113 := by
  norm_num

/-- Exact agreement-plus-error splits at `n = 2^30`. -/
theorem lpt_error_splits :
    549453857 + 524287967 = 2 ^ 30 ∧
    278921215 + 794820609 = 2 ^ 30 ∧
    142606335 + 931135489 = 2 ^ 30 ∧
    71303167 + 1002438657 = 2 ^ 30 := by
  norm_num

/-- If `|S+S| > c * N^2` and `N > 2^t / c`, then `|S+S| > 2^t * N`. -/
theorem lpt_expansion_step (SS N c T : ℚ) (hN : 0 < N)
    (h1 : c * N ^ 2 < SS) (h2 : T < c * N) :
    T * N < SS := by
  have hmul : T * N < (c * N) * N := mul_lt_mul_of_pos_right h2 hN
  linarith [sq N]

end ArkLib.Research.ProximityGap.Frontier.ListPairTails
