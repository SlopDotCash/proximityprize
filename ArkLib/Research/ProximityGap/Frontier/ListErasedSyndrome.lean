-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/list-erased-syndrome.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListErasedSyndrome

/-!
# Recovering a Syndrome After Forgetting Which Sites Were Erased

Standalone parameter and degree-relation verification from
`list-erased-syndrome.md` (`N - k = 2d + c`, `c ≥ 1`, `2c < d`).
-/

/-- Syndrome functional degree `m = N - k - 1` equals `2d + c - 1`. -/
theorem les_m_value (N k d c : ℕ) (hc : 1 ≤ c) (h : N - k = 2 * d + c) :
    N - k - 1 = 2 * d + (c - 1) := by
  omega

/-- The error budget `e = d + c` satisfies `2e = N - k + c`. -/
theorem les_double_e (N k d c : ℕ) (h : N - k = 2 * d + c) :
    2 * (d + c) = (N - k) + c := by
  omega

/-- Under `2c < d` and `c ≥ 1`, we have `d ≥ 3` and `N - k ≥ 7`. -/
theorem les_min_redundancy (N k d c : ℕ) (hc : 1 ≤ c) (hcd : 2 * c < d)
    (h : N - k = 2 * d + c) :
    3 ≤ d ∧ 7 ≤ N - k := by
  omega

/-- Annihilator lower bound `a ≥ d + 1` implies `e - a < c`. -/
theorem les_gap_lt_c (d c a : ℕ) (ha : d + 1 ≤ a) :
    d + c - a < c ∨ c = 0 := by
  omega

/-- Under `2c < d`, the remaining non-erased half `d - c` strictly exceeds `c`. -/
theorem les_majority_margin (d c : ℕ) (hcd : 2 * c < d) :
    c < d - c := by
  omega

end ArkLib.Research.ProximityGap.Frontier.ListErasedSyndrome
