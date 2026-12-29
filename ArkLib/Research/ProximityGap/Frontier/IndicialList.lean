-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/indicial-list.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.IndicialList

/-!
# Missing Pivots in Coefficient Equations at Infinity

Standalone algebraic and arithmetic formalization of the degree-shift, loss,
and contact-allowance identities from `indicial-list.md`.
-/

/-- The loss `e = Δ - D - M` and shifted degree `M` recover `Δ - D`. -/
theorem il_loss_plus_shift (delta D M : ℤ) :
    (delta - D - M) + M = delta - D := by
  ring

/-- The contact allowance `t = Δ + A - D + r - s` balances total contact `s`. -/
theorem il_contact_balance (delta A D r s : ℤ) :
    s + (delta + A - D + r - s) = delta + A - D + r := by
  ring

/-- If `s ≤ Δ + A - D + r`, then the unused contact allowance is nonnegative. -/
theorem il_allowance_nonneg (delta A D r s : ℤ) (hs : s ≤ delta + A - D + r) :
    0 ≤ delta + A - D + r - s := by
  linarith

/-- For `1 ≤ r ≤ D < A ≤ n`, the strict agreement excess `A - D` is positive. -/
theorem il_agreement_excess_pos (D A n : ℕ) (hDA : D < A) (hAn : A ≤ n) :
    1 ≤ A - D ∧ A - D ≤ n - D := by
  omega

/-- Adding a non-negative order `l` to a coefficient weight `j` preserves monotonicity
relative to the maximum derivative slot `r`. -/
theorem il_weight_bound (j l r : ℕ) (h : j ≤ r) :
    j + l ≤ r + l := by
  omega

end ArkLib.Research.ProximityGap.Frontier.IndicialList
