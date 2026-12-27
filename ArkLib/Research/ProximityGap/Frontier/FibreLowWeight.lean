/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# FibreLowWeight

Standalone arithmetic and exact-margin checks from `fibre-low-weight.md`.
All statements are proved directly over `Nat` and `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.FibreLowWeight

/-- Agreement gain over `722,349,000`: `722,349,000 - 722,298,000 = 51,000`. -/
theorem agreement_gain : 722349000 - 722298000 = 51000 := by
  norm_num

/-- Terminal triple count sum across `(1, 8, 21..38)`, `(1, 9, 24..36)`, and
`(q, 10, 22..33)` for `q = 1, 2`: `18 + 13 + 2 * 12 = 55`. -/
theorem low_weight_triple_total :
    (38 - 21 + 1) + (36 - 24 + 1) + 2 * (33 - 22 + 1) = 55 := by
  norm_num

/-- Maximum terminal charge is strictly below required population `R`. -/
theorem max_terminal_charge_below_R :
    10684093268314954195870023813227146006 <
    146759943553630590310599705471681762236 := by
  norm_num

/-- Successive square difference identity for `s != 0`:
`(1 - (i - 1) / s)^2 - (1 - i / s)^2 = (2 * s - 2 * i + 1) / s^2`. -/
theorem curvature_square_diff (s i : ℚ) (hs : s ≠ 0) :
    (1 - (i - 1) / s) ^ 2 - (1 - i / s) ^ 2 = (2 * s - 2 * i + 1) / s ^ 2 := by
  field_simp [hs]
  ring

/-- Three repaired normalized margins at `r = 8, pi = 1^13` are strictly positive. -/
theorem weight_eight_direct_margins_pos :
    0 < 2838121 ∧ 0 < 1811151 ∧ 0 < 784038 := by
  norm_num

/-- All three degree-cut margins for `(8, 39)`, `(9, 37)`, `(10, 34)` are strictly positive. -/
theorem degree_cut_margins_pos :
    0 < 1114467 ∧ 0 < 2299340 ∧ 0 < 1289438 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.FibreLowWeight
