/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# NamedTwoFibres

Standalone exact-count and pole/opposite fibre arithmetic checks from `named-two-fibres.md`.
All statements are proved directly over `Nat` and `CommRing` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.NamedTwoFibres

/-- Subgroup slice size `h = 2^30 / 128 = 2^23 = 8388608`. -/
def h : ℕ := 2 ^ 30 / 128

theorem h_value : h = 8388608 := by
  decide

/-- First named field (`S = 8`): total distinct messages `>= 1,073,859,986`, strictly exceeding
the budget `2^30 = 1,073,741,824`, and error count `494,925,579`. -/
theorem first_field_list_and_budget :
    1069928658 + 16 * 245708 = 1073859986 ∧
    2 ^ 30 < 1073859986 ∧
    16 * 2294 + 3640 * 2294 ≤ h + 1 ∧
    2 ^ 30 - (68 * h + (h - 1) + 2294) = 494925579 := by
  decide

/-- Second named field (`S = 64`): total distinct messages `>= 2,148,851,898`, strictly exceeding
the budget `2^31 = 2,147,483,648`, and error count `494,927,053`. -/
theorem second_field_list_and_budget :
    2144218842 + 16 * 289566 = 2148851898 ∧
    2 ^ 31 < 2148851898 ∧
    16 * 820 + 10214 * 820 ≤ h + 1 ∧
    2 ^ 30 - (68 * h + (h - 1) + 820) = 494927053 := by
  decide

/-- Free-site partition check for both rows: `16 * g` pole sites and `h - 16 * g + 1 >= K * g`
opposite sites. -/
theorem free_site_allocations :
    16 * 2294 < h ∧ 3640 * 2294 ≤ h - 16 * 2294 + 1 ∧
    16 * 820 < h ∧ 10214 * 820 ≤ h - 16 * 820 + 1 := by
  decide

/-- Sibling pole-derivative weight identity in cleared form:
with `z2 = -z1` and `z1^2 = w`, `(1 + z1)/(1 - z1) + (1 - z1)/(1 + z1) = 2 * (1 + w) / (1 - w)`
and after clearing denominators `(1 + z1)^2 + (1 - z1)^2 = 2 * (1 + z1^2)`. -/
theorem sibling_weight_cleared {R : Type*} [CommRing R] (z : R) :
    (1 + z) ^ 2 + (1 - z) ^ 2 = 2 * (1 + z ^ 2) := by
  ring

/-- Degree bound: `deg Q_T <= 63` and `deg H = h - 1` give
`deg(H(X) * Q_T(X^h)) <= 64 * h - 1`. -/
theorem degree_bound : (h - 1) + 63 * h = 64 * h - 1 := by
  decide

end ArkLib.Research.ProximityGap.Frontier.NamedTwoFibres
