/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# MultiplePoleCentres

Standalone arithmetic and exact-union checks from `multiple-pole-centres.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.MultiplePoleCentres

/-- Parameters: `h = 2^22`, `n = 256 * h = 2^30`, `k = 128 * h = 2^29`,
and BLS scalar budget `B = 154095187621958656428822154526901524485`. -/
def h : ℕ := 2 ^ 22
def B : ℕ := 154095187621958656428822154526901524485

/-- Agreement threshold check: `131 * h + 131 = 549,453,955`, and
`n - (131 * h + 130) = 524,287,870` errors. -/
theorem threshold_and_errors :
    131 * h + 131 = 549453955 ∧
    256 * h - (131 * h + 130) = 524287870 := by
  decide

/-- Separation constant check: `252 * h - (132 * h - 1) = 120 * h + 1`. -/
theorem separation_constant :
    252 * h - (132 * h - 1) = 120 * h + 1 := by
  decide

/-- Profile metric length bound: for `0 <= t, t' <= 14`,
`64 * (t - t')^2 < 135 * 127`. -/
theorem profile_metric_below_135 (t t' : ℕ) (ht : t ≤ 14) (ht' : t' ≤ 14) :
    64 * (t - t') ^ 2 < 135 * 127 := by
  have hd : t - t' ≤ 14 := by omega
  have hsq : (t - t') ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left hd 2
  omega

/-- All four union upper-bound floors in the combining table are strictly below `B`. -/
theorem all_union_bounds_below_B :
    154089351783447956390472677311843650845 < B ∧
    145845158829290285544827658336018072534 < B ∧
    150836238928175364547188246302498179338 < B ∧
    82257138493280392232100778021435706636 < B := by
  norm_num [B]

/-- Path matrix row sum identity: `1 + 2 + 4 + 8 + 16 + 32 + 64 = 127`. -/
theorem path_matrix_row_sum :
    1 + 2 + 4 + 8 + 16 + 32 + 64 = 127 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.MultiplePoleCentres
