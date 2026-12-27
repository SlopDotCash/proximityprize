/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# McaMovingDirection

Standalone algebraic identities and mask-count checks from `mca-moving-direction.md`.
All statements are proved directly over `Nat` and `CommRing` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaMovingDirection

/-- Disjointness capacity check: `288 + 114 + 1 = 403 <= 512`, and `144 <= h / 2` for all
`h >= 512`. -/
theorem fiber_capacity_check (h : ℕ) (hh : 512 ≤ h) :
    288 + 114 + 1 ≤ 512 ∧ 144 ≤ h / 2 := by
  omega

/-- Mask pigeonhole bound at every sponsor rate `h in {512, 1024, 2048, 4096}`:
`2^144 / (2 * h) >= 2^131`. -/
theorem mask_class_lower_bound :
    2 ^ 131 ≤ 2 ^ 144 / (2 * 512) ∧
    2 ^ 131 ≤ 2 ^ 144 / (2 * 1024) ∧
    2 ^ 131 ≤ 2 ^ 144 / (2 * 2048) ∧
    2 ^ 131 ≤ 2 ^ 144 / (2 * 4096) := by
  decide

/-- Unique indicator-sum fraction check: `3^144 * 2^30 < (2^130 * (2^130 - 1)) / 2`. -/
theorem unique_sum_fraction_bound :
    3 ^ 144 * 2 ^ 30 < 2 ^ 130 * (2 ^ 130 - 1) / 2 := by
  norm_num

/-- Agreement count identity: `258 * m + m - 1 = 256 * m + 3 * m - 1` whenever `m >= 1`. -/
theorem agreement_count_identity (m : ℕ) (hm : 1 ≤ m) :
    258 * m + (m - 1) = 256 * m + 3 * m - 1 := by
  omega

/-- Cleared degree-2 relation between `u` and `v`:
`(x - z) * (w + 1 / (x - z)) - (x - z)^2 * ((w - wz) / (x - z)) = (x - z) * wz + 1`. -/
theorem moving_direction_relation {R : Type*} [CommRing R] (xz w wz : R) :
    (xz * w + 1) - xz * (w - wz) = xz * wz + 1 := by
  ring

/-- Cleared reflection factor identity: `a * y - a ^ 2 = -a * (a - y)`. -/
theorem reflection_factor_ratios {R : Type*} [CommRing R] (a y : R) :
    a * y - a ^ 2 = -a * (a - y) := by
  ring

end ArkLib.Research.ProximityGap.Frontier.McaMovingDirection
