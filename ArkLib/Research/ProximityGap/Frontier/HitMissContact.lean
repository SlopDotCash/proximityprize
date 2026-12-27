/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# HitMissContact

Standalone arithmetic and monotonicity checks from `hit-miss-contact.md`.
All statements are proved directly over `Nat` and `Int` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.HitMissContact

/-- Safe error counts equal `n - A` and first failure lower bounds equal `n - A + 1`
across all four rates at `n = 2^30`. -/
theorem table_safe_errors :
    2 ^ 30 - 724637901 = 349103923 ∧
    2 ^ 30 - 476419493 = 597322331 ∧
    2 ^ 30 - 313823015 = 759918809 ∧
    2 ^ 30 - 207879818 = 865862006 := by
  decide

/-- First-failure lower bounds (`safe_errors + 1`) across all four rates. -/
theorem table_first_failures :
    2 ^ 30 - 724637901 + 1 = 349103924 ∧
    2 ^ 30 - 476419493 + 1 = 597322332 ∧
    2 ^ 30 - 313823015 + 1 = 759918810 ∧
    2 ^ 30 - 207879818 + 1 = 865862007 := by
  decide

/-- Backward-chart multiplicity bound: for `r >= 10`, `min(2, r / 5) = 2`,
so `r - min(2, r / 5) >= 8`. -/
theorem missed_site_multiplicity_floor (r : ℕ) (hr : 10 ≤ r) :
    8 ≤ r - min 2 (r / 5) := by
  omega

/-- Monotonicity of `r + (2 - r / 5)` for all `r : Nat`:
if `r1 <= r2` then `r1 + (2 - r1 / 5) <= r2 + (2 - r2 / 5)`. -/
theorem backward_offset_monotone (r1 r2 : ℕ) (h : r1 ≤ r2) :
    r1 + (2 - r1 / 5) ≤ r2 + (2 - r2 / 5) := by
  omega

/-- Algebraic Cauchy-Schwarz step in the averaging bound:
`p^2 - (p - h)^2 = h * (2 * p - h)` for any `p, h` in a commutative ring. -/
theorem hit_miss_sq_identity {R : Type*} [CommRing R] (p h : R) :
    p ^ 2 - (p - h) ^ 2 = h * (2 * p - h) := by
  ring

/-- Boundary-width upper cap: for any `L, g, dt : Nat`,
`(L + g - dt) - (L - dt) <= g`. -/
theorem boundary_width_le_gamma (L g dt : ℕ) :
    (L + g - dt) - (L - dt) ≤ g := by
  omega

end ArkLib.Research.ProximityGap.Frontier.HitMissContact
