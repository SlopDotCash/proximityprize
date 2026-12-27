/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Eight7224

Standalone arithmetic and parameter checks from `eight-7224.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Eight7224

/-- Half-rate parameters: `n = 2^30`, `D = 2^29 - 1`, `A = 722,400,000`,
`gamma = A - D + 4 = 185,529,093`. -/
def n : ℕ := 2 ^ 30
def D : ℕ := 2 ^ 29 - 1
def A : ℕ := 722400000
def gamma : ℕ := A - D + 4

theorem parameter_identities :
    gamma = 185529093 ∧ D < A ∧ A < n := by
  decide

/-- Excess threshold comparison: `C_0 = 285,294,329 < 397,621,345 = C`, with exact gap
`112,327,016`. -/
theorem excess_cutoff_gap :
    285294329 < 397621345 ∧ 397621345 - 285294329 = 112327016 := by
  norm_num

/-- Both degree-21 and degree-22 regular population charges are strictly below the BLS scalar
budget `B = 154095187621958656428822154526901524485`, with degree 22 strictly larger. -/
theorem charge_ordering_and_budget :
    let c21 := 108629367603443799101718491675733348
    let c22 := 159747787120856455041561540159146681
    c21 < c22 ∧ c22 < 154095187621958656428822154526901524485 := by
  norm_num

/-- Partition count totals for degrees 21 and 22: `790 + 984 = 1774`. -/
theorem partition_total : 790 + 984 = 1774 := by
  norm_num

/-- Grade range check for degree 23: `46 <= 2 * 23 + x <= 54` for all `0 <= x <= 8`. -/
theorem degree_23_grade_range (x : ℕ) (hx : x ≤ 8) :
    46 ≤ 2 * 23 + x ∧ 2 * 23 + x ≤ 54 := by
  omega

/-- Excess slope positivity check: if `rho * z < Z'`, then `0 < Z' - rho * z`. -/
theorem excess_slope_pos (Zp rho z : ℕ) (h : rho * z < Zp) :
    0 < Zp - rho * z := by
  omega

end ArkLib.Research.ProximityGap.Frontier.Eight7224
