/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Pp26Terminal

Standalone arithmetic and exact-margin checks from `pp26-terminal.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Pp26Terminal

/-- First-failure floors at rates `1/8` and `1/16`:
`2^30 - 310,672,158 + 1 = 763,069,667` and `2^30 - 204,297,453 + 1 = 869,444,372`. -/
theorem first_failure_floors :
    2 ^ 30 - 310672158 + 1 = 763069667 ∧
    2 ^ 30 - 204297453 + 1 = 869444372 := by
  decide

/-- Rate-`1/8` savings over prior certificate: exact difference
`341,640,308,369,050,429,463,209,181,913,346,441`. -/
theorem eighth_rate_savings :
    151619384321865149402462770534465543340 -
    151277744013496098972999561352552196899 =
    341640308369050429463209181913346441 := by
  norm_num

/-- Rate-`1/16` savings over prior certificate: exact difference
`46,200,221,254,009,025,127,977,322,003,903,994`. -/
theorem sixteenth_rate_savings :
    152564672333019070050966642745929552394 -
    152518472111765061025838665423925648400 =
    46200221254009025127977322003903994 := by
  norm_num

/-- Clearing-weight inequalities at `d >= 15`: `604 * (d - 1) >= 2401` and
`700 * (d - 1) >= 4096`. -/
theorem clearing_weight_bounds (d : ℕ) (hd : 15 ≤ d) :
    2401 ≤ 604 * (d - 1) ∧ 4096 ≤ 700 * (d - 1) := by
  omega

/-- Obstruction check at `(34, 17, 3)`: the rounded bound strictly exceeds the BLS budget
by `2,658,301,672,517,693,697,992,655,937,021,444,878`. -/
theorem eighth_rate_obstruction_excess :
    let B := 154095187621958656428822154526901524485
    let obs := 156753489294476350126814810463922969363
    B < obs ∧ obs - B = 2658301672517693697992655937021444878 := by
  norm_num

/-- Degree boundary check: `4 * (q + 2) > w + 2` whenever `w <= 4 * q + 5`. -/
theorem boundary_Z_star_absent (q w : ℕ) (hw : w ≤ 4 * q + 5) :
    w + 2 < 4 * (q + 2) := by
  omega

end ArkLib.Research.ProximityGap.Frontier.Pp26Terminal
