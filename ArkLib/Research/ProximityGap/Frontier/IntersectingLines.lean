/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# IntersectingLines

Standalone census-total and algebraic-check theorems from `intersecting-lines.md`.
All statements are proved directly over `Nat` and `ZMod 65537` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.IntersectingLines

/-- Total anchor orbits across the census table:
`1117 + 2036 + 1865 + 929 + 389 + 65 + 10 = 6411`. -/
theorem anchor_orbit_total :
    1117 + 2036 + 1865 + 929 + 389 + 65 + 10 = 6411 := by
  norm_num

/-- Completed-marking table totals:
`22241 + 1379 + 32 = 23652`,
`6876720 + 174600 + 336 = 7051656`,
`758 + 6111 + 336 = 7205`. -/
theorem marking_table_totals :
    22241 + 1379 + 32 = 23652 ∧
    6876720 + 174600 + 336 = 7051656 ∧
    758 + 6111 + 336 = 7205 := by
  norm_num

/-- Primitive 16th root check in `ZMod 65537`: `zeta = 3^4096` satisfies `zeta^8 = -1`. -/
def zsq (a : ZMod 65537) : ZMod 65537 := a * a
def zpow4096 (a : ZMod 65537) : ZMod 65537 :=
  let a2 := zsq a
  let a4 := zsq a2
  let a8 := zsq a4
  let a16 := zsq a8
  let a32 := zsq a16
  let a64 := zsq a32
  let a128 := zsq a64
  let a256 := zsq a128
  let a512 := zsq a256
  let a1024 := zsq a512
  let a2048 := zsq a1024
  zsq a2048

theorem zeta_eighth_power_neg_one :
    (zpow4096 3) ^ 8 = -1 := by
  decide

/-- Exterior mark demand check: six crossings each need two exterior marks (`12`),
and with nine exterior sites at least `12 - 9 = 3` extra marks must share sites. -/
theorem exterior_multiplicity_floor :
    6 * 2 - 9 = 3 := by
  norm_num

/-- Free-site counting step: if at most `2` of the `9` exterior sites are free,
every additional `4`-mark set has at least `2` known sites. -/
theorem additional_set_known_sites (f : ℕ) (hf : f ≤ 2) :
    2 ≤ 4 - f := by
  omega

end ArkLib.Research.ProximityGap.Frontier.IntersectingLines
