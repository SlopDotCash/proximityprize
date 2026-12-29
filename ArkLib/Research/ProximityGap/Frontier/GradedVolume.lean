/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Graded Volume

Exact `(15, 8)` Taylor base-point deformation parameters, ceiling ordering,
and weighted-degree checks from `docs/research/proximity-gap/graded-volume.md`.

Main results:
- `gv_h_table`: exact verification of `h = 15 * a + 2 * b` for all three rows
  `(1, 0, 15)`, `(3, 2, 49)`, and `(2, 1, 32)`.
- `gv_ceiling_ordering`: all three reported ceilings at `k = 2^29` are
  strictly ordered (`mu = 49 < mu = 50 < Ordinary`).
- `gv_level_one_caps`: for each row, the level-one cap `e = (14, 5, h - a)`
  satisfies `h - a >= 14` and `e.2.2 + a = h`.
- `gv_mu50_bound`: for `3 * t + 2 * x <= 50` and `t <= 15`, we have
  `4 * t + 2 * x <= 65`, and `4 * t + 2 * x` is always even.
- `gv_leading_V_order`: cross-multiplied comparisons showing
  `161011 / 72 < 161977 / 72 < 164875 / 72`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact `h = 15 * a + 2 * b` checks for all three `(a, b, h)` table rows. -/
theorem gv_h_table :
    15 * 1 + 2 * 0 = 15 ∧ 15 * 3 + 2 * 2 = 49 ∧ 15 * 2 + 2 * 1 = 32 := by
  decide

/-- Strict ordering of the three reported ceilings at `k = 2^29`. -/
theorem gv_ceiling_ordering :
    let cOrd : ℕ := 146382387859853961968721180274184786395
    let c49 : ℕ := 143391624836532490488596814928110524274
    let c50 : ℕ := 144139315592362858358627906264629089804
    0 < c49 ∧ c49 < c50 ∧ c50 < cOrd := by
  norm_num

/-- Level-one cap `h - a` checks for all three `(a, h)` pairs. -/
theorem gv_level_one_caps :
    (15 - 1 = 14 ∧ 14 + 1 = 15) ∧
    (49 - 3 = 46 ∧ 46 + 3 = 49) ∧
    (32 - 2 = 30 ∧ 30 + 2 = 32) := by
  decide

/-- At `mu = 50` and `t <= 15`, `4*t + 2*x <= 65` and `2 ∣ (4*t + 2*x)`. -/
theorem gv_mu50_bound (t x : ℕ) (hmu : 3 * t + 2 * x ≤ 50) (ht : t ≤ 15) :
    4 * t + 2 * x ≤ 65 ∧ 2 ∣ (4 * t + 2 * x) := by
  exact ⟨by omega, ⟨2 * t + x, by ring⟩⟩

/-- Strict ordering of the three leading-volume numerators over denominator `72`. -/
theorem gv_leading_V_order :
    161011 < 161977 ∧ 161977 < 164875 := by
  decide

end ArkLib.Research.ProximityGap.Frontier
