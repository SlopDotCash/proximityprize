/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Height Bands Half

Exact half-rate height-band support parameters, threshold inequalities, and
variance-denominator checks from
`docs/research/proximity-gap/height-bands-half.md`.

Main results:
- `hbh_linear_caps`: the Linear support `(m, W, v, c, C) = (5120000, 3748800,
  6897440, 695200, 24155200)` satisfies `c < W < m < v < C` and lowered cap
  `24055200 = 24155200 - 100000`.
- `hbh_table_thresholds`: both row thresholds `E` (`500000000` at `d = 12` and
  `1030000000` at `d = 11`) satisfy `500000000 < D < 1030000000` for `D = 2^29 - 1`.
- `hbh_extra_slope_check`: for both rows, `D * sigma_E <= gamma + E` (cleared
  denominators: `5 * D <= 4 * (gamma + E_12)` and `9 * D <= 4 * (gamma + E_11)`
  with `gamma = 186000000`).
- `hbh_stop_ordering`: stop counts satisfy `0 < 160000 < 180000 < 5120000`.
- `hbh_grade_floors`: `3 * 12 < 47` and `3 * 11 < 49`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Linear support parameter ordering and lowered high-grade cap. -/
theorem hbh_linear_caps :
    695200 < 3748800 ∧ 3748800 < 5120000 ∧ 5120000 < 6897440 ∧
    6897440 < 24055200 ∧ 24055200 + 100000 = 24155200 := by
  decide

/-- Excess thresholds straddle `D = 2^29 - 1`. -/
theorem hbh_table_thresholds :
    let D : ℕ := 2 ^ 29 - 1
    500000000 < D ∧ D < 1030000000 := by
  norm_num

/-- Cleared extra-slope inequalities `D * sigma_E <= gamma + E` for `gamma = 186000000`. -/
theorem hbh_extra_slope_check :
    let D : ℕ := 2 ^ 29 - 1
    let gamma : ℕ := 186000000
    5 * D ≤ 4 * (gamma + 500000000) ∧
    9 * D ≤ 4 * (gamma + 1030000000) := by
  norm_num

/-- Stop counts are positive, ordered, and strictly below `m = 5120000`. -/
theorem hbh_stop_ordering :
    0 < 160000 ∧ 160000 < 180000 ∧ 180000 < 5120000 := by
  decide

/-- High-grade thresholds strictly exceed the trivial grade lower bounds `3 * d`. -/
theorem hbh_grade_floors :
    3 * 12 < 47 ∧ 3 * 11 < 49 := by
  decide

end ArkLib.Research.ProximityGap.Frontier
