/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Hermite Eighth

Exact eighth-rate Hermite-interpolation constants, primary cutoff margin,
and compressed-cap bounds from `docs/research/proximity-gap/hermite-eighth.md`.

Main results:
- `he8_params`: exact constants `n = 2^30`, `k = 2^27`, `D = k - 1`,
  `A = 310672158`, `gamma = A - D + 4 = 176454435`, safe error count
  `n - A = 763069666`, and first-failure lower bound `763069667`.
- `he8_primary_margin`: exact verification of `m * A - 25 * gamma - L0 = 3421306`
  for `m = 2406`, `L0 = 743062429967`, and `ell = 31`.
- `he8_cost_div`: exact verification of `C_* / (Z - 1) + 1 = L0` using the
  reported `(Z, C_*)`.
- `he8_penalty_identity`: `5 * (31 - 1) = 6 * 25` (the `5/6` Hermite penalty).
- `he8_exceptional_caps`: initial product caps `(178, 93, 14)` lie strictly
  below Primary caps `(5533, 2902, 454)`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact eighth-rate Hermite constants and gain `422`. -/
theorem he8_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 27
    let D : ℕ := k - 1
    let A : ℕ := 310672158
    let gamma : ℕ := A - D + 4
    n = 8 * k ∧ D = 134217727 ∧ gamma = 176454435 ∧
      n - A = 763069666 ∧ n - A + 1 = 763069667 ∧ (0 : ℕ) < 422 := by
  norm_num

/-- Exact primary margin `m * A - 25 * gamma - L0 = 3421306 > 0`. -/
theorem he8_primary_margin :
    let A : ℕ := 310672158
    let gamma : ℕ := 176454435
    let m : ℕ := 2406
    let L0 : ℕ := 743062429967
    m * A - 25 * gamma - L0 = 3421306 ∧ (0 : ℕ) < 3421306 := by
  norm_num

/-- Exact cutoff `L0 = 1 + C_* / (Z - 1)`. -/
theorem he8_cost_div :
    let Z : ℕ := 524684822955893
    let Cstar : ℕ := 389873579512132603261890090
    let L0 : ℕ := 743062429967
    1 + Cstar / (Z - 1) = L0 := by
  norm_num

/-- Exact `5/6` Hermite penalty integer identity for `ell = 31`. -/
theorem he8_penalty_identity :
    5 * (31 - 1) = 6 * 25 := by
  decide

/-- Exceptional product caps `(178, 93, 14)` lie strictly below Primary caps. -/
theorem he8_exceptional_caps :
    178 < 5533 ∧ 93 < 2902 ∧ 14 < 454 ∧ 4 * 14 ≤ 93 ∧ 93 ≤ 4 * 178 := by
  decide

end ArkLib.Research.ProximityGap.Frontier
