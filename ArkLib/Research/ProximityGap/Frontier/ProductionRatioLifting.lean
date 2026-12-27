/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Protected roots and lifting vanisher ratios at production length (`production-ratio-lifting.md`)

Standalone Mathlib-only formalization of the translation-inequality rearrangement, the
antipode-absence pigeonhole thresholds at degrees `h - 1` and `h + 1`, the `F_4`-functional
overlap bound, and the exact `n = 2 ^ 30` counting exponents from
`docs/research/proximity-gap/production-ratio-lifting.md`:

1. **`translation_deficit_inequality`:** for `d Ia Ib It : ℕ` with `Ia ≤ d`, `Ib ≤ d`, `It ≤ d`,
   if `It + 2 ≤ 2 * d - Ia - Ib`, proves `d + 2 ≤ (d - Ia) + (d - Ib) + (d - It)`.
2. **`antipode_absent_pigeonhole`:** proves:
   - at `d = 2 ^ 28 - 1`, `d + 2 ≤ x + y + z → 89478486 ≤ max x (max y z)`,
   - at `d = 2 ^ 28 + 1`, `d + 2 ≤ x + y + z → 89478487 ≤ max x (max y z)`.
3. **`production_lifting_table_checks`:** verifies at `n = 2 ^ 30`, `s = 2 ^ 18`:
   - `M = (n - 5000000) / 2 = 534370912`, `160 * (5000000 - 1) = 799999840 < 801556339`,
   - `268435455 = 63700991 + 781 * s`, `268435457 = 64749569 + 777 * s`,
   - `4 * 63700991 ≤ 2 ^ 28`, `4 * 64749569 ≤ 2 ^ 28`,
   - `2 * (268435455 - 63700991) + s ≤ n / 2`, `2 * (268435457 - 64749569) + s ≤ n / 2`,
   - `8 * 16 ^ 4 < 27 ^ 4`,
   - `160 * (s - 1) = 41942880`, `41942880 < 47775714`, `41942880 < 48562147`,
   - `3 * n / 8 + 6 < 2 * (2 ^ 28 - 1) - 2`.

This file does NOT formalize the log-unit matrix invertibility (`L(1, χ) ≠ 0`), the Frankl-Wilson
polynomial-method color bound over `F_q`, the `F_4`-linear functional construction, or
`scripts/probes/probe_production_ratio_lifting.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ProductionRatioLifting

/-! ### 1. Full-fiber translation deficit inequality -/

theorem translation_deficit_inequality (d Ia Ib It : ℕ)
    (hIa : Ia ≤ d) (hIb : Ib ≤ d) (hIt : It ≤ d)
    (hdeg : It + 2 ≤ 2 * d - Ia - Ib) :
    d + 2 ≤ (d - Ia) + (d - Ib) + (d - It) := by
  omega

/-! ### 2. Antipode-absence pigeonhole thresholds -/

theorem antipode_absent_pigeonhole (x y z : ℕ) :
    ((2 ^ 28 - 1) + 2 ≤ x + y + z → 89478486 ≤ max x (max y z)) ∧
    ((2 ^ 28 + 1) + 2 ≤ x + y + z → 89478487 ≤ max x (max y z)) := by
  omega

/-! ### 3. Production lifting parameters and table comparisons at `n = 2 ^ 30` -/

theorem production_lifting_table_checks :
    let n : ℕ := 2 ^ 30
    let s : ℕ := 2 ^ 18
    let d1 : ℕ := 268435455
    let d2 : ℕ := 268435457
    let q1 : ℕ := 63700991
    let q2 : ℕ := 64749569
    (n - 5000000) / 2 = 534370912 ∧
    160 * (5000000 - 1) = 799999840 ∧
    799999840 < 801556339 ∧
    d1 = q1 + 781 * s ∧
    d2 = q2 + 777 * s ∧
    4 * q1 ≤ 2 ^ 28 ∧
    4 * q2 ≤ 2 ^ 28 ∧
    2 * (d1 - q1) + s ≤ n / 2 ∧
    2 * (d2 - q2) + s ≤ n / 2 ∧
    8 * 16 ^ 4 < 27 ^ 4 ∧
    160 * (s - 1) = 41942880 ∧
    41942880 < 47775714 ∧
    41942880 < 48562147 ∧
    3 * n / 8 + 6 < 2 * d1 - 2 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.ProductionRatioLifting
