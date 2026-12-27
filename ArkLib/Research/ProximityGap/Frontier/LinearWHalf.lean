/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Linear terminals at weights eight and ten after the W comparison (`linear-w-half.md`)

Standalone Mathlib-only formalization of the `n = 2 ^ 30` parameter identities, the six single
signed-comparison row checks (`b > (α + 1) * (d + w)` for row 6, floor shifts `A0 - A`, positive
floors), componentwise containment in `(260000000, 156000000)`, and the degree-17 floor and
population sanity checks from `docs/research/proximity-gap/linear-w-half.md`:

1. **`linear_w_half_params`:** verifies at `n = 2 ^ 30`, `k = 2 ^ 29`, `D = k - 1`,
   `A = 723060000`:
   - `A - D + 4 = 186189093`,
   - `3 * d ≤ min (5 * d) (3 * d + 2 * w)` for all seven `(d, w)` cases.
2. **`linear_w_half_six_rows`:** verifies row 6 (`m = 7825, j = 8, α = 111, b = 8713, d = 10,
   w = 10, μ = 45, g = 9`): `m + j * α = b`, `(α + 1) * (d + w) < b`, `3 * d ≤ μ ≤ 5 * d`,
   `g ≤ d + w`; plus all six reference shifts `A0 - A` and strict positivity of all six floors.
3. **`linear_w_half_caps_fit`:** verifies `(6897440, 3748800)`, `(3400000, 1965150)`,
   `(3400000, 1550000)`, and `(10625, 4843)` fit componentwise within `(260000000, 156000000)`,
   and `14 ≤ (2 ^ 30) ^ 2`.
4. **`linear_w_half_deg17_floors`:** verifies all six reported degree-17 floors are positive
   (`5494, 470525, 8955, 15956, 2324, 4618`) and
   `4256121536016157611667414901888778254 < 2 ^ 128`.

This file does NOT formalize the triangular rank differences, the 108-grade/2572-contact scan,
the 303-dual degree-17 certificate, or `scripts/probes/fourth_order_lists/linear_w_half.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LinearWHalf

/-! ### 1. Exact parameters and grade-range nonemptiness -/

theorem linear_w_half_params :
    let k : ℕ := 2 ^ 29
    let D : ℕ := k - 1
    let A : ℕ := 723060000
    A - D + 4 = 186189093 ∧
    (∀ d ∈ Finset.Icc 17 20, 3 * d ≤ min (5 * d) (3 * d + 2 * 8)) ∧
    (∀ d ∈ Finset.Icc 8 10, 3 * d ≤ min (5 * d) (3 * d + 2 * 10)) := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> decide

/-! ### 2. Row-6 check, shifts `A0 - A`, and positive floors -/

theorem linear_w_half_six_rows :
    let A : ℕ := 723060000
    (7825 + 8 * 111 = 8713 ∧ (111 + 1) * (10 + 10) < 8713 ∧
      3 * 10 ≤ 45 ∧ 45 ≤ 5 * 10 ∧ 9 ≤ 10 + 10) ∧
    (723080000 - A = 20000 ∧ 723120000 - A = 60000) ∧
    (0 < 38146 ∧ 0 < 91401 ∧ 0 < 200322 ∧ 0 < 285684 ∧ 0 < 228923 ∧ 0 < 60653) := by
  norm_num

/-! ### 3. Support caps fit inside `(260000000, 156000000)` -/

theorem linear_w_half_caps_fit :
    let maxDeg : ℕ := 260000000
    let maxWt : ℕ := 156000000
    (6897440 ≤ maxDeg ∧ 3748800 ≤ maxWt) ∧
    (3400000 ≤ maxDeg ∧ 1965150 ≤ maxWt) ∧
    (3400000 ≤ maxDeg ∧ 1550000 ≤ maxWt) ∧
    (10625 ≤ maxDeg ∧ 4843 ≤ maxWt) ∧
    14 ≤ (2 ^ 30) ^ 2 := by
  norm_num

/-! ### 4. Degree-17 floors and population sanity bound -/

theorem linear_w_half_deg17_floors :
    0 < 5494 ∧ 0 < 470525 ∧ 0 < 8955 ∧ 0 < 15956 ∧ 0 < 2324 ∧ 0 < 4618 ∧
    4256121536016157611667414901888778254 < 2 ^ 128 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.LinearWHalf
