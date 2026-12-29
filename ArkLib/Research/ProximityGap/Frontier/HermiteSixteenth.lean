/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Hermite Sixteenth

Exact rate-1/16 Hermite-interpolation constants, cutoff identity, and
positive-margin check from `docs/research/proximity-gap/hermite-sixteenth.md`.

Main results:
- `hs16_params`: exact constants `n = 2^30`, `k = 2^26`, `D = k - 1`,
  `A = 204297460`, `gamma = A - D + 4 = 137188601`, safe error count
  `n - A = 869444364`, and first-failure lower bound `869444365`.
- `hs16_hermite_advantage`: exact verification that the old bound
  `m * A - L0 - 17 * gamma` is negative while `6 * (L - L0) = 70375027 > 0`
  for `m = 1950`, `L0 = 396424812648`, and `6 * L = 6 * m * A - 5 * 17 * gamma`.
- `hs16_stage_growth`: strict growth of `(m, W, v, c)` across Early,
  Primary, Middle, and Late stages.
- `hs16_exceptional_caps`: initial product caps `(328, 155, 22)` satisfy
  `4 * 22 <= 155 <= 4 * 328` and lie strictly below Primary caps.
- `hs16_cofactor_order`: exact verification of
  `1 + (m * A - L0 - 4 * v) / gamma = 15`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact rate-1/16 Hermite constants and gain `111`. -/
theorem hs16_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 26
    let D : ℕ := k - 1
    let A : ℕ := 204297460
    let gamma : ℕ := A - D + 4
    n = 16 * k ∧ D = 67108863 ∧ gamma = 137188601 ∧
      n - A = 869444364 ∧ n - A + 1 = 869444365 ∧ (0 : ℕ) < 111 := by
  norm_num

/-- Exact Hermite advantage over the old `17 * gamma` penalty at `m = 1950`. -/
theorem hs16_hermite_advantage :
    let A : ℤ := 204297460
    let gamma : ℤ := 137188601
    let m : ℤ := 1950
    let L0 : ℤ := 396424812648
    m * A - L0 - 17 * gamma = -376971865 ∧
    (6 * m * A - 5 * 17 * gamma) - 6 * L0 = 70375027 := by
  norm_num

/-- Strict growth across Early, Primary, Middle, and Late supports. -/
theorem hs16_stage_growth :
    (1100 < 1950 ∧ 1950 < 16207 ∧ 16207 < 6000000) ∧
    (1590 < 2800 ∧ 2800 < 23161 ∧ 23161 < 8773200) ∧
    (3355 < 5906 ∧ 5906 < 49749 ∧ 49749 < 18270000) ∧
    (235 < 400 ∧ 400 < 3202 ∧ 3202 < 1286748) := by
  decide

/-- Initial product caps `(328, 155, 22)` lie strictly below Primary caps. -/
theorem hs16_exceptional_caps :
    4 * 22 ≤ 155 ∧ 155 ≤ 4 * 328 ∧
    328 < 5906 ∧ 155 < 2800 ∧ 22 < 400 := by
  decide

/-- Exact cofactor order `1 + (m * A - L0 - 4 * v) / gamma = 15`. -/
theorem hs16_cofactor_order :
    let A : ℕ := 204297460
    let gamma : ℕ := 137188601
    let m : ℕ := 1950
    let v : ℕ := 5906
    let L0 : ℕ := 396424812648
    1 + (m * A - L0 - 4 * v) / gamma = 15 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
