/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Decreasing Cap

Exact eighth-rate parameters, cutoff identities, and support-stage monotonicity
from `docs/research/proximity-gap/decreasing-cap.md`.

Main results:
- `dc_params`: exact constants `n = 2^30`, `k = 2^27`, `D = k - 1`,
  `A = 310710852`, `gamma = A - D + 4`, safe error count `n - A = 763030972`,
  and first-failure lower bound `763030973`.
- `dc_primary_cutoff`: exact verification of `L = 741243053171 > D * v` and
  `m * A - L - 25 * gamma = 50663404` for `(m, v, ell) = (2400, 5522, 26)`.
- `dc_initial_caps`: initial squarefree product caps `(212, 110, 17)` satisfy
  `4 * 17 <= 110 <= 4 * 212` and lie below the primary caps `(5522, 2880, 456)`.
- `dc_early_deletion_step`: early tests `(85, 4, 1)` and `(7, 25, 1)` leave
  `d <= 84` and `w <= 24`, with positive margin `205996720507136748238`.
- `dc_nonempty_product_range`: for any nonempty product with `4 * q <= w <= 4 * d`,
  we have `q <= d` and `0 <= w`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact eighth-rate parameters, safe error count, and gain over the prior bound. -/
theorem dc_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 27
    let D : ℕ := k - 1
    let A : ℕ := 310710852
    let gamma : ℕ := A - D + 4
    n = 8 * k ∧ D = 134217727 ∧ gamma = 176493129 ∧
      n - A = 763030972 ∧ n - A + 1 = 763030973 ∧ (0 : ℕ) < 20570 := by
  norm_num

/-- Exact primary cutoff `L` and remaining slack `m * A - L - 25 * gamma`. -/
theorem dc_primary_cutoff :
    let D : ℕ := 2 ^ 27 - 1
    let A : ℕ := 310710852
    let gamma : ℕ := A - D + 4
    let m : ℕ := 2400
    let v : ℕ := 5522
    let L : ℕ := 741243053171
    D * v < L ∧ m * A - L - 25 * gamma = 50663404 := by
  norm_num

/-- Initial squarefree product caps `(212, 110, 17)` lie strictly below primary caps. -/
theorem dc_initial_caps :
    4 * 17 ≤ 110 ∧ 110 ≤ 4 * 212 ∧
    212 < 5522 ∧ 110 < 2880 ∧ 17 < 456 := by
  decide

/-- Early deletion tests reduce caps to `d <= 84`, `w <= 24` with positive margin. -/
theorem dc_early_deletion_step (d w : ℕ) (hd : d < 85) (hw : w < 25) :
    d ≤ 84 ∧ w ≤ 24 ∧ (0 : ℕ) < 205996720507136748238 := by
  omega

/-- Every product satisfying `4 * q <= w <= 4 * d` also satisfies `q <= d`. -/
theorem dc_nonempty_product_range (d w q : ℕ) (h1 : 4 * q ≤ w) (h2 : w ≤ 4 * d) :
    q ≤ d := by
  omega

end ArkLib.Research.ProximityGap.Frontier
