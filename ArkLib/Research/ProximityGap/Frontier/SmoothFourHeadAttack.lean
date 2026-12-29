/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Smooth Four-Head Attack Allocation Arithmetic

Formalizes the exact fresh-label allocation identity and verifies both
production-length table rows (rates `1/8` and `1/4`) against the second-prime
budget `2^31`.

Main results:
- `sfha_allocation_identity`:
  `(U - G) + (U - S) + 3 * q0 + 4 * H = 4 * n - 7 * C0 + 6 * D + 3 * G`.
- `sfha_eighth_table_row`: verifies all entries at rate `1/8`
  (`C0 = 394264574`, `e = 679477249`, `M = 2239758344 > 2^31`).
- `sfha_quarter_table_row`: verifies all entries at rate `1/4`
  (`C0 = 508109969`, `e = 565631854`, `M = 2147483651 > 2^31`).
- `sfha_improvements`: checks the error reductions `25,165,823` and
  `38,347,922`.
- `sfha_budget_margins`: checks exact surpluses `92,274,696` and `3` over
  `2^31`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact total fresh-label identity for three collinear heads plus an
interpolated fourth head. -/
theorem sfha_allocation_identity (n C0 D G S : ℤ) :
    let U : ℤ := 3 * C0 - 3 * D - 2 * G
    let q0 : ℤ := C0 - S
    let H : ℤ := n - U - q0
    (U - G) + (U - S) + 3 * q0 + 4 * H = 4 * n - 7 * C0 + 6 * D + 3 * G := by
  dsimp only
  ring

/-- Complete verification of the rate-`1/8` row of the smooth four-head
attack table at `n = 2^30`. -/
theorem sfha_eighth_table_row :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 27
    let s : ℕ := k / 4
    let D : ℕ := 3 * s
    let G : ℕ := k - 2 - D
    let S : ℕ := k - 2
    let C0 : ℕ := min ((n + 2 * G + 3 * D + S) / 4) ((2 * n + 6 * D + 3 * G - 1) / 7)
    let U : ℕ := 3 * C0 - 3 * D - 2 * G
    let p0 : ℕ := C0 - G - 2 * D
    let q0 : ℕ := C0 - S
    C0 = 394264574 ∧
    p0 = 159383552 ∧
    q0 = 260046848 ∧
    n - U - q0 = 2 ∧
    n - C0 - 1 = 679477249 ∧
    4 * n + 6 * D + 3 * G - 7 * C0 = 2239758344 ∧
    2 ^ 31 < 2239758344 := by
  norm_num

/-- Complete verification of the rate-`1/4` row of the smooth four-head
attack table at `n = 2^30`. -/
theorem sfha_quarter_table_row :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 28
    let s : ℕ := k / 4
    let D : ℕ := 3 * s
    let G : ℕ := k - 2 - D
    let S : ℕ := k - 2
    let C0 : ℕ := min ((n + 2 * G + 3 * D + S) / 4) ((2 * n + 6 * D + 3 * G - 1) / 7)
    let U : ℕ := 3 * C0 - 3 * D - 2 * G
    let p0 : ℕ := C0 - G - 2 * D
    let q0 : ℕ := C0 - S
    C0 = 508109969 ∧
    p0 = 38347923 ∧
    q0 = 239674515 ∧
    n - U - q0 = 47934902 ∧
    n - C0 - 1 = 565631854 ∧
    4 * n + 6 * D + 3 * G - 7 * C0 = 2147483651 ∧
    2 ^ 31 < 2147483651 := by
  norm_num

/-- Exact error-count improvements over the arbitrary-domain exceptional-head
bounds. -/
theorem sfha_improvements :
    679477249 + 25165823 = 704643072 ∧
    565631854 + 38347922 = 603979776 := by
  norm_num

/-- Exact margins above the second-prime budget `2^31`. -/
theorem sfha_budget_margins :
    2239758344 - 2 ^ 31 = 92274696 ∧
    2147483651 - 2 ^ 31 = 3 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
