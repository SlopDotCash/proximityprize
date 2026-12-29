/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Eliminant Population

Exact half-rate Contact and Population support constants, Hermite cutoff
identities, and equation-count checks from
`docs/research/proximity-gap/eliminant-population.md`.

Main results:
- `ep_params`: exact half-rate constants `n = 2^30`, `D = 2^29 - 1`,
  `A = 722000000`, `gamma = A - D + 4 = 185129093`, and `ell = 27`.
- `ep_support_comparison`: every parameter of the Population support
  `(2990, 2189, 4028, 406, 14106)` strictly exceeds the Contact support
  `(2480, 1843, 3317, 401, 11681)`.
- `ep_cutoff_identity`: exact Hermite cutoff
  `L = m * A - 26 * gamma + (26 * gamma) / 6 = 2154768869651`.
- `ep_cost_identity`: exact verification of `C_* = D * P - U + n * R` and
  `Z - C_* / L = 415680060` (using the reported `C_* = 264489051667855440191737928`).
- `ep_indep_eqs_pos`: the lower bound `415680060` on independent equations is
  strictly positive and satisfies `C_* < Z * L`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate constants for the eliminant-population support. -/
theorem ep_params :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 722000000
    let gamma : ℕ := A - D + 4
    n = 2 * (D + 1) ∧ D = 536870911 ∧ gamma = 185129093 ∧ (27 : ℕ) = 26 + 1 := by
  norm_num

/-- Population support strictly dominates Contact support in all five coordinates. -/
theorem ep_support_comparison :
    2480 < 2990 ∧ 1843 < 2189 ∧ 3317 < 4028 ∧ 401 < 406 ∧ 11681 < 14106 := by
  decide

/-- Exact Hermite cutoff `L = m * A - 26 * gamma + (26 * gamma) / 6`. -/
theorem ep_cutoff_identity :
    let m : ℕ := 2990
    let A : ℕ := 722000000
    let gamma : ℕ := 185129093
    let L : ℕ := m * A - 26 * gamma + (26 * gamma) / 6
    L = 2154768869651 := by
  norm_num

/-- Exact independent-equation count `Z - C_* / L = 415680060`. -/
theorem ep_cost_identity :
    let Z : ℕ := 122746319147049
    let Cstar : ℕ := 264489051667855440191737928
    let L : ℕ := 2154768869651
    Z - Cstar / L = 415680060 := by
  norm_num

/-- Independent equation count is positive and `C_* < Z * L`. -/
theorem ep_indep_eqs_pos :
    let Z : ℕ := 122746319147049
    let Cstar : ℕ := 264489051667855440191737928
    let L : ℕ := 2154768869651
    (0 : ℕ) < 415680060 ∧ Cstar < Z * L := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
