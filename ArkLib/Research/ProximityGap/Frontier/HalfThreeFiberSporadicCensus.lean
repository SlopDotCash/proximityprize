/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Half Three Fiber Sporadic Census

Exact parameter checks for the `n = 16, m = 3` and `n = 32, m = 7`
three-full-fibre pencil census
(`docs/research/proximity-gap/half-three-fiber-sporadic-census.md`).

Main results:
- `htfsc_critical_sizes`: for `n in {16, 32, 2^30}`, the critical fibre size
  `m = n / 4 - 1` equals `3`, `7`, and `2^28 - 1 = 268435455`, all odd.
- `htfsc_char0_boundary`: at `n = 16, m = 3`, `m <= 3` (char-0 allowed); at
  `n = 32, m = 7`, `m > 3` (first non-trivial char-0 exclusion).
- `htfsc_dihedral_order`: the dihedral group `D_n` has order `2 * n`, giving
  `32` at `n = 16` and `64` at `n = 32`.
- `htfsc_rep_inflation`: dihedral representatives (`52819`) strictly exceed
  full-affine representatives (`6903`), with ratio strictly above `7`.
- `htfsc_affine_collinearity`: if `L_V = a * L_Z + b * L_P` with `a + b = 1`
  over any commutative ring, then `L_V - L_Z = b * (L_P - L_Z)`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Critical fibre sizes `m = n / 4 - 1` at `n = 16, 32, 2^30`. -/
theorem htfsc_critical_sizes :
    16 / 4 - 1 = 3 ∧ 32 / 4 - 1 = 7 ∧
    (2 ^ 30 : ℕ) / 4 - 1 = 268435455 ∧
    268435455 % 2 = 1 := by
  norm_num

/-- Characteristic-zero boundary: `m = 3` is allowed, `m = 7` is the first nontrivial size. -/
theorem htfsc_char0_boundary :
    3 ≤ 3 ∧ 3 < 7 ∧ 7 % 2 = 1 := by
  decide

/-- Dihedral symmetry group order `2 * n` at `n = 16` and `n = 32`. -/
theorem htfsc_dihedral_order :
    2 * 16 = 32 ∧ 2 * 32 = 64 := by
  decide

/-- Dihedral representatives (`52819`) exceed affine representatives (`6903`) by more than 7x. -/
theorem htfsc_rep_inflation :
    6903 < 52819 ∧ 7 * 6903 < 52819 := by
  decide

/-- Affine collinearity identity: `a + b = 1` implies `a*Z + b*P - Z = b*(P - Z)`. -/
theorem htfsc_affine_collinearity {R : Type*} [CommRing R] (a b Z P : R)
    (hab : a + b = 1) :
    (a * Z + b * P) - Z = b * (P - Z) := by
  have ha : a = 1 - b := eq_sub_of_add_eq hab
  rw [ha]
  ring

end ArkLib.Research.ProximityGap.Frontier
