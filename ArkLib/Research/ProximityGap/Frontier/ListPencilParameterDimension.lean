/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Low-dimensional parameter spaces of split quadratics (`list-pencil-parameter-dimension.md`)

Standalone Mathlib-only formalization of the algebraic discriminant identity, excess-multiplicity
inequalities, and affine Bézout bounds from
`docs/research/proximity-gap/list-pencil-parameter-dimension.md`:

1. **`discriminant_form_identity`:** over any commutative ring `R`, setting
   `S = S0 + A * U`, `P = P0 + B * U`, `J = S^2 - 4 * P`, and `N = B^2 - A * B * S0 + A^2 * P0`,
   proves `A^2 * J = (A * S - 2 * B)^2 - 4 * N`.
2. **`excess_order_step`:** for `b, m : ℕ` with `1 ≤ b` and `1 ≤ m`, proves
   `1 + min (m - 1) b ≤ min (2 * b) m`, and for `ℓ, d : ℕ` with `d = 2^28 - 1`, proves
   `4 * d - 2 * ℓ - (2^30 - 3080) = 3076 - 2 * ℓ` and `ℓ + (3076 - 2 * ℓ) ≤ 3076` (for `ℓ ≤ 1538`).
3. **`bezout_square_point_caps`:** at `d = 2^28 - 1`, `s = 2 * d - 1`, `k = 2 * s - 3076`:
   - verifies `k - (2 * s - d) = d - 3076` and `2 * k = 8 * d - 6156`,
   - proves exact integer floor values of `((8 * d - 6156) / (d - 3076))^r`:
     - `r = 2`: `= 64`,
     - `r = 3`: `= 512`,
     - `r = 9`: `= 134228107` (and `< 1072766345`),
     - `r = 10`: `≥ 1072766345`.
4. **`parameter_degree_cap`:** for `degA, degB, d, ℓ : ℕ` with `degA = d - ℓ`, `degB = 2 * d - ℓ`,
   and `ℓ ≤ d`, proves `min (d - degA) (2 * d - degB) = ℓ`.

This file does NOT formalize the separating-transcendence derivation argument, the Sylvester
corank characterization, the Hilbert-Samuel intersection-multiplicity theorem, or
`scripts/probes/probe_list_pencil_dimension.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListPencilParameterDimension

/-! ### 1. Discriminant identity -/

theorem discriminant_form_identity {R : Type*} [CommRing R] (S0 P0 A B U : R) :
    let S := S0 + A * U
    let P := P0 + B * U
    let J := S ^ 2 - 4 * P
    let N := B ^ 2 - A * B * S0 + A ^ 2 * P0
    A ^ 2 * J = (A * S - 2 * B) ^ 2 - 4 * N := by
  dsimp only
  ring

/-! ### 2. Multiplicity-excess inequalities -/

theorem excess_order_step (b m ℓ : ℕ) (hb : 1 ≤ b) (hm : 1 ≤ m) (hℓ : ℓ ≤ 1538) :
    let d : ℕ := 2 ^ 28 - 1
    1 + min (m - 1) b ≤ min (2 * b) m ∧
    4 * d - 2 * ℓ - (2 ^ 30 - 3080) = 3076 - 2 * ℓ ∧
    ℓ + (3076 - 2 * ℓ) ≤ 3076 := by
  dsimp only
  omega

/-! ### 3. Affine Bézout square-point caps -/

theorem bezout_square_point_caps :
    let d : ℕ := 2 ^ 28 - 1
    let s : ℕ := 2 * d - 1
    let k : ℕ := 2 * s - 3076
    let num : ℕ := 8 * d - 6156
    let den : ℕ := d - 3076
    k - (2 * s - d) = den ∧
    2 * k = num ∧
    num ^ 2 / den ^ 2 = 64 ∧
    num ^ 3 / den ^ 3 = 512 ∧
    num ^ 9 / den ^ 9 = 134228107 ∧
    134228107 < 1072766345 ∧
    1072766345 ≤ num ^ 10 / den ^ 10 := by
  norm_num

/-! ### 4. Parameter degree bound -/

theorem parameter_degree_cap (degA degB d ℓ : ℕ)
    (hA : degA = d - ℓ) (hB : degB = 2 * d - ℓ) (hℓ : ℓ ≤ d) :
    min (d - degA) (2 * d - degB) = ℓ := by
  omega

end ArkLib.Research.ProximityGap.Frontier.ListPencilParameterDimension
