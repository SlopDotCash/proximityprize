/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Six projective matches on the two named order-512 subgroups (`named-512-projectivities.md`)

Standalone Mathlib-only formalization of the order-256/512 gap-orbit and comparison counts, the
base-64 digit-dominance inequality `32 * 64 ^ (m - 1) < 64 ^ m`, the explicit `F_17` negative
control cross-ratio collision at `12`, and the transposition count check from
`docs/research/proximity-gap/named-512-projectivities.md`:

1. **`named_512_gap_table`:** verifies:
   - `Nat.choose 255 3 = 2731135`, `345472 * 6 = 2072832`, `2001387 + 71445 = 2072832`,
   - `Nat.choose 511 3 = 22108415`, `2779904 * 6 = 16679424`, `16389099 + 290325 = 16679424`,
   - `22108415 < 2779904 * 8`.
2. **`named_512_norm_injective`:** for `m : ℕ` with `1 ≤ m`, proves `32 * 64 ^ (m - 1) < 64 ^ m`
   (and hence `32 < 64 ^ m`), plus `2 ^ 128 < 2 ^ 222`.
3. **`named_512_f17_control`:** over `ZMod 17`, verifies `Nat.Prime 17`, `(3 : ZMod 17) ^ 16 = 1`,
   `(3 : ZMod 17) ^ 8 = -1`, and both cross ratios `[1, 3^4; 3^1, 3^2]` and `[1, 3^1; 3^2, 3^5]`
   equal `12`.
4. **`named_512_pair_transposition_bound`:** verifies `3 * 2 = 6`, `6 < 7`, and `256 = 2 ^ 8`,
   `512 = 2 ^ 9`.

This file does NOT formalize the exhaustive finite-field cross-ratio scan
(`scripts/probes/probe_named_projective_cross_ratios.py`), Burnside orbit counting, the complex
seven-site theorem, or the three-pair shape classification.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Named512Projectivities

/-! ### 1. Exact orbit, comparison, and repeat counts -/

theorem named_512_gap_table :
    Nat.choose 255 3 = 2731135 ∧
    345472 * 6 = 2072832 ∧
    2001387 + 71445 = 2072832 ∧
    Nat.choose 511 3 = 22108415 ∧
    2779904 * 6 = 16679424 ∧
    16389099 + 290325 = 16679424 ∧
    22108415 < 2779904 * 8 := by
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ]

/-! ### 2. Base-64 coefficient dominance inequality -/

theorem named_512_norm_injective (m : ℕ) (hm : 1 ≤ m) :
    32 * 64 ^ (m - 1) < 64 ^ m ∧ 2 ^ 128 < 2 ^ 222 := by
  constructor
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [show k + 1 - 1 = k by omega, pow_succ']
    have hpos : 0 < 64 ^ k := pow_pos (by norm_num) _
    omega
  · norm_num

/-! ### 3. Negative control in `ZMod 17` at primitive root `3` -/

theorem named_512_f17_control :
    let crEq (x y u v r : ZMod 17) : Prop := (x - u) * (y - v) = r * ((x - v) * (y - u))
    Nat.Prime 17 ∧
    (3 : ZMod 17) ^ 16 = 1 ∧
    (3 : ZMod 17) ^ 8 = -1 ∧
    ((3 ^ 0 - 3 ^ 2 : ZMod 17) * (3 ^ 4 - 3 ^ 1) ≠ 0) ∧
    crEq (3 ^ 0) (3 ^ 4) (3 ^ 1) (3 ^ 2) 12 ∧
    ((3 ^ 0 - 3 ^ 5 : ZMod 17) * (3 ^ 1 - 3 ^ 2) ≠ 0) ∧
    crEq (3 ^ 0) (3 ^ 1) (3 ^ 2) (3 ^ 5) 12 := by
  refine ⟨by norm_num, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### 4. Disjoint transposition count and dyadic orders -/

theorem named_512_pair_transposition_bound :
    3 * 2 = 6 ∧ 6 < 7 ∧ 256 = 2 ^ 8 ∧ 512 = 2 ^ 9 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.Named512Projectivities
