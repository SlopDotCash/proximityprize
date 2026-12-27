/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Deterministic families of projective images (`paley-map-collisions.md`)

Standalone Mathlib-only formalization of the nonlinear affine family identity
`4 * (i * z + i ^ 2) = (2 * i + z) ^ 2 - z ^ 2`, its injectivity on `[t, 3t] × {1 ≤ z, z^2 < t}`,
the block-certificate lower bound nonnegativity/square identity, and the exponent checks from
`docs/research/proximity-gap/paley-map-collisions.md`:

1. **`map_collisions_nonlinear_ident`:** over any commutative ring `R`, for `i z : R`, proves
   `4 * (i * z + i ^ 2) = (2 * i + z) ^ 2 - z ^ 2`.
2. **`map_collisions_nonlinear_inj`:** for `t i1 i2 z1 z2 : ℕ` with `t ≤ i1`, `t ≤ i2`,
   `z1 ^ 2 < t`, `z2 ^ 2 < t`, and `i1 * z1 + i1 ^ 2 = i2 * z2 + i2 ^ 2`, proves
   `i1 = i2 ∧ z1 = z2`.
3. **`map_collisions_block_lower`:** for `H n : ℝ` with `0 < H` and `1 ≤ n`, proves
   `0 ≤ (1 - 1 / n) / H` and `Real.sqrt ((1 - 1 / n) / H) ^ 2 = (1 - 1 / n) / H`.
4. **`map_collisions_exp_checks`:** for `ε : ℝ` with `ε < 1 / 2`, proves
   `(19 / 50 : ℚ) + 1 / 100 = 39 / 100`, `2 * (19 / 50 : ℚ) = 19 / 25`,
   `(3 / 4 : ℚ) < 19 / 25`, and `0 < 1 - 2 * ε`.

This file does NOT formalize the affine/projective rich-map incidence bounds, the `4k`-th moment
Weil decay bound, the `cosh` logarithmic gap estimate, or the cell-partition sharpness construction.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyMapCollisions

/-! ### 1. Square-difference identity `4 * (i * z + i^2) = (2*i + z)^2 - z^2` -/

theorem map_collisions_nonlinear_ident {R : Type*} [CommRing R] (i z : R) :
    4 * (i * z + i ^ 2) = (2 * i + z) ^ 2 - z ^ 2 := by
  ring

/-! ### 2. Disjointness of images for `i ≥ t` and `z^2 < t` -/

theorem map_collisions_nonlinear_inj (t i1 i2 z1 z2 : ℕ)
    (hi1 : t ≤ i1) (hi2 : t ≤ i2) (hz1 : z1 ^ 2 < t) (hz2 : z2 ^ 2 < t)
    (heq : i1 * z1 + i1 ^ 2 = i2 * z2 + i2 ^ 2) :
    i1 = i2 ∧ z1 = z2 := by
  have hs1 : 4 * (i1 * z1 + i1 ^ 2) + z1 ^ 2 = (2 * i1 + z1) ^ 2 := by ring
  have hs2 : 4 * (i2 * z2 + i2 ^ 2) + z2 ^ 2 = (2 * i2 + z2) ^ 2 := by ring
  have hsum : 2 * i1 + z1 = 2 * i2 + z2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgap : 4 * t < (2 * i2 + z2) ^ 2 - (2 * i1 + z1) ^ 2 := by
        have h1 : 2 * t ≤ 2 * i1 + z1 := by omega
        have h2 : 2 * i1 + z1 + 1 ≤ 2 * i2 + z2 := by omega
        nlinarith
      nlinarith
    · have hgap : 4 * t < (2 * i1 + z1) ^ 2 - (2 * i2 + z2) ^ 2 := by
        have h1 : 2 * t ≤ 2 * i2 + z2 := by omega
        have h2 : 2 * i2 + z2 + 1 ≤ 2 * i1 + z1 := by omega
        nlinarith
      nlinarith
  have hsq : (2 * i1 + z1) ^ 2 = (2 * i2 + z2) ^ 2 := congrArg (· ^ 2) hsum
  have hz_eq : z1 ^ 2 = z2 ^ 2 := by rw [heq] at hs1; omega
  have hz : z1 = z2 := by nlinarith
  exact ⟨by omega, hz⟩

/-! ### 3. Block-certificate lower-bound square identity -/

theorem map_collisions_block_lower (H n : ℝ) (hH : 0 < H) (hn : 1 ≤ n) :
    0 ≤ (1 - 1 / n) / H ∧ Real.sqrt ((1 - 1 / n) / H) ^ 2 = (1 - 1 / n) / H := by
  have h1 : 1 / n ≤ 1 := by
    rw [div_le_one (by linarith : (0 : ℝ) < n)]
    exact hn
  have hnn : 0 ≤ (1 - 1 / n) / H := div_nonneg (by linarith) hH.le
  exact ⟨hnn, Real.sq_sqrt hnn⟩

/-! ### 4. Exponent checks for `t = p^(19/50)`, `x = p^(1/100)` -/

theorem map_collisions_exp_checks (ε : ℝ) (hε : ε < 1 / 2) :
    (19 / 50 : ℚ) + 1 / 100 = 39 / 100 ∧
    2 * (19 / 50 : ℚ) = 19 / 25 ∧
    (3 / 4 : ℚ) < 19 / 25 ∧
    0 < 1 - 2 * ε := by
  exact ⟨by norm_num, by norm_num, by norm_num, by linarith⟩

end ArkLib.Research.ProximityGap.Frontier.PaleyMapCollisions
