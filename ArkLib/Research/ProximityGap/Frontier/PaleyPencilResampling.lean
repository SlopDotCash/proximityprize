/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Resampling centers of the paired-product pencil (`paley-pencil-resampling.md`)

Standalone Mathlib-only formalization of the AM-GM occupancy inequality `4 * i * j ≤ (i + j)^2`,
the Frobenius norm bound `p * N^2 ≤ p^2` for `N ≤ √p`, the bucket-count threshold exponent
identity `(-1 / 2 - κ) + κ / 2 + 1 / 2 = -κ / 2 < 0`, the `6 * d` Jacobian deletion count,
and the `N / (N - 1) ≤ 2` conditioning factor from
`docs/research/proximity-gap/paley-pencil-resampling.md`:

1. **`occupancy_amgm_bounds`:** for `i j : ℕ`, proves `4 * i * j ≤ (i + j) ^ 2` and
   `i * j ≤ (i + j) ^ 2`.
2. **`bucket_count_exponent_check`:** for `κ ε : ℝ` with `0 < κ`:
   - `(-1 / 2 - κ) + κ / 2 + 1 / 2 = -κ / 2` and `-κ / 2 < 0`,
   - `3 * (1 / 4 + ε) - 1 / 2 = 1 / 4 + 3 * ε`.
3. **`resampling_basic_bounds`:** for `p N d : ℕ`:
   - `N ^ 2 ≤ p → p * N ^ 2 ≤ p ^ 2`,
   - `2 ≤ N → (N : ℚ) / ((N : ℚ) - 1) ≤ 2`,
   - `2 * (3 * d) = 6 * d`.
4. **`jacobian_common_factor_scale`:** over any commutative ring `R`, verifies the `3×3`
   determinant for `[[D, S, T], [Ds, Ss, Ts], [Dt, St, Tt]]` scales by `c ^ 3` when multiplying
   `(D, S, T)` by `c` (with product-rule derivatives `c * Ds + cs * D`, etc.).

This file does NOT formalize the stacked pair frame operator norm `‖W‖_op ≤ 2p`, the doubly
stochastic trace bound `tr(W^T D H U) ≤ q ‖W‖ ‖U‖`, the Bézout radial-derivative bound, or
Weil's complete quadratic character estimate.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyPencilResampling

/-! ### 1. Occupancy product bound `4 * i * j ≤ (i + j)^2` -/

theorem occupancy_amgm_bounds (i j : ℕ) :
    4 * i * j ≤ (i + j) ^ 2 ∧ i * j ≤ (i + j) ^ 2 := by
  constructor
  · zify; nlinarith [sq_nonneg ((i : ℤ) - (j : ℤ))]
  · nlinarith

/-! ### 2. Bucket-count and `N ≥ p^(1/4 + ε)` exponent checks -/

theorem bucket_count_exponent_check (κ ε : ℝ) (hκ : 0 < κ) :
    ((-1 / 2 - κ) + κ / 2 + 1 / 2 = -κ / 2 ∧ -κ / 2 < 0) ∧
    (3 * (1 / 4 + ε) - 1 / 2 = 1 / 4 + 3 * ε) := by
  exact ⟨⟨by ring, by linarith⟩, by ring⟩

/-! ### 3. Frobenius cap, conditioning factor, and Jacobian deletion count -/

theorem resampling_basic_bounds (p N d : ℕ) :
    (N ^ 2 ≤ p → p * N ^ 2 ≤ p ^ 2) ∧
    (2 ≤ N → (N : ℚ) / ((N : ℚ) - 1) ≤ 2) ∧
    2 * (3 * d) = 6 * d := by
  refine ⟨fun h => by nlinarith, fun h => ?_, by ring⟩
  have hNq : (2 : ℚ) ≤ (N : ℚ) := by exact_mod_cast h
  have hpos : (0 : ℚ) < (N : ℚ) - 1 := by linarith
  rw [div_le_iff₀ hpos]
  linarith

/-! ### 4. Cube-scaling invariance of the Jacobian determinant `J` -/

theorem jacobian_common_factor_scale {R : Type*} [CommRing R]
    (D S T Ds Ss Ts Dt St Tt c cs ct : R) :
    let det3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : R) : R :=
      a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)
    det3 (c * D) (c * S) (c * T)
      (c * Ds + cs * D) (c * Ss + cs * S) (c * Ts + cs * T)
      (c * Dt + ct * D) (c * St + ct * S) (c * Tt + ct * T) =
    c ^ 3 * det3 D S T Ds Ss Ts Dt St Tt := by
  dsimp only
  ring

end ArkLib.Research.ProximityGap.Frontier.PaleyPencilResampling
