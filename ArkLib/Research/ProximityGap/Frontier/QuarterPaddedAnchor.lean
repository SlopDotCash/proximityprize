/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# One more agreement at rate one quarter with four reserved fibres (`quarter-padded-anchor.md`)

Standalone Mathlib-only formalization of the reciprocal-tree factor identity, the quarter-turn
indicator equality, the distributed-anchor slot/degree bounds, the exact inclusion-exclusion
signature sum and class floor, and the pair-collision budget inequality from
`docs/research/proximity-gap/quarter-padded-anchor.md`
(`scripts/probes/probe_quarter_padded_anchor.py`):

1. **`reciprocal_tree_factor_identity`:** over any commutative ring `R`, for `x, xi` with
   `x * xi = 1`, verifies `(1 - x) (1 - xi) * (1 + x) (1 + xi) = (1 - x^2) (1 - xi^2)`
   (giving `U_{2j} = U_j U_{128-j}` when `x = zeta^j`, `xi = zeta^(-j)`, `zeta^128 = -1`).
2. **`quarter_turn_opposite_equal`:** over `ℤ`, proves `a + b = c + d ∧ a + d = b + c →
   a = c ∧ b = d`.
3. **`padded_anchor_slot_and_collision_bounds`:** verifies `m = 2^22`, `s = 3 m / 8 = 1,572,864`,
   `4 (m - 2 s) = m`, `189 m = 792,723,456`, `65 m - 1 < 67 m`, and proves for every
   `1 <= B <= 2^127` and `q >= 2^128 * B` (with `K = B + B / 32 + 1`) that `K <= 3 B`,
   `q - 256 >= 2^127 * B`, and `64 * (K * (K - 1) / 2) < (q - 256) * (K - B)`.
4. **`padded_anchor_signature_table`:** verifies the exact quoted inclusion-exclusion total
   `4 sumU - 2 sumO - 4 sumQ = 23,545,569,754,920,010,404,929,479,305,832,097,093,932` and the
   pigeonhole class floor
   `ceil(total / 128) = 183,949,763,710,312,581,288,511,557,076,813,258,547` (without regenerating
   the reciprocal-tree DP counts `sumU`, `sumO`, `sumQ`).

This file does NOT formalize the reciprocal-tree DP enumeration (`sumU`, `sumO`, `sumQ`), the
`66`-subset signature uniqueness argument, the averaging over `z` outside `V`, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterPaddedAnchor

/-! ### 1. Reciprocal-tree identity `U_{2j} = U_j U_{128-j}` -/

theorem reciprocal_tree_factor_identity {R : Type*} [CommRing R] (x xi : R) :
    ((1 - x) * (1 - xi)) * ((1 + x) * (1 + xi)) = (1 - x ^ 2) * (1 - xi ^ 2) := by
  ring

/-! ### 2. Quarter-turn opposite-site equality -/

theorem quarter_turn_opposite_equal (a b c d : ℤ)
    (h1 : a + b = c + d) (h2 : a + d = b + c) :
    a = c ∧ b = d := by
  omega

/-! ### 3. Distributed-anchor slots and pair-collision budget inequality -/

theorem padded_anchor_slot_and_collision_bounds (B q : ℕ)
    (hB1 : 1 ≤ B) (hB2 : B ≤ 2 ^ 127) (hq : 2 ^ 128 * B ≤ q) :
    let m : ℕ := 2 ^ 22
    let s : ℕ := 3 * m / 8
    let K : ℕ := B + B / 32 + 1
    s = 1572864 ∧
    4 * (m - 2 * s) = m ∧
    189 * m = 792723456 ∧
    65 * m - 1 < 67 * m ∧
    K ≤ 3 * B ∧
    2 ^ 127 * B ≤ q - 256 ∧
    64 * (K * (K - 1) / 2) < (q - 256) * (K - B) := by
  dsimp only
  have hK3 : B + B / 32 + 1 ≤ 3 * B := by omega
  have hqsub : 2 ^ 127 * B ≤ q - 256 := by omega
  have hcol : 64 * ((B + B / 32 + 1) * (B + B / 32 + 1 - 1) / 2) <
      (q - 256) * (B + B / 32 + 1 - B) := by
    have h1 : 64 * ((B + B / 32 + 1) * (B + B / 32 + 1 - 1) / 2) ≤
        32 * (B + B / 32 + 1) * (B + B / 32 + 1) := by
      have hsub : B + B / 32 + 1 - 1 ≤ B + B / 32 + 1 := Nat.sub_le _ _
      have hdiv : 2 * ((B + B / 32 + 1) * (B + B / 32 + 1 - 1) / 2) ≤
          (B + B / 32 + 1) * (B + B / 32 + 1 - 1) := Nat.mul_div_le _ 2
      nlinarith
    have h2 : 32 * (B + B / 32 + 1) * (B + B / 32 + 1) ≤ 288 * B ^ 2 := by
      have hsq := Nat.mul_le_mul hK3 hK3
      nlinarith
    have h3 : B < 32 * (B + B / 32 + 1 - B) := by omega
    have h4 : 32 * (288 * B ^ 2) < (2 ^ 127 * B) * B := by
      have : 9216 < 2 ^ 127 := by norm_num
      nlinarith
    have h5 : (2 ^ 127 * B) * B < (2 ^ 127 * B) * (32 * (B + B / 32 + 1 - B)) :=
      Nat.mul_lt_mul_of_pos_left h3 (by positivity)
    have h6 : (2 ^ 127 * B) * (B + B / 32 + 1 - B) ≤ (q - 256) * (B + B / 32 + 1 - B) :=
      Nat.mul_le_mul_right _ hqsub
    nlinarith
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hK3, hqsub, hcol⟩

/-! ### 4. Exact inclusion-exclusion table sum and pigeonhole class floor -/

theorem padded_anchor_signature_table :
    let sumU : ℕ := 5888254139253195150710231567869808935050
    let sumO : ℕ := 2577469154278345318793672152006332266
    let sumQ : ℕ := 572965946053376818464905335781495434
    let tot : ℕ := 4 * sumU - 2 * sumO - 4 * sumQ
    let floorCls : ℕ := 183949763710312581288511557076813258547
    tot = 23545569754920010404929479305832097093932 ∧
    (tot + 127) / 128 = floorCls := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterPaddedAnchor
