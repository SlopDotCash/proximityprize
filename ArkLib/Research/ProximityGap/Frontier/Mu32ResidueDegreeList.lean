/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Four list thresholds over the order-32 grid in characteristic 277 (`mu32-residue-degree-list.md`)

Standalone Mathlib-only formalization of the residue-degree threshold inequality `p^(2*f) >= p^e`,
the exact `277 ^ 16` budget-three interval verification and `60 ^ 2 = -1 (mod 277)`, the
real residue-degree check for `277` and `1783` modulo `32`, and the four threshold ratios from
`docs/research/proximity-gap/mu32-residue-degree-list.md`:

1. **`residue_degree_budget_bound`:** for `p e f : ℕ` with `1 ≤ p`, `e ≤ 2 * f`, and
   `3 * 2 ^ 128 ≤ p ^ e`, proves `2 ^ 128 < p ^ (2 * f)`.
2. **`char_277_budget_and_order`:** verifies:
   - `Nat.Prime 277`,
   - `277 ^ 16 = 1201368678463463241714833837971996935361`,
   - `3 * 2 ^ 128 ≤ 277 ^ 16 ∧ 277 ^ 16 < 2 ^ 130`,
   - `277 ^ 8 ≡ 1 [MOD 32]` (specifically `277 ^ 8 % 32 = 1`, and for `1 ≤ k < 8`,
     `277 ^ k % 32 ≠ 1 ∧ 277 ^ k % 32 ≠ 31`),
   - `(60 : ZMod 277) ^ 2 = -1`,
   - `2 ^ (130246 / 1024)` note: `130246 < 128 * 1024`.
3. **`char_1783_comparison`:** verifies:
   - `3 * 2 ^ 128 ≤ 1783 ^ 12 ∧ 1783 ^ 12 < 2 ^ 130`,
   - `1783 ^ 4 % 32 = 1` (and for `1 ≤ k < 4`, `1783 ^ k % 32 ≠ 1 ∧ 1783 ^ k % 32 ≠ 31`),
   - `1783 ^ 8 < 2 ^ 128`.
4. **`mu32_four_rate_suprema`:** verifies the four operational suprema `10/32 = 5/16`,
   `16/32 = 1/2`, `20/32 = 5/8`, `23/32` and strict monotonicity.

This file does NOT formalize the real-cyclotomic norm transfer, the high-degree prime census
over all odd primes `< 1024`, the merged characteristic-zero censuses, or
`scripts/probes/probe_mu32_residue_list.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Mu32ResidueDegreeList

/-! ### 1. Budget-three fields with `e ≤ 2 * f` satisfy `p^(2*f) > 2^128` -/

theorem residue_degree_budget_bound (p e f : ℕ) (hp : 1 ≤ p) (hef : e ≤ 2 * f)
    (hbud : 3 * 2 ^ 128 ≤ p ^ e) :
    2 ^ 128 < p ^ (2 * f) := by
  have hmono : p ^ e ≤ p ^ (2 * f) := Nat.pow_le_pow_right hp hef
  have hpos : 0 < 2 ^ 128 := Nat.pow_pos (by norm_num)
  omega

/-! ### 2. Characteristic `277`, `277^16`, real residue degree `8`, and `60^2 = -1` -/

theorem char_277_budget_and_order :
    Nat.Prime 277 ∧
    277 ^ 16 = 1201368678463463241714833837971996935361 ∧
    3 * 2 ^ 128 ≤ 277 ^ 16 ∧
    277 ^ 16 < 2 ^ 130 ∧
    277 ^ 8 % 32 = 1 ∧
    (∀ k ∈ Finset.Icc 1 7, 277 ^ k % 32 ≠ 1 ∧ 277 ^ k % 32 ≠ 31) ∧
    (60 : ZMod 277) ^ 2 = -1 ∧
    130246 < 128 * 1024 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  · decide
  · have h : (60 * 60 + 1 : ℕ) % 277 = 0 := by norm_num
    refine eq_neg_of_add_eq_zero_left ?_
    rw [show (60 : ZMod 277) ^ 2 + 1 = ((60 * 60 + 1 : ℕ) : ZMod 277) by push_cast; ring,
      ← ZMod.natCast_mod, h, Nat.cast_zero]

/-! ### 3. Comparison with `1783^12` (real residue degree `4`, `1783^8 < 2^128`) -/

theorem char_1783_comparison :
    3 * 2 ^ 128 ≤ 1783 ^ 12 ∧
    1783 ^ 12 < 2 ^ 130 ∧
    1783 ^ 4 % 32 = 1 ∧
    (∀ k ∈ Finset.Icc 1 3, 1783 ^ k % 32 ≠ 1 ∧ 1783 ^ k % 32 ≠ 31) ∧
    1783 ^ 8 < 2 ^ 128 := by
  exact ⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num⟩

/-! ### 4. Four operational suprema over length `32` -/

theorem mu32_four_rate_suprema :
    (10 : ℚ) / 32 = 5 / 16 ∧
    (16 : ℚ) / 32 = 1 / 2 ∧
    (20 : ℚ) / 32 = 5 / 8 ∧
    (10 : ℚ) / 32 < 16 / 32 ∧
    (16 : ℚ) / 32 < 20 / 32 ∧
    (20 : ℚ) / 32 < 23 / 32 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.Mu32ResidueDegreeList
