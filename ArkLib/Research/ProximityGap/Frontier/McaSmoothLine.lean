/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# The residual line occurs on smooth grids at budget plus one (`mca-smooth-line.md`)

Standalone Mathlib-only formalization of the `s = 32` agreement table at `n = 2 ^ 30`, the
pigeonhole/determinant/Sidon inequalities, the ordered-difference algebraic implication in any
field `K`, and the support lower bound `2 ^ 128 < Nat.choose 512 256` from
`docs/research/proximity-gap/mca-smooth-line.md`:

1. **`smooth_line_s32_table`:** verifies at `n = 2 ^ 30`, `s = 32`, `k = n / r` for
   `r ∈ {2, 4, 8, 16}` that `k + 2 * s` equals `536870976`, `268435520`, `134217792`, `67108928`.
2. **`smooth_line_pigeonhole_bounds`:** verifies:
   - `2 * 2 ^ 256 < 17 ^ 64`,
   - `128 ^ 64 < (2 ^ 250) ^ 2`,
   - `257 ≤ 277 - 15`,
   - `2 * (2 ^ 256 - 1) < 2 ^ 257`,
   - `Nat.Prime 277`,
   - `2 * (277 ^ 2 - 1) < 2 ^ 18`.
3. **`smooth_line_sidon_log_pair`:** over any field `K`, for `a b c d : K` with `a ≠ b`,
   `a + d = c + b`, and `a * d = c * b`, proves `a = c ∧ d = b`.
4. **`smooth_line_support_count`:** proves `2 ^ 128 < Nat.choose 512 256` via
   `2 ^ 512 ≤ 513 * Nat.choose 512 256`.

This file does NOT formalize the cyclotomic determinant Smith-normal-form argument, the
elementary-symmetric independence over `μ_N`, the pullback word decomposition, or
`scripts/probes/probe_mca_smooth_line.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaSmoothLine

/-! ### 1. Table of hit counts at `n = 2 ^ 30`, `s = 32` -/

theorem smooth_line_s32_table :
    let n : ℕ := 2 ^ 30
    let s : ℕ := 32
    n / 2 + 2 * s = 536870976 ∧
    n / 4 + 2 * s = 268435520 ∧
    n / 8 + 2 * s = 134217792 ∧
    n / 16 + 2 * s = 67108928 := by
  norm_num

/-! ### 2. Pigeonhole, determinant, and Sidon modulus bounds -/

theorem smooth_line_pigeonhole_bounds :
    2 * 2 ^ 256 < 17 ^ 64 ∧
    128 ^ 64 < (2 ^ 250) ^ 2 ∧
    257 ≤ 277 - 15 ∧
    2 * (2 ^ 256 - 1) < 2 ^ 257 ∧
    Nat.Prime 277 ∧
    2 * (277 ^ 2 - 1) < 2 ^ 18 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  have hpos : 0 < 2 ^ 256 := Nat.pow_pos (by norm_num)
  have h257 : 2 ^ 257 = 2 * 2 ^ 256 := by rw [pow_succ']
  omega

/-! ### 3. Unordered-pair equality implies `(a, b) = (c, d)` when `a ≠ b` -/

theorem smooth_line_sidon_log_pair {K : Type*} [Field K] (a b c d : K)
    (hab : a ≠ b) (hsum : a + d = c + b) (hprod : a * d = c * b) :
    a = c ∧ d = b := by
  have hfac : (a - c) * (a - b) = 0 := by
    calc (a - c) * (a - b) = a * (a + d - c - b) - (a * d - c * b) := by ring
      _ = 0 := by rw [hsum, hprod]; ring
  have hac : a = c := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hab))
  exact ⟨hac, by linear_combination hsum - hac⟩

/-! ### 4. Support lower bound `2 ^ 128 < Nat.choose 512 256` -/

theorem smooth_line_support_count :
    2 ^ 128 < Nat.choose 512 256 := by
  have hsum : ∑ k ∈ Finset.range 513, Nat.choose 512 k = 2 ^ 512 := Nat.sum_range_choose 512
  have hle : ∑ k ∈ Finset.range 513, Nat.choose 512 k ≤
      ∑ _k ∈ Finset.range 513, Nat.choose 512 256 :=
    Finset.sum_le_sum fun k _ => Nat.choose_le_middle k 512
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  rw [hsum] at hle
  have hpow : 513 * 2 ^ 128 < 2 ^ 512 := by
    have h1 : 513 * 2 ^ 128 < 2 ^ 10 * 2 ^ 128 :=
      Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
    have h2 : 2 ^ 10 * 2 ^ 128 = 2 ^ 138 := by rw [← pow_add]
    have h3 : 2 ^ 138 < 2 ^ 512 := Nat.pow_lt_pow_right (by omega) (by omega)
    exact lt_trans (h2 ▸ h1) h3
  exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hpow hle) (Nat.zero_le 513)

end ArkLib.Research.ProximityGap.Frontier.McaSmoothLine
