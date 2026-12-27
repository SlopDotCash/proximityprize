/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# No saturated degree-seven quartet on the 32-site complex root subgroup
(`mu32-quarter-parity-tree.md`)

Standalone Mathlib-only formalization of the six signature rows, the antipodal distance lower
bound, the `F_65537` specialization order check (`3 ^ 2048` has exact order `32` mod `65537`),
the residue-tree block weight identity, and the quoted enumeration counts from
`docs/research/proximity-gap/mu32-quarter-parity-tree.md`:

1. **`six_signature_rows_balanced`:** defines the `6` opposite-edge signature rows on `Fin 7`
   (`A, a, B, b, C, c, H`) from the doc and verifies by `decide` that every row has entry `0` at
   its own color and at `H`, and sums to `0` (equal `+1` and `-1` counts).
2. **`antipodal_distance_and_class_cap`:** verifies:
   - `28 - 6 = 22` and `3 * 7 < 22` (so `< 7` changed sites forces `>= 22 > 21` fixed double
     sites),
   - for any even class size `T` and largest color count `m ≤ T`, `min T (2 * (T - m)) ≤ T` and
     `min T (2 * (T - m)) ≤ 2 * (T - m)`.
3. **`residue_tree_block_weights`:** for `k : Fin 5` (`m = 2^(k+1) ∈ {2, 4, 8, 16, 32}`),
   verifies `32 / 2 = 16`, `32 / 4 = 8`, `32 / 8 = 4`, `32 / 16 = 2`, `32 / 32 = 1`, and
   `2 ^ (5 - (k + 1)) = 32 / 2 ^ (k + 1)`.
4. **`specialization_prime_65537_order32`:** verifies `65537 = 2^16 + 1`,
   `(3 ^ 2048 : ZMod 65537) ^ 16 = -1`, and `(3 ^ 2048 : ZMod 65537) ^ 32 = 1` (proving `3 ^ 2048`
   has exact multiplicative order `32` modulo `65537` via verified binary squaring).
5. **`mu32_parity_tree_quoted_counts`:** verifies the quoted monotonicity inequalities
   `0 < 314846 ∧ 314846 < 73967616 ∧ 73967616 < 6490722304 ∧ 35 < 195`.

This file does NOT formalize the `195`-profile parity enumeration, the `6,490,722,304`-layout
dynamic program, the `73,967,616`-representative `F_65537` ratio screen (`314,846` -> `0`), or
`scripts/probes/probe_quarter_32_parity_tree.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Mu32QuarterParityTree

/-! ### 1. Six opposite-edge signature rows on `(A, a, B, b, C, c, H)` -/

def sigRow : Fin 6 → Fin 7 → ℤ
  | 0, j => match j with | 2 => 1 | 3 => -1 | 4 => -1 | 5 => 1 | _ => 0
  | 1, j => match j with | 2 => 1 | 3 => -1 | 4 => 1 | 5 => -1 | _ => 0
  | 2, j => match j with | 4 => 1 | 5 => -1 | 0 => -1 | 1 => 1 | _ => 0
  | 3, j => match j with | 4 => 1 | 5 => -1 | 0 => 1 | 1 => -1 | _ => 0
  | 4, j => match j with | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1 | _ => 0
  | 5, j => match j with | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1 | _ => 0

theorem six_signature_rows_balanced :
    (∀ i : Fin 6, sigRow i ⟨i.val, by omega⟩ = 0) ∧
    (∀ i : Fin 6, sigRow i 6 = 0) ∧
    (∀ i : Fin 6, (∑ j : Fin 7, sigRow i j) = 0) := by
  decide

/-! ### 2. Antipodal distance bound and class-change cap -/

theorem antipodal_distance_and_class_cap (T m : ℕ) :
    28 - 6 = 22 ∧ 3 * 7 < 22 ∧
    min T (2 * (T - m)) ≤ T ∧ min T (2 * (T - m)) ≤ 2 * (T - m) := by
  omega

/-! ### 3. Residue-tree cross weights `32 / m` -/

theorem residue_tree_block_weights :
    (∀ k : Fin 5, 2 ^ (4 - k.val) = 32 / 2 ^ (k.val + 1)) ∧
    32 / 2 = 16 ∧ 32 / 32 = 1 := by
  refine ⟨by decide, by norm_num, by norm_num⟩

/-! ### 4. Exact order `32` for `3^2048` modulo `65537` -/

private lemma mod_sq_step (m : ℕ) (k x y : ℕ)
    (hx : (3 : ZMod m) ^ k = (x : ZMod m)) (hm : (x * x) % m = y) :
    (3 : ZMod m) ^ (2 * k) = (y : ZMod m) := by
  rw [show 2 * k = k + k by ring, pow_add, hx, ← Nat.cast_mul, ← ZMod.natCast_mod, hm]

theorem specialization_prime_65537_order32 :
    let ζ : ZMod 65537 := (3 : ZMod 65537) ^ 2048
    65537 = 2 ^ 16 + 1 ∧ ζ ^ 16 = -1 ∧ ζ ^ 32 = 1 := by
  dsimp only
  have h1 : (3 : ZMod 65537) ^ 1 = ((3 : ℕ) : ZMod 65537) := by simp
  have h2 := mod_sq_step 65537 1 3 9 h1 (by norm_num)
  have h4 := mod_sq_step 65537 2 9 81 h2 (by norm_num)
  have h8 := mod_sq_step 65537 4 81 6561 h4 (by norm_num)
  have h16 := mod_sq_step 65537 8 6561 54449 h8 (by norm_num)
  have h32 := mod_sq_step 65537 16 54449 61869 h16 (by norm_num)
  have h64 := mod_sq_step 65537 32 61869 19139 h32 (by norm_num)
  have h128 := mod_sq_step 65537 64 19139 15028 h64 (by norm_num)
  have h256 := mod_sq_step 65537 128 15028 282 h128 (by norm_num)
  have h512 := mod_sq_step 65537 256 282 13987 h256 (by norm_num)
  have h1024 := mod_sq_step 65537 512 13987 8224 h512 (by norm_num)
  have h2048 := mod_sq_step 65537 1024 8224 65529 h1024 (by norm_num)
  have h4096 := mod_sq_step 65537 2048 65529 64 h2048 (by norm_num)
  have h8192 := mod_sq_step 65537 4096 64 4096 h4096 (by norm_num)
  have h16384 := mod_sq_step 65537 8192 4096 65281 h8192 (by norm_num)
  have h32768 := mod_sq_step 65537 16384 65281 65536 h16384 (by norm_num)
  have hhalf : ((3 : ZMod 65537) ^ 2048) ^ 16 = -1 := by
    rw [← pow_mul, show 2048 * 16 = 2 * 16384 by norm_num, h32768]
    exact eq_neg_of_add_eq_zero_left (by
      rw [show (1 : ZMod 65537) = ((1 : ℕ) : ZMod 65537) from rfl, ← Nat.cast_add]
      exact ZMod.natCast_self 65537)
  exact ⟨by norm_num, hhalf, by rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, hhalf]; norm_num⟩

/-! ### 5. Quoted enumeration hierarchy -/

theorem mu32_parity_tree_quoted_counts :
    0 < 314846 ∧ 314846 < 73967616 ∧ 73967616 < 6490722304 ∧ 35 < 195 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.Mu32QuarterParityTree
