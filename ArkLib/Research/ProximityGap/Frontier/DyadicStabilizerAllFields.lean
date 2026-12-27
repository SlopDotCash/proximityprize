/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Stabilizer punctures over all prime fields admitting the grid (`dyadic-stabilizer-all-fields.md`)

Standalone Mathlib-only formalization of the small-coset pool counting inequality, the binomial and
factorial bounds entering `R`, the simplified ratio identity for (2), and the asymptotic exponent
check from `docs/research/proximity-gap/dyadic-stabilizer-all-fields.md`:

1. **`small_coset_pool_count`:** for `b u m : ℕ` with `1 ≤ m` and `u ≤ b` (putting `M = 8 * m`
   and `n = b * M`), if `2 * b * m ≤ 8 * u * m + (b - u) * m` (i.e.
   `n / 4 ≤ u * M + (b - u) * (M / 8)`), proves `b ≤ 7 * u` and `b ≤ 8 * u`.
2. **`stabilizer_ratio_simplification`:** over `ℚ`, for `Q M n P : ℚ` with `0 < M`, `0 < n`, and
   `s h : ℕ` with `s ≤ h`, proves
   `8 * Q ^ (s + 1) * M ^ h * (16 ^ s * (n * P)) / ((n / 32) * (M / 16) ^ s) =`
   `256 * Q ^ (s + 1) * 256 ^ s * M ^ (h - s) * P`.
3. **`stabilizer_R_upper_bound`:** for `s : ℕ`, proves
   `(s + 1)! * ∏ i : Fin (s + 1), Nat.choose s i.val ≤ (s + 1) ^ (s + 1) * 2 ^ (s * (s + 1))`.
4. **`stabilizer_exponent_check`:** verifies over `ℚ` that `3 / 100 - 1 / 2 = -47 / 100` and
   `-47 / 100 < 0`.

This file does NOT formalize the stabilizer descent determinant lift, the dyadic count `Q^{s+1}M^h`,
the omitted-hit incidence lower bound, or the asymptotic parameter selection
`s = ⌊L / (100 log_2 L)⌋`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.DyadicStabilizerAllFields

/-! ### 1. Counting small cosets with at least `m = M / 8` errors -/

theorem small_coset_pool_count (b u m : ℕ) (hm : 1 ≤ m) (hub : u ≤ b)
    (herr : 2 * b * m ≤ 8 * u * m + (b - u) * m) :
    b ≤ 7 * u ∧ b ≤ 8 * u := by
  have heq : 8 * u + (b - u) = 7 * u + b := by omega
  have h1 : (2 * b) * m ≤ (7 * u + b) * m := by
    rw [← heq]
    calc (2 * b) * m = 2 * b * m := rfl
      _ ≤ 8 * u * m + (b - u) * m := herr
      _ = (8 * u + (b - u)) * m := by ring
  have h2 : 2 * b ≤ 7 * u + b := Nat.le_of_mul_le_mul_right h1 (by omega)
  exact ⟨by omega, by omega⟩

/-! ### 2. Ratio simplification for the upper bound in (2) -/

theorem stabilizer_ratio_simplification (Q M n P : ℚ) (s h : ℕ)
    (hM : 0 < M) (hn : 0 < n) (hsh : s ≤ h) :
    8 * Q ^ (s + 1) * M ^ h * (16 ^ s * (n * P)) / ((n / 32) * (M / 16) ^ s) =
      256 * Q ^ (s + 1) * 256 ^ s * M ^ (h - s) * P := by
  have hMne : M ≠ 0 := ne_of_gt hM
  have hnne : n ≠ 0 := ne_of_gt hn
  have hsplit : M ^ h = M ^ (h - s) * M ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hsh]
  rw [hsplit, div_pow, show (256 : ℚ) ^ s = 16 ^ s * 16 ^ s by rw [← mul_pow]; norm_num]
  field_simp [hMne, hnne]
  ring

/-! ### 3. Elementary upper bound on `R = (s+1)! * ∏ C(s, i)` -/

theorem stabilizer_R_upper_bound (s : ℕ) :
    Nat.factorial (s + 1) * (∏ i : Fin (s + 1), Nat.choose s i.val) ≤
      (s + 1) ^ (s + 1) * 2 ^ (s * (s + 1)) := by
  have hfac : Nat.factorial (s + 1) ≤ (s + 1) ^ (s + 1) := by
    induction s with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      have hmono : (k + 1) ^ (k + 1) ≤ (k + 2) ^ (k + 1) :=
        Nat.pow_le_pow_left (by omega) _
      exact Nat.mul_le_mul_left (k + 2) (le_trans ih hmono)
  have hprod : (∏ i : Fin (s + 1), Nat.choose s i.val) ≤ 2 ^ (s * (s + 1)) := by
    have hch : ∀ i : Fin (s + 1), Nat.choose s i.val ≤ 2 ^ s := fun i => by
      have hsum : ∑ j ∈ Finset.range (s + 1), Nat.choose s j = 2 ^ s :=
        Nat.sum_range_choose s
      calc Nat.choose s i.val
          ≤ ∑ j ∈ Finset.range (s + 1), Nat.choose s j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr i.isLt)
        _ = 2 ^ s := hsum
    calc (∏ i : Fin (s + 1), Nat.choose s i.val)
        ≤ ∏ _i : Fin (s + 1), 2 ^ s := by
          exact Finset.prod_le_prod (fun i _ => hch i)
      _ = (2 ^ s) ^ (s + 1) := by simp
      _ = 2 ^ (s * (s + 1)) := by rw [← pow_mul]
  exact Nat.mul_le_mul hfac hprod

/-! ### 4. Asymptotic log-ratio coefficient -/

theorem stabilizer_exponent_check :
    (3 : ℚ) / 100 - 1 / 2 = -47 / 100 ∧ (-47 : ℚ) / 100 < 0 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.DyadicStabilizerAllFields
