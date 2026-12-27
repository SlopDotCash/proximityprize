/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Exactly 107 bad labels at eight agreements (`affine-core-prices.md`)

Standalone Mathlib-only formalization of the forbidden-scalar count, disjoint-label identity,
cyclic exponent-block partitions on `Z/32Z`, and the final `108`-label pricing contradiction from
`docs/research/proximity-gap/affine-core-prices.md`:

1. **`forbidden_choice_bound`:** defining
   `forb j = 1 + 2 * j + 32 * j * (1 + j * (j - 1) / 2) + 64 * (j * (j - 1) / 2)`, proves
   `forb 3 = 583`, `forb 4 = 1289`, and `forb j ≤ 1289` for every `j ≤ 4`.
2. **`disjoint_label_total_identity`:** for `t, h : ℕ` with `1 ≤ t`, `h ≤ t`, and
   `h * (t - 1) + (t - h) = 32`, proves over `ℤ` that
   `(t - 1) * (h * (h - 1)) + h * (t - h) + (t - 1) = h * (33 - t) + (t - 1)`,
   yielding `107` at `(t, h) = (8, 4)` and `136` at `(t, h) = (7, 5)`.
3. **`cyclic_block_partitions_z32`:** verifies directly on `Z/32Z` (via `List.Nodup`):
   - for `t = 8, h = 4` (`A = [0,4,9,13,18,22,27]`, `E = [8,17,26,31]`): the four shifts
     `A + j` (`0 ≤ j < 4`) together with `E` partition all 32 residues, and the four inverse
     shifts `E - j` (`0 ≤ j < 4`) are pairwise disjoint and avoid `A`;
   - for `t = 7, h = 5` (`A = [0,5,10,16,21,26]`, `E = [15,31]`): the five shifts `A + j`
     (`0 ≤ j < 5`) together with `E` partition all 32 residues, and the five inverse shifts
     `E - j` (`0 ≤ j < 5`) are pairwise disjoint and avoid `A`.
4. **`no_108_pricing_contradiction`:** verifies the quoted witness-price identities
   `7 * C(8, 2) - 2 * (C(5, 2) + C(4, 2)) = 164`, `5 * 20 + 7 * 16 = 212`, `212 - 164 = 48`,
   `108 * 164 - 35 * C(32, 2) = 352`, and proves for all `a, b, l : ℕ` with `a ≤ 3`,
   `a + b ≤ 12`, and `a + b ≤ l + 3` that
   `100 * a + 50 * b - 48 * l ≤ 52 * a + 2 * b + 144 ≤ 324 < 352` (over `ℤ`),
   refuting `108 * 164 ≤ 35 * C(32, 2) + 100 * a + 50 * b - 48 * l`.

This file does NOT formalize the recursive line-removal DP (`88, 88, 108, 109, 101, 108, 102`),
the excluded-marking re-run reducing `108` to `107`, the `n = 16, t = 5` bound `80`, the
combinatorial graph-degree argument giving `a ≤ 3, a + b ≤ 12, l ≥ a + b - 3`, or
`scripts/probes/probe_affine_core_prices.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.AffineCorePrices

/-! ### 1. Forbidden-choice count for choosing `a_j` -/

private def forb (j : ℕ) : ℕ :=
  1 + 2 * j + 32 * j * (1 + j * (j - 1) / 2) + 64 * (j * (j - 1) / 2)

theorem forbidden_choice_bound :
    forb 3 = 583 ∧ forb 4 = 1289 ∧ (∀ j : ℕ, j ≤ 4 → forb j ≤ 1289) := by
  refine ⟨by decide, by decide, ?_⟩
  intro j hj
  interval_cases j <;> decide

/-! ### 2. Disjoint-label construction total -/

theorem disjoint_label_total_identity (t h : ℕ)
    (ht : 1 ≤ t) (hh : h ≤ t) (hpart : h * (t - 1) + (t - h) = 32) :
    ((t - 1 : ℤ) * ((h : ℤ) * (h - 1)) + (h : ℤ) * (t - h) + (t - 1 : ℤ) =
      (h : ℤ) * (33 - t) + (t - 1 : ℤ)) := by
  have hp : (h : ℤ) * ((t : ℤ) - 1) + ((t : ℤ) - (h : ℤ)) = 32 := by
    have : ((h * (t - 1) + (t - h) : ℕ) : ℤ) = 32 := by exact_mod_cast hpart
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ht, Nat.cast_sub hh] at this
    simpa using this
  nlinarith

theorem disjoint_label_values :
    (8 - 1) * (4 * (4 - 1)) + 4 * (8 - 4) + (8 - 1) = 107 ∧
    (7 - 1) * (5 * (5 - 1)) + 5 * (7 - 5) + (7 - 1) = 136 := by
  norm_num

/-! ### 3. Disjointness of cyclic blocks and inverse shifts mod 32 -/

private def a8 : List ℕ := [0, 4, 9, 13, 18, 22, 27]
private def e8 : List ℕ := [8, 17, 26, 31]
private def a7 : List ℕ := [0, 5, 10, 16, 21, 26]
private def e7 : List ℕ := [15, 31]

private def shifts (xs : List ℕ) (h : ℕ) : List ℕ :=
  (List.range h).flatMap (fun j => xs.map (fun x => (x + j) % 32))

private def invShifts (xs : List ℕ) (h : ℕ) : List ℕ :=
  (List.range h).flatMap (fun j => xs.map (fun x => (x + 32 - j) % 32))

theorem cyclic_block_partitions_z32 :
    (shifts a8 4 ++ e8).length = 32 ∧
    (shifts a8 4 ++ e8).Nodup ∧
    (shifts a8 4 ++ e8).all (· < 32) = true ∧
    (invShifts e8 4 ++ a8).Nodup ∧
    (shifts a7 5 ++ e7).length = 32 ∧
    (shifts a7 5 ++ e7).Nodup ∧
    (shifts a7 5 ++ e7).all (· < 32) = true ∧
    (invShifts e7 5 ++ a7).Nodup := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-! ### 4. Final `108`-label pricing contradiction -/

theorem no_108_pricing_contradiction (a b l : ℕ)
    (ha : a ≤ 3) (hab : a + b ≤ 12) (hl : a + b ≤ l + 3) :
    7 * Nat.choose 8 2 - 2 * (Nat.choose 5 2 + Nat.choose 4 2) = 164 ∧
    5 * 20 + 7 * 16 = 212 ∧
    212 - 164 = 48 ∧
    108 * 164 - 35 * Nat.choose 32 2 = 352 ∧
    100 * (a : ℤ) + 50 * b - 48 * l ≤ 52 * a + 2 * b + 144 ∧
    52 * (a : ℤ) + 2 * b + 144 ≤ 324 ∧
    324 < 352 ∧
    ¬ (108 * 164 ≤ 35 * (Nat.choose 32 2 : ℤ) + 100 * a + 50 * b - 48 * l) := by
  have hc8 : Nat.choose 8 2 = 28 := by decide
  have hc5 : Nat.choose 5 2 = 10 := by decide
  have hc4 : Nat.choose 4 2 = 6 := by decide
  have hc32 : Nat.choose 32 2 = 496 := by decide
  rw [hc8, hc5, hc4, hc32]
  omega

end ArkLib.Research.ProximityGap.Frontier.AffineCorePrices
