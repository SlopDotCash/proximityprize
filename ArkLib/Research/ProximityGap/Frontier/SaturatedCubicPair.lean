/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Fifteen cubic labels through a fixed pair (`saturated-cubic-pair.md`)

Standalone Mathlib-only formalization of the `F_65537` primitive 16th-root checks, the subset and
cyclotomic-norm transfer counts (`C(16, 7) = 11440`, `C(16, 8) = 12870`, `6^3 * 48^2 < 2^19`,
`(2^19)^8 = 2^152`), all nine fresh-hit algebraic identities over any field `K` with `h^2 = -1`,
and the locator-pencil price checks from `docs/research/proximity-gap/saturated-cubic-pair.md`:

1. **`saturated_cubic_f65537_root`:** over `ZMod 65537`, verifies `Nat.Prime 65537`,
   `(3 : ZMod 65537) ^ 4096 = 64`, `(64 : ZMod 65537) ^ 8 = -1`, `(64 : ZMod 65537) ^ 16 = 1`,
   and `(3 : ZMod 65537) ^ 16 ≠ 1`.
2. **`saturated_cubic_subset_counts`:** verifies `Nat.choose 16 7 = 11440`,
   `Nat.choose 16 8 = 12870`, `3 * (4 + 1) = 15`, `6 ^ 3 * 48 ^ 2 < 2 ^ 19`, and
   `(2 ^ 19) ^ 8 = 2 ^ 152`.
3. **`saturated_cubic_fresh_identities`:** over any field `K`, for `h x q : K` with
   `h ^ 2 = -1`, `3 ≠ 0`, `1 + h ≠ 0`, setting `y = (x + 3 * h) / (3 * (1 + h))`:
   - sites `14, 15`: `3 * y + (-3) * y = 0`, `x + 3 * h * 1 = 3 * y + 3 * h * y`,
     `(1 - h) * x + 3 * (1 + h) = 3 * y + 3 * y`;
   - first head (`-h*q`): `h * q + (-h * q) * 1 = 0` and
     `(1 - h) * (-q) + (-h * q) * (1 + h) = 0`;
   - second head (`-q`): `q + (-q) * 1 = 0` and
     `(1 - h) * (-q) + (-q) * (1 + h) = -q + (-q) * 1`;
   - third head (`h*q`): `(1 - h) * q + h * q * (1 + h) = 0` and
     `(1 - h) * (h * q) + h * q * (1 + h) = h * q + h * q * 1`.
4. **`saturated_cubic_pencil_drops`:** verifies `165 - 119 = 46`, `0 + 1 + 1 + 1 + 1 = 4`,
   `1 + 1 + 2 = 4`, and `3 * 16 = 48`.

This file does NOT formalize the exhaustive 11,440/12,870 minor rank check
(`scripts/probes/probe_saturated_cubic_pair.py`) or the cyclotomic-norm transfer proof.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SaturatedCubicPair

/-! ### 1. Primitive 16th root `w = 64` in `ZMod 65537` -/

theorem saturated_cubic_f65537_root :
    Nat.Prime 65537 ∧
    (3 : ZMod 65537) ^ 4096 = 64 ∧
    (64 : ZMod 65537) ^ 8 = -1 ∧
    (64 : ZMod 65537) ^ 16 = 1 ∧
    (3 : ZMod 65537) ^ 16 ≠ 1 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · have zsq : ∀ (a : ℕ) (b c : ZMod 65537), (3 : ZMod 65537) ^ a = b → b * b = c →
        (3 : ZMod 65537) ^ (a + a) = c := fun a b c h1 h2 => by rw [pow_add, h1, h2]
    have zmul : ∀ (b c : ℕ), b * b % 65537 = c →
        (b : ZMod 65537) * (b : ZMod 65537) = (c : ZMod 65537) := fun b c hm => by
      rw [show (b : ZMod 65537) * (b : ZMod 65537) = ((b * b : ℕ) : ZMod 65537) by
        push_cast; rfl, ← ZMod.natCast_mod, hm]
    have s0 : (3 : ZMod 65537) ^ 16 = (54449 : ZMod 65537) := by
      have hm : (3 ^ 16 : ℕ) % 65537 = 54449 := by norm_num
      rw [show (3 : ZMod 65537) ^ 16 = ((3 ^ 16 : ℕ) : ZMod 65537) by push_cast; rfl,
        ← ZMod.natCast_mod, hm]
      rfl
    have s1 := zsq 16 54449 61869 s0 (zmul 54449 61869 (by norm_num))
    have s2 := zsq 32 61869 19139 s1 (zmul 61869 19139 (by norm_num))
    have s3 := zsq 64 19139 15028 s2 (zmul 19139 15028 (by norm_num))
    have s4 := zsq 128 15028 282 s3 (zmul 15028 282 (by norm_num))
    have s5 := zsq 256 282 13987 s4 (zmul 282 13987 (by norm_num))
    have s6 := zsq 512 13987 8224 s5 (zmul 13987 8224 (by norm_num))
    have s7 := zsq 1024 8224 65529 s6 (zmul 8224 65529 (by norm_num))
    exact zsq 2048 65529 64 s7 (zmul 65529 64 (by norm_num))
  · have h : (64 ^ 8 + 1 : ℕ) % 65537 = 0 := by norm_num
    refine eq_neg_of_add_eq_zero_left ?_
    rw [show (64 : ZMod 65537) ^ 8 + 1 = ((64 ^ 8 + 1 : ℕ) : ZMod 65537) by push_cast; rfl,
      ← ZMod.natCast_mod, h, Nat.cast_zero]
  · have h : (64 ^ 16 : ℕ) % 65537 = 1 := by norm_num
    rw [show (64 : ZMod 65537) ^ 16 = ((64 ^ 16 : ℕ) : ZMod 65537) by push_cast; rfl,
      ← ZMod.natCast_mod, h, Nat.cast_one]
  · have h : (3 ^ 16 : ℕ) % 65537 ≠ 1 := by norm_num
    intro heq
    have : ((3 ^ 16 : ℕ) : ZMod 65537) = ((1 : ℕ) : ZMod 65537) := by
      push_cast; exact heq
    exact h (by have := (ZMod.natCast_eq_natCast_iff _ _ _).mp this; exact this)

/-! ### 2. Subset and cyclotomic norm transfer counts -/

theorem saturated_cubic_subset_counts :
    Nat.choose 16 7 = 11440 ∧
    Nat.choose 16 8 = 12870 ∧
    3 * (4 + 1) = 15 ∧
    6 ^ 3 * 48 ^ 2 < 2 ^ 19 ∧
    (2 ^ 19) ^ 8 = 2 ^ 152 := by
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ]

/-! ### 3. Nine fresh-hit algebraic identities over any field `K` with `h^2 = -1` -/

theorem saturated_cubic_fresh_identities {K : Type*} [Field K] (h x q : K)
    (hh : h ^ 2 = -1) (h3 : (3 : K) ≠ 0) (h1h : 1 + h ≠ 0) :
    let y : K := (x + 3 * h) / (3 * (1 + h))
    (3 * y + (-3) * y = 0 ∧
      x + 3 * h * 1 = 3 * y + 3 * h * y ∧
      (1 - h) * x + 3 * (1 + h) = 3 * y + 3 * y) ∧
    (h * q + (-h * q) * 1 = 0 ∧ (1 - h) * (-q) + (-h * q) * (1 + h) = 0) ∧
    (q + (-q) * 1 = 0 ∧ (1 - h) * (-q) + (-q) * (1 + h) = -q + (-q) * 1) ∧
    ((1 - h) * q + h * q * (1 + h) = 0 ∧
      (1 - h) * (h * q) + h * q * (1 + h) = h * q + h * q * 1) := by
  dsimp only
  have hden : 3 * (1 + h) ≠ 0 := mul_ne_zero h3 h1h
  refine ⟨⟨by ring, ?_, ?_⟩, ⟨by ring, ?_⟩, ⟨by ring, by ring⟩, ⟨?_, ?_⟩⟩
  · field_simp [hden]
  · field_simp [hden]; linear_combination (3 - x) * hh
  · linear_combination -q * hh
  · linear_combination q * hh
  · ring

/-! ### 4. Pencil degree and price checks -/

theorem saturated_cubic_pencil_drops :
    165 - 119 = 46 ∧ 0 + 1 + 1 + 1 + 1 = 4 ∧ 1 + 1 + 2 = 4 ∧ 3 * 16 = 48 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.SaturatedCubicPair
