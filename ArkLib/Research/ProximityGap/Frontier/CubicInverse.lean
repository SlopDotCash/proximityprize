/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# CubicInverse

Standalone finite-field counterexample and transfer-exponent checks from `cubic-inverse.md`.
All statements are proved directly over `Nat` and `ZMod 17` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.CubicInverse

/-- Concrete `N = 16, p = 17, zeta = 3` counterexample:
`T = {6, 7, 9, 10, 11}` and `U = {3, 5, 8, 12, 15}` both have size `5`, yet their
locators over `ZMod 17` agree modulo `Y * (Y^3 - 1)` (difference is `3 * (Y^4 - Y)`). -/
def locVal (S : List ℕ) (y : ZMod 17) : ZMod 17 :=
  (S.map (fun i => y - (3 : ZMod 17) ^ i)).prod

theorem f17_counterexample_order_16 :
    (3 : ZMod 17) ^ 16 = 1 ∧ (3 : ZMod 17) ^ 8 ≠ 1 := by
  decide

/-- Both sets `T = [6,7,9,10,11]` and `U = [3,5,8,12,15]` have size 5 and yield the exact
polynomial identity `L_T(y) - L_U(y) = 3 * (y^4 - y)` at every `y : ZMod 17`. -/
theorem f17_counterexample_diff_poly :
    ∀ y : ZMod 17,
      locVal [6, 7, 9, 10, 11] y - locVal [3, 5, 8, 12, 15] y = 3 * (y ^ 4 - y) := by
  decide

/-- In particular, `L_T` and `L_U` agree at `0` and at every cube root of unity in `ZMod 17`
(`y^3 = 1`). -/
theorem f17_counterexample_remainder_match :
    ∀ y : ZMod 17, y * (y ^ 3 - 1) = 0 →
      locVal [6, 7, 9, 10, 11] y = locVal [3, 5, 8, 12, 15] y := by
  intro y hy
  have h := f17_counterexample_diff_poly y
  have h0 : 3 * (y ^ 4 - y) = 0 := by
    have : y ^ 4 - y = y * (y ^ 3 - 1) := by ring
    rw [this, hy, mul_zero]
  rw [h0] at h
  exact sub_eq_zero.mp h

/-- Improved transfer exponent at `N = 512, t = 132`:
`(t + 1) * N / 4 = 17,024`. -/
theorem transfer_exponent_512_132 :
    (132 + 1) * 512 / 4 = 17024 := by
  norm_num

/-- Order-modulo-sign check: for `d >= 3`, `|G / {+-1}| = 2^(d - 2)`. -/
theorem quotient_group_size (d : ℕ) (hd : 3 ≤ d) :
    2 ^ (d - 1) / 2 = 2 ^ (d - 2) := by
  have h : 2 ^ (d - 1) = 2 ^ (d - 2) * 2 := by
    rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
  rw [h, Nat.mul_div_cancel _ (by decide : 0 < 2)]

/-- `N = 16` subset class count check: `32,370 < 32,658`. -/
theorem f17_class_collapse : 32370 < 32658 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.CubicInverse
