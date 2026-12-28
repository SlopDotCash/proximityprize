/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# ListRatioHeight

Standalone height-threshold and norm-bound checks from `list-ratio-height.md`.
All statements are proved directly over `Nat` and `CommRing` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListRatioHeight

/-- Pair transfer norm bound: `12^128 < 2^508`. -/
theorem pair_norm_below_p_sq :
    12 ^ 128 < 2 ^ 508 := by
  have h1 : 12 ^ 8 < 2 ^ 29 := by norm_num
  have h2 : (12 ^ 8) ^ 16 < (2 ^ 29) ^ 16 := Nat.pow_lt_pow_left h1 (by decide)
  rw [← pow_mul, ← pow_mul] at h2
  have h3 : (2 : ℕ) ^ 464 < 2 ^ 508 := Nat.pow_lt_pow_right (by decide) (by decide)
  exact lt_trans h2 h3

/-- Divided cross-difference identity for pairs:
`(x - a1) * (x - a2) * (y - b1) * (y - b2) - (y - a1) * (y - a2) * (x - b1) * (x - b2)`
equals `(x - y) * ((sA - sB) * x * y + (tB - tA) * (x + y) + sB * tA - sA * tB)`. -/
theorem pair_cross_difference {R : Type*} [CommRing R] (x y a1 a2 b1 b2 : R) :
    let sA := a1 + a2
    let tA := a1 * a2
    let sB := b1 + b2
    let tB := b1 * b2
    (x - a1) * (x - a2) * (y - b1) * (y - b2) -
      (y - a1) * (y - a2) * (x - b1) * (x - b2)
    = (x - y) * ((sA - sB) * x * y + (tB - tA) * (x + y) + sB * tA - sA * tB) := by
  dsimp only
  ring

/-- Height-sieve pruning check: if `h_A < 274` and `h_B < 234`, then `h_A + h_B < 508`. -/
theorem sieve_prune_threshold (hA hB : ℕ) (h1 : hA < 274) (h2 : hB < 234) :
    hA + hB < 508 := by
  omega

/-- Antipode height check (`d = 128`): if `h_A < 286` and `h_B < 286`, then `h_A + h_B < 572`. -/
theorem antipode_prune_threshold (hA hB : ℕ) (h1 : hA < 286) (h2 : hB < 286) :
    hA + hB < 572 := by
  omega

/-- Maximum bit lengths across all checked spacings are strictly below `508`. -/
theorem checked_bit_lengths_below_508 :
    461 < 508 ∧ 463 < 508 ∧ 456 < 508 := by
  norm_num

/-- Total checked triple pairs from the table: `37276 + 26199 + 2532 = 66007`. -/
theorem checked_pair_total :
    37276 + 26199 + 2532 = 66007 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.ListRatioHeight
