/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyOddEquality

Standalone algebraic and equality-case checks from `paley-odd-equality.md`.
All statements are proved directly over `Nat`, `Int`, and `CommRing` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyOddEquality

/-- The exact four equality primes from `p = (s^2 + 2 * s - 1) / 2` for odd `s <= 11`,
and the composite value `49` at `s = 9`. -/
theorem equality_primes_table :
    (3 ^ 2 + 2 * 3 - 1) / 2 = 7 ∧
    (5 ^ 2 + 2 * 5 - 1) / 2 = 17 ∧
    (7 ^ 2 + 2 * 7 - 1) / 2 = 31 ∧
    (9 ^ 2 + 2 * 9 - 1) / 2 = 49 ∧
    (11 ^ 2 + 2 * 11 - 1) / 2 = 71 := by
  decide

/-- Resultant identity eliminating `s` in the third-moment contradiction:
`19^2 * (s^2 + 2 * s - 1) - (19 * s - 9) * (19 * s + 47) = 62`. -/
theorem third_moment_resultant {R : Type*} [CommRing R] (s : R) :
    19 ^ 2 * (s ^ 2 + 2 * s - 1) - (19 * s - 9) * (19 * s + 47) = 62 := by
  ring

/-- Fourth-derivative contradiction bound: for every `s >= 13`,
`7 * s < (s^2 + 2 * s - 1) / 2`. -/
theorem fourth_deriv_bound (s : ℕ) (hs : 13 ≤ s) :
    7 * s < (s ^ 2 + 2 * s - 1) / 2 := by
  have h1 : 14 * s + 1 < s ^ 2 + 2 * s - 1 := by
    have : 14 * s + 2 < s ^ 2 + 2 * s := by nlinarith
    omega
  omega

/-- Parameter identity `p = (s^2 + 2 * s - 1) / 2` matches `(s + 1)^2 = 2 * p + 2`
whenever `s` is odd. -/
theorem equality_square_identity (s : ℕ) (hs : s % 2 = 1) :
    (s + 1) ^ 2 = 2 * ((s ^ 2 + 2 * s - 1) / 2) + 2 := by
  have hs1 : 1 ≤ s := by omega
  have hge : 1 ≤ s ^ 2 + 2 * s := by nlinarith
  have hdvd : 2 ∣ s ^ 2 + 2 * s - 1 := by
    have hodd : s % 2 = 1 := hs
    have hsq : s * s % 2 = 1 := by rw [Nat.mul_mod, hodd]
    rw [pow_two]
    omega
  have hmul : 2 * ((s ^ 2 + 2 * s - 1) / 2) = s ^ 2 + 2 * s - 1 := Nat.mul_div_cancel' hdvd
  zify [hge] at hmul ⊢
  linarith

/-- Parity check for `p = 1 mod 8`: `2 * p + 2 = 4 mod 16`, so any even square exceeding
`2 * p + 2` is at least `2 * p + 14` (since even squares are `0` or `4 mod 16`). -/
theorem mod_eight_gap_one (p : ℕ) (hp : p % 8 = 1) :
    (2 * p + 2) % 16 = 4 ∧ (2 * p + 14) % 16 = 0 := by
  omega

/-- Parity check for `p = 7 mod 8`: `2 * p + 2 = 0 mod 16` and `2 * p + 18 = 0 mod 16`. -/
theorem mod_eight_gap_seven (p : ℕ) (hp : p % 8 = 7) :
    (2 * p + 2) % 16 = 0 ∧ (2 * p + 18) % 16 = 0 := by
  omega

end ArkLib.Research.ProximityGap.Frontier.PaleyOddEquality
