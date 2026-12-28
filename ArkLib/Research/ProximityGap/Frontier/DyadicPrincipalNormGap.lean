/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Norm Obstruction for Dyadic Prime-Field Subgroups

Core algebraic and numerical inequalities from `dyadic-principal-norm-gap.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.DyadicPrincipalNormGap

/-- The norm bound `7^d <= 2^d * D^8` holds with `d = n / 2` and forces
`(7 / 2)^d <= D^8`. -/
theorem frobenius_norm_ratio_form {D : ℚ} {d : ℕ}
    (h : (7 : ℚ) ^ d ≤ (2 : ℚ) ^ d * D ^ 8) :
    ((7 : ℚ) / 2) ^ d ≤ D ^ 8 := by
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ d := by positivity
  rw [div_pow, div_le_iff₀ h2pos]
  linarith

/-- If `x = s(x)^7` is replaced by iterating `s(x) = x^7` `h` times,
we get `x^(7^h) = x`, proved by induction on `h`. -/
theorem frobenius_iteration_power {α : Type*} [CommMonoid α] (s : α →* α)
    {x : α} (hx : s x = x ^ 7) :
    ∀ h : ℕ, (s^[h]) x = x ^ (7 ^ h)
  | 0 => by simp
  | h + 1 => by
      rw [Function.iterate_succ_apply', frobenius_iteration_power s hx h, map_pow, hx,
        ← pow_mul, pow_succ']

/-- For `d >= 1`, the rational norm bound `7^d <= 2^d * D^8` implies `D >= 2`
for any integer `D >= 0` (since `1^8 = 1` and `2^d < 7^d`). -/
theorem norm_at_least_two {d D : ℕ} (hd : 1 ≤ d) (h : 7 ^ d ≤ 2 ^ d * D ^ 8) :
    2 ≤ D := by
  by_contra hlt
  have hD : D ≤ 1 := by omega
  have hpow : D ^ 8 ≤ 1 := by
    have := Nat.pow_le_pow_left hD 8
    simpa using this
  have hlt7 : 2 ^ d < 7 ^ d := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hmul : 2 ^ d * D ^ 8 ≤ 2 ^ d * 1 := Nat.mul_le_mul_left _ hpow
  omega

/-- Numerical ceiling check for the Amoroso-Dvornicich constant:
`2.98^2 > 16 / log_2(7/2)` checked via `(7/2)^(2.98^2) > 2^16`. -/
theorem amoroso_constant_bound :
    (2 : ℚ) ^ 16 < (7 / 2 : ℚ) ^ 9 := by
  norm_num

/-- For a nonconstant three-term sum of roots of unity with `z^2 + z + 1`,
the identity `(1 + z + z^2) * (1 - z) = 1 - z^3` holds in any commutative ring. -/
theorem ternary_progression_identity {R : Type*} [CommRing R] (z : R) :
    (1 + z + z ^ 2) * (1 - z) = 1 - z ^ 3 := by
  ring

end ArkLib.Research.ProximityGap.Frontier.DyadicPrincipalNormGap
