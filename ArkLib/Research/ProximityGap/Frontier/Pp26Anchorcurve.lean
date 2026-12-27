/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Pp26Anchorcurve

Standalone dimension and specialization checks from `pp26-anchorcurve.md`.
All statements are proved directly over `Nat` and `Polynomial` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Pp26Anchorcurve

/-- Example dimension check: `(j - 4 * a) = 5` vs `(j - 4 * a - 1) = 4` at `(a, j) = (2, 13)`,
strictly larger than `(j - 5 * a) = 3`. -/
theorem tensor_dim_example_2_13 :
    13 - 4 * 2 - 1 = 4 ∧ 13 - 5 * 2 = 3 ∧ 3 < 4 := by
  decide

/-- General dimension inequality: for `a >= 2` and `4 * a + 2 <= j`,
`j - 5 * a < j - 4 * a - 1`. -/
theorem tensor_dim_beats_five_a (a j : ℕ) (ha : 2 ≤ a) (hj : 4 * a + 2 ≤ j) :
    j - 5 * a < j - 4 * a - 1 := by
  omega

/-- Growth bound step: with `q = (m - 1) / 2` and `m >= 13`, `m + 3 < 3 * q` forces
`h <= 2` whenever `q * h <= m + 3`. -/
theorem height_at_most_two (m h : ℕ) (hm : 13 ≤ m)
    (hbound : (m - 1) / 2 * h ≤ m + 3) : h ≤ 2 := by
  have hq : m + 3 < 3 * ((m - 1) / 2) := by omega
  by_contra h3
  have hge : 3 ≤ h := by omega
  have : 3 * ((m - 1) / 2) ≤ (m - 1) / 2 * h := by nlinarith
  omega

/-- Specialization identity `P = 1 + X^2`, `b = 1 - X^2 + X^4`:
`P * b = 1 + X^6`, so coefficients at `1, 2, 4` vanish in every commutative ring. -/
theorem specialization_pb_identity {R : Type*} [CommRing R] (x : R) :
    (1 + x ^ 2) * (1 - x ^ 2 + x ^ 4) = 1 + x ^ 6 := by
  ring

/-- Shifted-tail dimension check: for `0 <= h <= 2` and `m >= 13`,
`4 + (m - 2 + h) = m + 2 + h`, and for `h >= 1` this is at least `m + 3`. -/
theorem shifted_tail_dimension (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) :
    m + 3 ≤ 4 + (m - 2 + h) := by
  omega

/-- Characteristic-two exception check: `C(4, 2) = 6` is even and `4` is even, so
both `a` and `C(a, 2)` vanish modulo `2` at `a = 4`. -/
theorem char_two_exception_a4 :
    2 ∣ 4 ∧ 2 ∣ Nat.choose 4 2 := by
  decide

end ArkLib.Research.ProximityGap.Frontier.Pp26Anchorcurve
