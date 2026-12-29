/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# All Order Taylor

Compressed-band arithmetic and inverse-function inequalities from the
all-order Taylor rank analysis (`docs/research/proximity-gap/all-order-taylor.md`).

Main results:
- `aot_single_slot_band`: for `s = 1`, `M + e1 <= min (min t c) W` implies each
  individual cap `M + e1 <= t`, `M + e1 <= c`, and `M + e1 <= W`.
- `aot_f_mono`: the piecewise-linear function `f(z) = a * z + min z C` is monotone
  in `z`.
- `aot_f_inv_spec`: for `a > 0`, `z >= max (0, ceil(h / (a + 1)), ceil((h - C) / a))`
  implies `a * z + min z C >= h`.
- `aot_f_inv_sharp`: if `a * z + min z C >= h` (with `a > 0`), then
  `h <= (a + 1) * z` and `h <= a * z + C`.
- `aot_last_slot_bound`: at `j = s` (so `a = 0`), `min z C >= h` holds iff
  `h <= C` and `h <= z`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Single-slot (`s = 1`) band membership unpacks all three caps simultaneously. -/
theorem aot_single_slot_band (M e1 t c W : ℕ) (h : M + e1 ≤ min (min t c) W) :
    M + e1 ≤ t ∧ M + e1 ≤ c ∧ M + e1 ≤ W := by
  omega

/-- Monotonicity of `f_j(z) = a * z + min z C`. -/
theorem aot_f_mono (a C z1 z2 : ℕ) (h : z1 ≤ z2) :
    a * z1 + min z1 C ≤ a * z2 + min z2 C := by
  have hm : a * z1 ≤ a * z2 := Nat.mul_le_mul_left a h
  omega

/-- Sufficiency of the closed-form lower bound for `f_j(z) = a * z + min z C >= h`. -/
theorem aot_f_inv_spec (a C z h : ℕ)
    (h1 : h ≤ (a + 1) * z) (h2 : h ≤ a * z + C) :
    h ≤ a * z + min z C := by
  by_cases hz : z ≤ C
  · rw [min_eq_left hz]
    linarith
  · rw [min_eq_right (le_of_not_ge hz)]
    exact h2

/-- Necessity of the two linear inequalities for `f_j(z) = a * z + min z C >= h`. -/
theorem aot_f_inv_sharp (a C z h : ℕ) (h0 : h ≤ a * z + min z C) :
    h ≤ (a + 1) * z ∧ h ≤ a * z + C := by
  constructor
  · have : min z C ≤ z := min_le_left z C
    linarith
  · have : min z C ≤ C := min_le_right z C
    omega

/-- At the last slot (`j = s`, `a = 0`), `h <= min z C` iff `h <= C ∧ h <= z`. -/
theorem aot_last_slot_bound (C z h : ℕ) :
    h ≤ min z C ↔ h ≤ C ∧ h ≤ z := by
  omega

end ArkLib.Research.ProximityGap.Frontier
