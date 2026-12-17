/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination

/-!
Two local exclusions for the last positive-pole site in the 131-root transfer.
The finite mask counts and their interpretation remain separate.
-/

set_option autoImplicit false

namespace ProximityGap.McaPoleExchange

variable {F : Type*} [Field F]

/-- With a nonzero external evaluation point, two exchanges multiply the
locator by independent factors. An affine observation of that product
cannot agree everywhere with two nonzero additive derivative increments. -/
theorem multiplicative_exchange
    (u v a b r s i j : F) (hi : i ≠ 0) (hj : j ≠ 0)
    (h00 : u = a + b * v)
    (h10 : u + i = a + b * (r * v))
    (h01 : u + j = a + b * (s * v))
    (h11 : u + i + j = a + b * (r * s * v)) : False := by
  have hi' : i = b * v * (r - 1) := by
    linear_combination h10 - h00
  have hj' : j = b * v * (s - 1) := by
    linear_combination h01 - h00
  have hres : b * v * (r - 1) * (s - 1) = 0 := by
    linear_combination h10 + h01 - h00 - h11
  rw [← hi'] at hres
  have hs : s - 1 = 0 := (mul_eq_zero.mp hres).resolve_left hi
  exact hj (by rw [hj', hs, mul_zero])

/-- At zero both increments are additive. Unequal exchange ratios
exclude even the base point and its two immediate neighbors together. -/
theorem additive_exchange
    (u v a b i j x y : F) (hne : i * y ≠ j * x)
    (h00 : u = a + b * v)
    (h10 : u + i = a + b * (v + x))
    (h01 : u + j = a + b * (v + y)) : False := by
  apply hne
  linear_combination y * h10 - x * h01 + (x - y) * h00

#print axioms additive_exchange
#print axioms multiplicative_exchange

end ProximityGap.McaPoleExchange
