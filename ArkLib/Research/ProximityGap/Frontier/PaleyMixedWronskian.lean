/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! # A repeated site removes the slack in a mixed Wronskian

When the adjacent exponents are `d+1,d+2` with `p=2d+1`, their Wronskian at
a common site is a power `p+1`. Frobenius makes this power quadratic in the
site. Any three distinct sites therefore suffice to move its only root to
an arbitrary prescribed field element, independently of the Paley signs.
-/

set_option autoImplicit false
namespace ProximityGap.PaleyMixedWronskian
open Polynomial
variable {p : ℕ} [Fact p.Prime]

/-- The two columns use the same site and consecutive exponents. -/
noncomputable def mixed (d : ℕ) (a : ZMod p) : (ZMod p)[X] :=
  let L := X + C a
  L^(d+1) * derivative (L^(d+2)) - L^(d+2) * derivative (L^(d+1))

theorem repeated {d : ℕ} (hd : 2*d+1 = p) (a : ZMod p) :
    mixed d a = (X + C a)^(p+1) := by
  unfold mixed
  dsimp only
  rw [show d+2 = d+1+1 by rfl, pow_succ _ (d+1), derivative_mul,
    derivative_add, derivative_X, derivative_C, add_zero,
    show p+1 = (d+1)+(d+1) by omega, pow_add]
  ring

private theorem quadratic (a : ZMod p) :
    (X + C a)^(p+1) = (X^p + C a)*(X+C a) := by
  rw [pow_succ, add_pow_char, ← map_pow, ZMod.pow_card]

/-- Three distinct sites span a polynomial supported entirely at any chosen root.
The scalar prefactor is explicitly nonzero. -/
theorem move_root {d : ℕ} (hd : 2*d+1 = p) {a b c : ZMod p} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (z : ZMod p) :
    ∃ α β γ r : ZMod p, r ≠ 0 ∧
      C α * mixed d a + C β * mixed d b + C γ * mixed d c =
        C r * (X - C z)^(p+1) := by
  let t := -z
  refine ⟨(t-b)*(t-c)*(b-c), -(t-a)*(t-c)*(a-c), (t-a)*(t-b)*(a-b),
    (a-b)*(a-c)*(b-c), mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab)
      (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr hbc), ?_⟩
  rw [repeated hd, repeated hd, repeated hd, show X - C z = X + C t by
    simp [t,sub_eq_add_neg], quadratic, quadratic, quadratic, quadratic]
  simp only [map_mul, map_sub, map_neg]
  ring

#print axioms repeated
#print axioms move_root

end ProximityGap.PaleyMixedWronskian
