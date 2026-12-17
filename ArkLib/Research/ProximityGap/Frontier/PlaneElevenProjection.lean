/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # A projected eleven-site chart over an arbitrary field

For the surviving incidence type in docs/research/proximity-gap/plane-eleven-exclusion.md,
the quotient map forces two equations on the images. These lemmas work before
passing to a cyclotomic field or reducing to any exceptional characteristic.
-/
set_option autoImplicit false

namespace ProximityGap.PlaneElevenProjection

variable {F : Type*} [Field F]

/-- The denominator at the sixth site can never vanish simultaneously with
the numerator once the images at the first five sites are distinct. -/
theorem no_base_point (a b c d u v w : F)
    (hca : c ≠ a) (hdb : d ≠ b) (hw : w ≠ 0)
    (hd : (a-d)*u = (d-c)*w)
    (hden : u+v+w = 0) (hnum : a*u+b*v+c*w = 0) : False := by
  have hs : (d-b)*(u+w) = 0 := by
    linear_combination hnum - b * hden - hd
  have hz := (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hdb)
  have hh : (c-a)*w = 0 := by
    linear_combination hd - (a-d) * hz
  exact mul_ne_zero (sub_ne_zero.mpr hca) hw hh

/-- Elimination of three denominator coefficients from the six-site projection. -/
theorem pasch_equation (a b c d e f u v w : F) (hw : w ≠ 0)
    (hd : (a-d)*u = (d-c)*w)
    (he : (b-e)*v = (e-c)*w)
    (hf : (f-d)*(u+w) = (b-f)*v) :
    (f-d)*(a-c)*(e-b) = (f-b)*(e-c)*(a-d) := by
  apply mul_right_cancel₀ hw
  linear_combination (a-d)*(e-b)*hf - (f-d)*(e-b)*hd + (f-b)*(a-d)*he

def R (a c d e f g : F) := (a-d)*(c-g)*(f-e)
def Q (a c d e f g : F) := (d-c)*(g-f)*(e-a)

/-- The denominator evaluations around the triangle cancel. -/
theorem triangle (a c d e f g t u w y : F) (hu : u ≠ 0)
    (hd : (a-d)*u = (d-c)*w)
    (hg : (c-g)*w = (g-f)*t*y)
    (he : (f-e)*y = (a-e)*u) :
    R a c d e f g = -t * Q a c d e f g := by
  unfold R Q
  apply mul_right_cancel₀ hu
  linear_combination (c-g)*(f-e)*hd + (d-c)*(f-e)*hg + (d-c)*(g-f)*t*he

/-- The seventh image must annihilate the golden-ratio polynomial after
homogenization. There is no separability assumption on the quadratic. -/
theorem golden_equation (a c d e f g t u w y : F) (hu : u ≠ 0)
    (hd : (a-d)*u = (d-c)*w)
    (hg : (c-g)*w = (g-f)*t*y)
    (he : (f-e)*y = (a-e)*u)
    (ht : t^2 - t - 1 = 0) :
    (R a c d e f g)^2 + R a c d e f g * Q a c d e f g - (Q a c d e f g)^2 = 0 := by
  rw [triangle a c d e f g t u w y hu hd hg he]
  linear_combination (Q a c d e f g)^2 * ht

#print axioms no_base_point
#print axioms pasch_equation
#print axioms triangle
#print axioms golden_equation

end ProximityGap.PlaneElevenProjection
