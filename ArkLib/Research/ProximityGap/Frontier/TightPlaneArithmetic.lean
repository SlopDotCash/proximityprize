/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinate arithmetic for the two ten-site thirteen-triple types

The complete incidence classification and the characteristic-five smooth-grid
projection census are written/executable proofs in
`docs/research/proximity-gap/tight-plane-exclusion.md` and
`scripts/probes/probe_tight_planes.py`.

This file proves the coordinate obstructions and the uniqueness of normalized
projection coefficients. It does not assert the classification, the finite
projection census, a global price, or a production threshold as a hypothesis.
-/
set_option autoImplicit false

namespace ProximityGap.TightPlaneArithmetic

section Ring
variable {R : Type*} [CommRing R]

/-- The determinant of three explicitly supplied homogeneous point vectors. -/
def det3 (a b c d e f g h i : R) : R :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- Type A's line 378, after its other nine incidences have fixed coordinates. -/
theorem typeA_line (t : R) :
    det3 1 1 0 0 (-t) 1 (1-t) 1 1 = -2*t := by
  unfold det3
  ring

/-- Type B's line 349 forces the quadratic relation. -/
theorem typeB_line349 (t : R) :
    det3 1 0 1 1 1 0 (t-t^2) 1 t = t^2+1 := by
  unfold det3
  ring

/-- Type B's line 079 forces the quartic relation. -/
theorem typeB_line079 (t : R) :
    det3 (1-t^2) (1+t-t^2) 1 0 0 1 (t-t^2) 1 t =
      -(1-t-t^2+2*t^3-t^4) := by
  unfold det3
  ring

/-- The two remaining type B incidences fix the parameter linearly. -/
theorem typeB_parameter (t : R) (hq : t^2+1=0)
    (hf : 1-t-t^2+2*t^3-t^4=0) : 3*t=1 := by
  linear_combination (2*t-t^2)*hq - hf

/-- A division-free characteristic obstruction, valid even in a commutative ring. -/
theorem typeB_ten_eq_zero (t : R) (hq : t^2+1=0)
    (hf : 1-t-t^2+2*t^3-t^4=0) : (10 : R)=0 := by
  have hp := typeB_parameter t hq hf
  linear_combination 9*hq - (3*t+1)*hp

/-- In characteristic five the projectively normalized parameter is uniquely two. -/
theorem typeB_parameter_five (t : R) (hfive : (5 : R)=0)
    (hq : t^2+1=0) (hf : 1-t-t^2+2*t^3-t^4=0) : t=2 := by
  have hp := typeB_parameter t hq hf
  linear_combination 2*hp - t*hfive

/-- In characteristic two the forced parameter makes points 5 and 6 coincide. -/
theorem typeB_parameter_two (t : R) (htwo : (2 : R)=0)
    (hq : t^2+1=0) (hf : 1-t-t^2+2*t^3-t^4=0) : t=1 := by
  have hp := typeB_parameter t hq hf
  linear_combination hp - t*htwo

/-- The ninth point on 256 and 345 completes the other two Hesse triples.
This linear identity is the final step excluding the nine-site ten-triple degree profile. -/
theorem hesse_completion (s t x y z : R) (hst : s+t=1)
    (hp : t*x-s*y=0) (hz : x+y=z) : x=s*z ∧ y=t*z := by
  constructor
  · linear_combination hp - x*hst + s*hz
  · linear_combination -hp - y*hst + t*hz

end Ring

section Field
variable {F : Type*} [Field F]

/-- All normalized Hesse incidence equations already force both missing triples.
The nonzero a,b hypotheses express distinctness of point 2 from the two basis vertices. -/
theorem hesse_completion_from_frame (a b s t x y z : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a=(s-1)*b) (h2 : b=(t-1)*a) (h3 : s*t=1)
    (hp : b*x-a*y=0) (hz : x+y=z) : x=s*z ∧ y=t*z := by
  have hs : s+t=1 := by
    apply mul_right_cancel₀ ha
    linear_combination h1 + (s-1)*h2 + a*h3
  have hab : t*a=s*b := by
    linear_combination t*h1 + b*h3 - b*hs
  have hpair : t*x-s*y=0 := by
    apply mul_left_cancel₀ hb
    linear_combination t*hp + y*hab
  exact hesse_completion s t x y z hs hpair hz

/-- A nonzero type A parameter cannot meet its final incidence in odd characteristic. -/
theorem typeA_exclusion (t : F) (ht : t ≠ 0) (htwo : (2 : F) ≠ 0)
    (hline : det3 1 1 0 0 (-t) 1 (1-t) 1 1 = 0) : False := by
  rw [typeA_line] at hline
  exact (mul_ne_zero (neg_ne_zero.mpr htwo) ht) hline

/-- Outside characteristics two and five, the two type B equations are inconsistent. -/
theorem typeB_exclusion (t : F) (htwo : (2 : F) ≠ 0) (hfive : (5 : F) ≠ 0)
    (hq : t^2+1=0) (hf : 1-t-t^2+2*t^3-t^4=0) : False := by
  have h := typeB_ten_eq_zero t hq hf
  apply (mul_ne_zero htwo hfive)
  calc (2 : F)*5 = 10 := by norm_num
       _ = 0 := h

/-- Five distinct projected frame values leave no extension-field freedom in the forms. -/
theorem projection_coefficients (b c d e g h : F) (hdb : d ≠ b) (hec : e ≠ c)
    (hg : 1+g*b=d*(1+g)) (hh : 1+h*c=e*(1+h)) :
    g=(1-d)/(d-b) ∧ h=(1-e)/(e-c) := by
  constructor
  · apply (eq_div_iff (sub_ne_zero.mpr hdb)).2
    linear_combination -hg
  · apply (eq_div_iff (sub_ne_zero.mpr hec)).2
    linear_combination -hh

end Field


end ProximityGap.TightPlaneArithmetic
