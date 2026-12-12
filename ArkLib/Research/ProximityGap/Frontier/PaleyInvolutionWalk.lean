/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Algebra of a walk on paired projective involutions

All formulas are homogeneous or have explicit nonvanishing hypotheses.
They cover the relative affine maps, separation of output translations,
the two opposite unipotent subgroups and transport across the crossed pairing.
-/

namespace ProximityGap.PaleyInvolutionWalk

variable {K : Type*} [Field K]

/-- With the first column at infinity, the involution is a fixed inversion
followed by an affine map whose slope depends on the row pair. -/
theorem chart (a b d x : K) :
    d*x + (a*b - d*(a+b)) = d*(x-d)+(a-d)*(b-d) := by
  ring

/-- The relative affine map is a translation after a dilation.
The outer translation depends on b alone once the columns are fixed. -/
theorem relative (a b d e z : K) (ha : a ≠ d) (hb : b ≠ d) :
    ((a-e)*(b-e)*z+e-d)/((a-d)*(b-d)) =
      1/(b-d) + ((a-e)/(a-d))*(((b-e)*z-1)/(b-d)) := by
  have h₁ := sub_ne_zero.mpr ha
  have h₂ := sub_ne_zero.mpr hb
  field_simp
  ring

/-- No repeated output translations when varying the second row. -/
theorem translation_inj (b b' d : K) (h : 1/(b-d) = 1/(b'-d)) : b = b' := by
  simpa only [one_div, inv_inj, sub_left_inj] using h

/-- No repeated slopes when varying the first row. -/
theorem slope_inj (a a' d e : K) (ha : a ≠ d) (ha' : a' ≠ d) (hde : d ≠ e)
    (h : (a-e)/(a-d) = (a'-e)/(a'-d)) : a = a' := by
  have hprod := (div_eq_div_iff (sub_ne_zero.mpr ha) (sub_ne_zero.mpr ha')).mp h
  have hz : (a-a')*(d-e) = 0 := by
    calc
      _ = (a'-e)*(a-d)-(a-e)*(a'-d) := by ring
      _ = 0 := sub_eq_zero.mpr hprod.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hde))

/-- Inverting the three-parameter product of upper, lower, upper unipotents.
The lower left entry C is the parameter of the middle matrix. -/
theorem unipotent_chart (A B C D : K) (h : A*D-B*C = 1) (hc : C ≠ 0) :
    let x := (A-1)/C
    let z := (D-1)/C
    1+x*C = A ∧ x+z+x*C*z = B ∧ 1+C*z = D := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · apply mul_right_cancel₀ hc
    calc
      _ = A*D-1 := by field_simp; ring
      _ = B*C := by rw [← h]; ring
  · field_simp
    ring

/-- For the crossed pairing, the two output linear forms factor through
the two input forms. The common scalar cancels projectively. -/
theorem crossed (a b c d x y : K) :
    let C := c+d-a-b
    let A := c*d-a*b
    let B := C*a*b-A*(a+b)
    let u := A*x+B*y
    let v := C*x-A*y
    u-a*v = (c-a)*(d-a)*(x-b*y) ∧
      u-c*v = (c-a)*(b-c)*(x-d*y) := by
  dsimp
  constructor <;> ring

#print axioms chart
#print axioms relative
#print axioms translation_inj
#print axioms slope_inj
#print axioms unipotent_chart
#print axioms crossed

end ProximityGap.PaleyInvolutionWalk
