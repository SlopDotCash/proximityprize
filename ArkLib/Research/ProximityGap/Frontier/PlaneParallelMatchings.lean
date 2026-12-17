/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Parallelism in two normalized affine matching diagrams

The matching enumeration and the coordinate normalizations are given in
docs/research/proximity-gap/plane-long-matchings.md. The chain proof uses
all seven displayed equations directly, without choosing inverses.
-/
set_option autoImplicit false

namespace ProximityGap.PlaneParallelMatchings
variable {F : Type*} [Field F]

/-- A third matching not formed by opposite pairs of the alternating cycle. -/
theorem cycle (x y : F) (h2 : (2:F) ≠ 0) (hx : x ≠ 0)
    (h : -y = x-1) (h' : y-1 = x) : False := by
  apply mul_ne_zero h2 hx
  linear_combination -h - h'

/-- The chain of three affine triples and four matching directions forces
the characteristic to divide ten. -/
theorem chain (a b x y u v : F)
    (ha : a ≠ 0) (hb : b ≠ 1)
    (h₁ : x+a*y = 0) (h₂ : u+a*v = a*b)
    (h₃ : b*u+a*v = 0) (h₄ : b*x+a*y = a)
    (h₅ : x+y = b) (h₆ : u+v = a) (h₇ : b*u+v = 1) :
    (10:F) = 0 := by
  have hx : (b-1)*x = a := by linear_combination h₄ - h₁
  have hy : (b-1)*y = -1 := by
    apply mul_left_cancel₀ ha
    linear_combination (b-1)*h₁ - hx
  have hu : (b-1)*u = -a*b := by linear_combination h₃ - h₂
  have hv : (b-1)*v = b^2 := by
    apply mul_left_cancel₀ ha
    linear_combination (b-1)*h₂ - hu
  have hA : a = b^2-b+1 := by linear_combination (b-1)*h₅ - hx - hy
  have hB : b^2 = a*(2*b-1) := by linear_combination (b-1)*h₆ - hu - hv
  have hC : b^2*(1-a) = b-1 := by linear_combination (b-1)*h₇ - b*hu - hv
  have hcube : b^3+1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hb)
    linear_combination -hC - b^2*hA
  have hminus : b+1 = 0 := by
    apply mul_right_cancel₀ ha
    linear_combination hcube + (b+1)*hA
  have hb' : b = -1 := by linear_combination hminus
  rw [hb'] at hA hB
  linear_combination hB - 3*hA

theorem chain_excluded (a b x y u v : F)
    (h2 : (2:F) ≠ 0) (h5 : (5:F) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 1)
    (h₁ : x+a*y = 0) (h₂ : u+a*v = a*b)
    (h₃ : b*u+a*v = 0) (h₄ : b*x+a*y = a)
    (h₅ : x+y = b) (h₆ : u+v = a) (h₇ : b*u+v = 1) : False := by
  apply mul_ne_zero h2 h5
  linear_combination chain a b x y u v ha hb h₁ h₂ h₃ h₄ h₅ h₆ h₇

#print axioms cycle
#print axioms chain
#print axioms chain_excluded
end ProximityGap.PlaneParallelMatchings
