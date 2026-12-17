/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Three obstructions to a planar deletion of a Steiner triple system of order 13

These are coordinate statements in arbitrary characteristic. The incidence
enumeration and the reductions to the three normalized charts are in
docs/research/proximity-gap/plane-twelve-exclusion.md.
-/
set_option autoImplicit false

namespace ProximityGap.PlaneTwelveCharts

variable {F : Type*} [Field F]

/-- Oriented determinant of three homogeneous coordinate vectors. -/
def bracket (p q r : F × F × F) : F :=
  p.1 * (q.2.1 * r.2.2 - q.2.2 * r.2.1) +
  p.2.1 * (q.2.2 * r.1 - q.1 * r.2.2) +
  p.2.2 * (q.1 * r.2.1 - q.2.1 * r.1)

def d (x : F) := 1 + x - x^2

/-- In the common chart the first incidence fixes the second parameter. -/
theorem common_first (a b : F)
    (h : bracket (1,1,1) (0,1,b) (a,a^2,b) = 0) :
    b * d a = a := by
  simp only [bracket] at h
  unfold d
  linear_combination h

theorem common_final (a : F) :
    bracket (1,1,1) (1+a-a*d a,a*d a,1) (a*d a,d a,a) =
      -(a^3) * (1-a)^2 * (1+a) := by
  simp only [bracket, d]
  ring

/-- The only remaining root identifies sites 11 and 12. -/
theorem common_impossible (a b : F) (ha : a ≠ 0) (ha' : a ≠ 1) (hb : b ≠ 1)
    (h₁ : bracket (1,1,1) (0,1,b) (a,a^2,b) = 0)
    (h₂ : bracket (1,1,1) (1+a-a*d a,a*d a,1) (a*d a,d a,a) = 0) :
    False := by
  rw [common_final] at h₂
  have hn := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 ha))
    (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm ha')))
  have hr := (mul_eq_zero.mp h₂).resolve_left hn
  have he : a = -1 := by linear_combination hr
  have h := common_first a b h₁
  rw [he] at h
  unfold d at h
  apply hb
  linear_combination -h

/-- In the deletion of 6, multiply the first two rows by b to clear denominators. -/
theorem six_first (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : bracket (a*b,b-1,0) (a*b,a*(b-1)+b,a*b) (a,1,b) = 0) :
    a * d b = b := by
  have h' : a*b*(b-a*d b) = 0 := by
    simp only [bracket] at h
    unfold d
    linear_combination h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (mul_ne_zero ha hb))).symm

def q (b : F) := (b-1)*d b

theorem six_final (b : F) :
    bracket (b,b-1+d b,b)
      (b^2*(b^2-q b),q b*(b^2-q b),-(b^2)*q b) (b,d b,d b) =
        b*(b-1)*d b := by
  simp only [bracket, q, d]
  ring

theorem six_impossible (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (hb' : b ≠ 1)
    (h₁ : bracket (a*b,b-1,0) (a*b,a*(b-1)+b,a*b) (a,1,b) = 0)
    (h₂ : bracket (b,b-1+d b,b)
      (b^2*(b^2-q b),q b*(b^2-q b),-(b^2)*q b) (b,d b,d b) = 0) :
    False := by
  rw [six_final] at h₂
  have hd := (mul_eq_zero.mp h₂).resolve_left (mul_ne_zero hb (sub_ne_zero.mpr hb'))
  apply hb
  rw [← six_first a b ha hb h₁, hd, mul_zero]

def e (a : F) := a^2-a+1

/-- In the deletion of 3, the first row has been multiplied by a. -/
theorem three_first (a b : F)
    (h : bracket (a,0,b*(a-1)) (1,1,1) (1,a,b) = 0) :
    b*e a = a^2 := by
  simp only [bracket] at h
  unfold e
  linear_combination h

theorem three_final (a : F) :
    bracket (1,0,0) (a*e a,(a-1)*e a,a^2*(a-1))
      (a*e a,a^3-(a-1)^2,a^3) = -(a^2)*(a-1)^2 := by
  simp only [bracket,e]
  ring

theorem three_impossible (a : F) (ha : a ≠ 0) (ha' : a ≠ 1)
    (h : bracket (1,0,0) (a*e a,(a-1)*e a,a^2*(a-1))
      (a*e a,a^3-(a-1)^2,a^3) = 0) : False := by
  rw [three_final] at h
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ha))
    (pow_ne_zero 2 (sub_ne_zero.mpr ha')) h

#print axioms common_impossible
#print axioms six_impossible
#print axioms three_first
#print axioms three_impossible

end ProximityGap.PlaneTwelveCharts
