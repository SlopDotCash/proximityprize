/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Paley comparisons with one extra label

Moving the columns about a center gives a linear equation in that
center. Its generic zero identifies the entire ordered triple.
-/

namespace ProximityGap.PaleyAffineHelper

variable {F : Type*} [Field F]

def factor (c d t x : F) := x-c-t*(x-d)

def entry (c d t x w y : F) := (w-c)*(x-y)-t*(x-d)*(w-y)

def chart (c d x : F) := (x-c)/(x-d)

/-- At a matched row the original difference acquires a square factor. -/
theorem matched (c d t x y : F) :
    factor c d t x * entry c d t x x y = factor c d t x ^ 2 * (x-y) := by
  unfold factor entry
  ring

/-- Every fixed auxiliary label moves the columns by a common affine map. -/
theorem affine {c d x w y : F} (hx : x ≠ d) (hw : w ≠ d) (hy : y ≠ d) (t : F) :
    (chart c d w * (chart c d x - t) - chart c d y * (chart c d w - t)) *
      ((x-d)*(w-d)*(y-d)) = (c-d) * entry c d t x w y := by
  unfold chart entry
  have h₁ := sub_ne_zero.mpr hx
  have h₂ := sub_ne_zero.mpr hw
  have h₃ := sub_ne_zero.mpr hy
  field_simp
  ring

/-- A common root makes a polynomial of total degree at most two vanish. -/
theorem collision {c d x w y a b z t : F} (h : entry c d t x w y = 0)
    (k : entry c d t a b z = 0) :
    (w-c)*(x-y)*(a-d)*(b-z) = (b-c)*(a-z)*(x-d)*(w-y) := by
  unfold entry at h k
  linear_combination (a-d)*(b-z)*h - (x-d)*(w-y)*k

/-- The collision equation is not an identity for distinct triples. -/
theorem identification {x w y a b z : F} (hx : x ≠ y) (hw : w ≠ y)
    (ha : a ≠ z) (hb : b ≠ z) (hd : x ≠ w)
    (h : ∀ c d : F, (w-c)*(x-y)*(a-d)*(b-z) = (b-c)*(a-z)*(x-d)*(w-y)) :
    x = a ∧ w = b ∧ y = z := by
  have h₁ : b = w := by
    by_contra hne
    have k : (b-w)*(a-z)*(w-y) = 0 := by
      linear_combination h w (x+1)
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr ha))
      (sub_ne_zero.mpr hw) k
  subst b
  have h₂ : a = x := by
    by_contra hne
    have k : (x-y)*(a-x)*(w-z) = 0 := by
      linear_combination -h (w+1) x
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hne))
      (sub_ne_zero.mpr hb) k
  subst a
  have k : (x-w)*(y-z) = 0 := by
    linear_combination h (w+1) (x+1)
  exact ⟨rfl, rfl, sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr hd))⟩

/-- An alternating cube replacement keeps any statistic that is a sum of
functions of pairs. Letters are the values at the old and new coordinates. -/
theorem cube {R : Type*} [CommRing R]
    (a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ c₀₀ c₀₁ c₁₀ c₁₁ : R) :
    a₀₀ + b₀₀ + c₀₀ =
      (a₁₀+b₁₀+c₀₀) + (a₀₁+b₀₀+c₁₀) + (a₀₀+b₀₁+c₀₁) -
      (a₁₁+b₁₀+c₁₀) - (a₁₀+b₁₁+c₀₁) - (a₀₁+b₀₁+c₁₁) +
      (a₁₁+b₁₁+c₁₁) := by
  ring

#print axioms matched
#print axioms affine
#print axioms collision
#print axioms identification
#print axioms cube

end ProximityGap.PaleyAffineHelper
