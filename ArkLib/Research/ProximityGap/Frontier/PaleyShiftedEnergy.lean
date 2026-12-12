/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Amplifying ratios at one center using a family of affine copies

Each copy sends the center to a different first coordinate. Thus every
ordered pair in a prescribed ratio class produces one triple per copy.
-/

namespace ProximityGap.PaleyShiftedEnergy

open Finset

variable {F : Type*} [Field F] [DecidableEq F]

def pairs (A : Finset F) (t r : F) : Finset (F × F) :=
  (A ×ˢ A).filter fun u =>
    u.1 ≠ t ∧ u.2 ≠ t ∧ u.1 ≠ u.2 ∧ (t-u.1)/(t-u.2) = r

def triples (X : Finset F) (r : F) : Finset (F × F × F) :=
  (X ×ˢ (X ×ˢ X)).filter fun u =>
    u.1 ≠ u.2.1 ∧ u.1 ≠ u.2.2 ∧ u.2.1 ≠ u.2.2 ∧
    (u.1-u.2.1)/(u.1-u.2.2) = r

variable {ι : Type*} (J : Finset ι) (A X : Finset F) (t : F) (g : ι → F → F)

/-- The class-by-class inequality needs only injectivity and preservation
of the single pinned ratio on each copy. -/
theorem copies
    (ht : ∀ i ∈ J, g i t ∈ X) (ha : ∀ i ∈ J, ∀ a ∈ A, g i a ∈ X)
    (hd : ∀ i ∈ J, ∀ j ∈ J, g i t = g j t → i = j)
    (hi : ∀ i ∈ J, Function.Injective (g i))
    (hr : ∀ i ∈ J, ∀ a b, b ≠ t →
      (g i t-g i a)/(g i t-g i b) = (t-a)/(t-b)) (r : F) :
    J.card * (pairs A t r).card ≤ (triples X r).card := by
  rw [← card_product]
  refine card_le_card_of_injOn
    (fun z : ι × F × F => (g z.1 t, g z.1 z.2.1, g z.1 z.2.2)) ?_ ?_
  · rintro ⟨i,a,b⟩ h
    obtain ⟨hJ, hP⟩ := mem_product.mp h
    obtain ⟨hA, hat, hbt, hab, he⟩ := mem_filter.mp hP
    obtain ⟨h₁, h₂⟩ := mem_product.mp hA
    refine mem_filter.mpr ⟨mem_product.mpr ⟨ht i hJ, mem_product.mpr
      ⟨ha i hJ a h₁, ha i hJ b h₂⟩⟩, ?_, ?_, ?_, ?_⟩
    · exact (hi i hJ).ne (Ne.symm hat)
    · exact (hi i hJ).ne (Ne.symm hbt)
    · exact (hi i hJ).ne hab
    · exact (hr i hJ a b hbt).trans he
  · rintro ⟨i,a,b⟩ h ⟨j,c,d⟩ h' he
    have hJ : i ∈ J := (mem_product.mp h).1
    have hJ' : j ∈ J := (mem_product.mp h').1
    simp only [Prod.mk.injEq] at he
    obtain rfl := hd i hJ j hJ' he.1
    exact Prod.ext rfl (Prod.ext (hi i hJ he.2.1) (hi i hJ he.2.2))

/-- Summing the squared populations compares pinned energy to triple energy. -/
theorem energy (R : Finset F)
    (h : ∀ r ∈ R, J.card * (pairs A t r).card ≤ (triples X r).card) :
    J.card^2 * ∑ r ∈ R, (pairs A t r).card^2 ≤ ∑ r ∈ R, (triples X r).card^2 := by
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (h r hr) 2

theorem affine_ratio (s u a b : F) (hs : s ≠ 0) (hb : b ≠ t) :
    (s*t+u-(s*a+u))/(s*t+u-(s*b+u)) = (t-a)/(t-b) := by
  rw [show s*t+u-(s*a+u) = s*(t-a) by ring, show s*t+u-(s*b+u) = s*(t-b) by ring]
  have hbt := sub_ne_zero.mpr (Ne.symm hb)
  field_simp

/-- A multiplicative copy centered at zero moves any nonzero pin injectively. -/
theorem distinct_pins (u v : F) (ht : t ≠ 0) (h : u*t = v*t) : u = v :=
  mul_right_cancel₀ ht h

#print axioms copies
#print axioms energy
#print axioms affine_ratio
#print axioms distinct_pins

end ProximityGap.PaleyShiftedEnergy
