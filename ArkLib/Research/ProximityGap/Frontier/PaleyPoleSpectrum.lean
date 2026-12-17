/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The character budget and the comparison of two products

Use additive notation on the group of nonzero field elements. A character
applied to an alternating sum around a rectangle gives the corresponding
summand of the fourth trace. The collision identity permits independent
sample spaces and arbitrary functions into the group.
-/

noncomputable section
namespace ProximityGap.PaleyPoleSpectrum

open Finset

variable {F : Type*} [Field F]

/-- The rectangular product has no nondegenerate equality. -/
theorem difference_eq (a b c d : F) :
    (a-b)*(c-d) = (a-d)*(c-b) ↔ a = c ∨ b = d := by
  rw [← sub_eq_zero, show (a-b)*(c-d) - (a-d)*(c-b) = (a-c)*(b-d) by ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Using different poles for the row and column gives a translated product. -/
theorem two_poles (a b s t : F) (ha : a ≠ s) (hb : b ≠ t) :
    (t-s) * ((b-a)/((a-s)*(b-t))) =
    1 - (a-t)/(a-s) * ((b-s)/(b-t)) := by
  have h := sub_ne_zero.mpr ha
  have k := sub_ne_zero.mpr hb
  field_simp
  ring

variable {X Y G : Type*} [Fintype X] [Fintype Y] [AddCommGroup G] [Fintype G]

/-- Products around all ordered rectangles, including coincidences. -/
def fourth (f : X → Y → G) (ψ : AddChar G ℂ) : ℂ :=
  ∑ a, ∑ c, ∑ b, ∑ d, ψ (f a b + f c d - (f a d + f c b))

/-- The sum of fourth traces is exactly the group size times the number
of rectangles in which the row or column label repeats. -/
theorem budget (f : X → Y → G)
    (hf : ∀ a c b d, f a b + f c d = f a d + f c b ↔ a = c ∨ b = d) :
    (∑ ψ, fourth f ψ) =
      (Fintype.card G : ℂ) * Fintype.card X * Fintype.card Y *
        ((Fintype.card X : ℂ) + Fintype.card Y - 1) := by
  classical
  have h (a c : X) (b d : Y) :
      (∑ ψ : AddChar G ℂ, ψ (f a b + f c d - (f a d + f c b))) =
      (Fintype.card G : ℂ) *
        ((if a = c then 1 else 0) + (if b = d then 1 else 0) -
         (if a = c then 1 else 0) * (if b = d then 1 else 0)) := by
    rw [AddChar.sum_apply_eq_ite, sub_eq_zero, hf]
    by_cases hr : a = c <;> by_cases hs : b = d <;> simp [hr, hs]
  unfold fourth
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (AddChar G ℂ)))]
  simp_rw [h]
  simp [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
  ring

/-- Orthogonality converts a comparison of independent products into a
sum of two character coefficients. Variables x,y can encode full tuples. -/
theorem compare [DecidableEq G] (f : X → G) (g : Y → G) :
    (∑ ψ : AddChar G ℂ, (∑ x, ψ (f x)) * ∑ y, ψ (-g y)) =
    ∑ x, ∑ y, if f x = g y then (Fintype.card G : ℂ) else 0 := by
  classical
  simp only [sum_mul, mul_sum, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (AddChar G ℂ)))]
  simp only [AddChar.sum_apply_eq_ite, sub_eq_zero]
  rw [sum_comm]

#print axioms difference_eq
#print axioms two_poles
#print axioms budget
#print axioms compare

end ProximityGap.PaleyPoleSpectrum
