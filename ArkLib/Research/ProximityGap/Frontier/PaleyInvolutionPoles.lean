/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Inversion poles of a nondegenerate symmetric bilinear form

A fixed projective coefficient triple can occur at at most two poles when
the transformed form is a shifted sum, or a shifted product at a prescribed center.
-/

namespace ProximityGap.PaleyInvolutionPoles

open Finset

variable {F : Type*} [Field F]

/-- Affine chart of a symmetric bilinear form on pairs of projective points. -/
def form (a b d x y : F) := a * x * y + b * (x + y) + d

/-- Pull back through inversion at r and clear the two linear denominators. -/
theorem pullback (A B C r x y : F) :
    A + B * (x - r + (y - r)) + C * (x - r) * (y - r) =
      form C (B - C * r) (A - 2 * B * r + C * r ^ 2) x y := by
  unfold form
  ring

theorem determinant (A B C r : F) :
    C * (A - 2 * B * r + C * r ^ 2) - (B - C * r) ^ 2 = A * C - B ^ 2 := by
  ring

/-- A traceless matrix sends each point to the root of the form in the other
variable. Its square is scalar, with scalar equal to minus the determinant. -/
theorem involution (a b d x y : F) :
    let u := -b * x - d * y
    let v := a * x + b * y
    (-b * u - d * v, a * u + b * v) = ((b ^ 2 - a * d) * x, (b ^ 2 - a * d) * y) := by
  dsimp
  congr 1 <;> ring

/-- The relation on the transformed coefficients, in the original coordinates.
The scalar e allows any choice of representative of the projective triple. -/
theorem recover (u v A B C r e : F) :
    u * (e * C * r + e * (B - C * r)) +
      v * form (e * C) (e * (B - C * r)) (e * (A - 2 * B * r + C * r ^ 2)) r r =
      e * (u * B + v * A) := by
  unfold form
  ring

private theorem two_roots (A B C : F) (hn : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0)
    (s : Finset F) (hs : ∀ x ∈ s, A * x ^ 2 + B * x + C = 0) : s.card ≤ 2 := by
  classical
  by_cases he : s.Nonempty
  · obtain ⟨x, hx⟩ := he
    have h (y : F) (hy : y ∈ s.erase x) : A * (y + x) + B = 0 := by
      obtain ⟨hne, hy⟩ := mem_erase.mp hy
      apply (mul_eq_zero.mp (show (y - x) * (A * (y + x) + B) = 0 by
        linear_combination hs y hy - hs x hx)).resolve_left (sub_ne_zero.mpr hne)
    have hc : (s.erase x).card ≤ 1 := by
      refine card_le_one.mpr fun y hy z hz => ?_
      have ha : A ≠ 0 := by
        intro ha
        have hb : B = 0 := by simpa only [ha, zero_mul, zero_add] using h y hy
        have hc : C = 0 := by simpa only [ha, hb, zero_mul, zero_add] using hs x hx
        simp [ha, hb, hc] at hn
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show A * (y - z) = 0 by
        linear_combination h y hy - h z hz)).resolve_left ha)
    rw [card_erase_of_mem hx] at hc
    omega
  · simp [not_nonempty_iff_eq_empty.mp he]

/-- Use (u,v) = (0,1) for all shifted sums. Use (1,c) for all shifted products
with fixed center c. There is no factor for the number of possible shifts. -/
theorem pole_bound (a b d u v : F) (ho : (2 : F) ≠ 0) (hn : a * d - b ^ 2 ≠ 0)
    (huv : u ≠ 0 ∨ v ≠ 0) (s : Finset F)
    (hs : ∀ r ∈ s, u * (a * r + b) + v * form a b d r r = 0) : s.card ≤ 2 := by
  have h : v * a ≠ 0 ∨ u * a + 2 * v * b ≠ 0 ∨ u * b + v * d ≠ 0 := by
    by_cases hv : v = 0
    · have hu := huv.resolve_right (not_not.mpr hv)
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun hb => hn (by rw [ha, hb]; ring)
        exact .inr (.inr (by simpa only [hv, zero_mul, add_zero] using mul_ne_zero hu hb))
      · right
        left
        simpa only [hv, mul_zero, zero_mul, add_zero] using mul_ne_zero hu ha
    · by_cases ha : a = 0
      · have hb : b ≠ 0 := fun hb => hn (by rw [ha, hb]; ring)
        right
        left
        simpa only [ha, mul_zero, zero_add] using mul_ne_zero (mul_ne_zero ho hv) hb
      · exact .inl (mul_ne_zero hv ha)
  refine two_roots _ _ _ h s fun r hr => ?_
  have h₀ := hs r hr
  unfold form at h₀
  linear_combination h₀

#print axioms pullback
#print axioms determinant
#print axioms involution
#print axioms recover
#print axioms pole_bound

end ProximityGap.PaleyInvolutionPoles
