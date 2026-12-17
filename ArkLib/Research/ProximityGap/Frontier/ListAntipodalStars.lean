/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-!
# Antipodal copies of an exchange

The multiplier stays fixed on negating the four labels. The ratio
of two evaluations of the quadratic divided by its argument rules out
at most one second root when the first is specified. Agreement of a
rational function on many antipodal pairs propagates to all pairs.
-/

set_option autoImplicit false
namespace ProximityGap.ListAntipodalStars
open Polynomial

variable {K : Type*} [Field K]

/-- Rotation by the element of order two preserves a gain. -/
theorem negate_gain (x y r s : K) :
    (-y)*(-x- -r)*(-x- -s)/((-x)*(-y- -r)*(-y- -s)) =
    y*(x-r)*(x-s)/(x*(y-r)*(y-s)) := by
  rw [show (-y)*(-x- -r)*(-x- -s) = -(y*(x-r)*(x-s)) by ring,
      show (-x)*(-y- -r)*(-y- -s) = -(x*(y-r)*(y-s)) by ring, neg_div_neg_eq]

/-- A ratio constraint with a fixed first root determines its partner. -/
theorem partner {x y r s t c : K} (hxy : x ≠ y) (hy : y ≠ 0) (hr : x ≠ r)
    (hs : y * (x - r) * (x - s) = c * x * (y - r) * (y - s))
    (ht : y * (x - r) * (x - t) = c * x * (y - r) * (y - t)) : s = t := by
  have h : y*(x-r)*(x-y)*(s-t) = 0 := by
    linear_combination (y-t)*hs - (y-s)*ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (mul_ne_zero hy (sub_ne_zero.mpr hr)) (sub_ne_zero.mpr hxy)))

/-- Equality of the values of Q(z)/z at two different points. -/
theorem paired_roots {x y r s : K} (hxy : x ≠ y)
    (eq : y * (x - r) * (x - s) = x * (y - r) * (y - s)) : x*y = r*s := by
  have h : (x-y)*(x*y-r*s) = 0 := by linear_combination eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxy))

/-- After the 33 prescribed roots have been removed, a rational model of
pole degree at most 108 cannot explain 108 matching pairs and one exception. -/
theorem antipodal_extension (A D : K[X]) (S : Finset K)
    (hA : A.natDegree ≤ 107) (hD : D.natDegree ≤ 108) (hs : S.card = 216)
    (same : ∀ x ∈ S, A.eval x * D.eval (-x) = A.eval (-x) * D.eval x) (y : K) :
    A.eval y * D.eval (-y) = A.eval (-y) * D.eval y := by
  let P := A * D.comp (-X) - A.comp (-X) * D
  have hd : P.natDegree < 216 := by
    refine (natDegree_sub_le ..).trans_lt (max_lt (natDegree_mul_le.trans_lt ?_)
      (natDegree_mul_le.trans_lt ?_)) <;>
      simp only [natDegree_comp, natDegree_neg, natDegree_X, mul_one] <;> omega
  have zero : P = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S (by
    intro x hx
    simp [P, eval_comp, same x hx]) (hs ▸ hd)
  have := congrArg (Polynomial.eval y) zero
  simpa [P, eval_comp, sub_eq_zero] using this

/-- If a negated exchange is available in both directions, the two
negated label sets were already the original label sets. -/
theorem double_copy {α : Type*} (neg : α → α) (inv : Function.Involutive neg)
    (T Q E : Set α)
    (left : ∀ x ∈ Q, neg x ∈ T) (right : ∀ x ∈ E, neg x ∉ T)
    (backLeft : ∀ x ∈ E, neg x ∈ (T \ Q) ∪ E)
    (backRight : ∀ x ∈ Q, neg x ∉ (T \ Q) ∪ E) :
    neg '' Q = Q ∧ neg '' E = E := by
  have fix (S : Set α) (h : ∀ x ∈ S, neg x ∈ S) : neg '' S = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact h _ hy
    · intro hx
      exact ⟨neg x, h _ hx, inv x⟩
  constructor
  · apply fix
    intro x hx
    by_contra h
    exact backRight _ hx (Or.inl ⟨left _ hx, h⟩)
  · apply fix
    intro x hx
    exact (backLeft _ hx).resolve_left fun h => right _ hx h.1

/-- Subtract the extra cost at one end only. The partner pays at most
the largest allowed price. -/
theorem copy_price (a b p q h : ℝ) (hb : b ≤ p) :
    min a h - max 0 (min a h + min p h - q) + min b h ≤ q := by
  have e : min b h ≤ min p h := min_le_min hb le_rfl
  linarith [le_max_right (0 : ℝ) (min a h + min p h - q)]

/-- The remaining cycles after suppressing one member of each antipodal pair. -/
theorem after_copies (N F W D removed : ℝ)
    (bound : 1779 < N + 28 + 81 + 27 + 0.88 * (W - D / 52))
    (sizes : N + 0.88 * F < 1623) (paths : W - D / 52 ≤ F + removed) :
    22 < removed := by
  linarith

#print axioms double_copy
#print axioms copy_price
#print axioms after_copies

#print axioms negate_gain
#print axioms partner
#print axioms paired_roots
#print axioms antipodal_extension

end ProximityGap.ListAntipodalStars
