/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Projecting a family while moving its challenge labels

The geometric application uses the spans of pairs of selected points
as forbidden subspaces. We prove the finite projection argument in
its contraposed form. The shifted polynomial basis and the application
to maximal families are developed in the companion note.
-/

set_option autoImplicit false
namespace ProximityGap.McaMovingLabels

open Finset
variable {F V I : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- If a subspace contains two different points of an affine chart of
a projective line, then it contains both generating vectors. -/
theorem both (W : Submodule F V) (x y : V) {a b : F} (ne : a ≠ b)
    (ha : x + a • y ∈ W) (hb : x + b • y ∈ W) :
    x ∈ W ∧ y ∈ W := by
  have h := W.sub_mem ha hb
  rw [add_sub_add_left_eq_sub, ← sub_smul] at h
  have hy := W.smul_mem (a - b)⁻¹ h
  rw [← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ne), one_smul] at hy
  have hx := W.sub_mem ha (W.smul_mem a hy)
  rw [add_sub_cancel_right] at hx
  exact ⟨hx, hy⟩

/-- If every possible center destroys some selected point or identifies
two selected points, one of the forbidden spans contains the full line.
Diagonal pairs can be used to include the selected points themselves. -/
theorem occupied [Fintype F] [Fintype I] (W : I → I → Submodule F V) (x y : V)
    (room : Fintype.card I * Fintype.card I < Fintype.card F)
    (sat : ∀ t : F, ∃ i j, x + t • y ∈ W i j) :
    ∃ i j, x ∈ W i j ∧ y ∈ W i j := by
  classical
  choose i j hit using sat
  by_contra! hn
  have inj : Function.Injective (fun t => (i t, j t)) := by
    intro a b hab
    obtain ⟨hi, hj⟩ := Prod.mk.inj hab
    by_contra ne
    have hb := hit b
    rw [← hi, ← hj] at hb
    exact hn (i a) (j a) (both _ _ _ ne (hit a) hb).1 (both _ _ _ ne (hit a) hb).2
  have impossible := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod] at impossible
  exact (not_lt_of_ge impossible) room

/-- The short polynomial relations determine one rational correction
even when some coefficients of the label direction vanish. -/
theorem correction (p r : I → F) (compat : ∀ i j, r i * p j = r j * p i)
    (zero : ∀ i, p i = 0 → r i = 0) :
    ∃ c : F, ∀ i, r i = p i * c := by
  by_cases h : ∀ i, p i = 0
  · exact ⟨0, fun i => by rw [zero i (h i), mul_zero]⟩
  push Not at h
  obtain ⟨j, hj⟩ := h
  refine ⟨r j / p j, fun i => ?_⟩
  rw [← mul_div_assoc, eq_div_iff hj, mul_comm (p i)]
  exact compat i j

/-- The degree budget of the long rows at both half-rate scores. -/
theorem dimension (s q delta : ℕ) (low : 8389833 ≤ s)
    (mass : delta + (q + 1) * (s + 1) ≤ 536870913) : q ≤ 62 := by
  by_contra! h
  have hq : 64 ≤ q + 1 := by omega
  have hs : 8389834 ≤ s + 1 := by omega
  have bound := Nat.mul_le_mul hq hs
  omega

/-- All ordered pairs, including diagonal pairs, fit in the BLS field. -/
theorem blsRoom :
    (154095187621958656428822154526901524486 : ℕ) ^ 2 <
      52435875175126190479447740508185965837690552500527637822603658699938581184513 := by
  norm_num

end ProximityGap.McaMovingLabels

#print axioms ProximityGap.McaMovingLabels.both
#print axioms ProximityGap.McaMovingLabels.occupied
#print axioms ProximityGap.McaMovingLabels.correction
#print axioms ProximityGap.McaMovingLabels.dimension
#print axioms ProximityGap.McaMovingLabels.blsRoom
