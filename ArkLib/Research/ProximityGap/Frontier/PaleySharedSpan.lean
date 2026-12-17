/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Commute

/-!
# Common signed polynomial evaluations require a strict majority

A nonzero word that is a signed short evaluation for every column must
be supported on a strict majority of rows, all equal up to row signs.
The sign of each column relative to a base column is fixed there.
-/

namespace ProximityGap.PaleySharedSpan

open Polynomial Finset

variable {F ι : Type*} [Field F]

/-- Two signed representations of the same word agree up to a global sign. -/
theorem rigidity (A : Finset F) (P Q : F[X]) (v w : F → F)
    (hp : 2 * P.natDegree < A.card) (hq : 2 * Q.natDegree < A.card)
    (hv : ∀ x ∈ A, v x ^ 2 = 1) (hw : ∀ x ∈ A, w x ^ 2 = 1)
    (h : ∀ x ∈ A, v x * P.eval x = w x * Q.eval x) :
    P = Q ∨ P = -Q := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  refine eq_of_natDegree_lt_card_of_eval_eq' _ _ A ?_ ?_
  · intro x hx
    have he := congrArg (fun t : F => t ^ 2) (h x hx)
    simpa only [eval_pow, mul_pow, hv x hx, hw x hx, one_mul] using he
  · simp only [natDegree_pow]
    omega

/-- A common nonzero evaluation forces the same choice of relative column
sign at every point of one support of size strictly greater than half. -/
theorem majority (A : Finset F) (P : ι → F[X]) (w : ι → F → F)
    (base : ι) (hn : P base ≠ 0) (hp : ∀ j, 2 * (P j).natDegree < A.card)
    (hw : ∀ j, ∀ x ∈ A, w j x ^ 2 = 1)
    (h : ∀ j, ∀ x ∈ A, w j x * (P j).eval x = w base x * (P base).eval x) :
    ∃ S : Finset F, S ⊆ A ∧ A.card < 2 * S.card ∧
      ∀ j, (∀ x ∈ S, w j x = w base x) ∨ (∀ x ∈ S, w j x = -w base x) := by
  classical
  let S := A.filter fun x => (P base).eval x ≠ 0
  have hs : S ⊆ A := filter_subset _ _
  refine ⟨S, hs, ?_, ?_⟩
  · have hz : (A \ S).card ≤ (P base).natDegree := by
      by_contra! hlt
      apply hn
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ _ ?_ hlt
      intro x hx
      obtain ⟨ha, hns⟩ := mem_sdiff.mp hx
      exact Classical.byContradiction fun he => hns (mem_filter.mpr ⟨ha, he⟩)
    rw [card_sdiff_of_subset hs] at hz
    have hb := hp base
    omega
  · intro j
    rcases rigidity A (P j) (P base) (w j) (w base)
        (hp j) (hp base) (hw j) (hw base) (h j) with he | he
    · left
      intro x hx
      apply mul_right_cancel₀ (mem_filter.mp hx).2
      simpa only [he] using h j x (hs hx)
    · right
      intro x hx
      apply mul_right_cancel₀ (mem_filter.mp hx).2
      have hu := h j x (hs hx)
      rw [he, eval_neg, mul_neg, neg_eq_iff_eq_neg] at hu
      rw [neg_mul]
      exact hu

#print axioms rigidity
#print axioms majority

end ProximityGap.PaleySharedSpan
