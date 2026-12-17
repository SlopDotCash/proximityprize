/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Local rank saving from shifted chart truncation

All rank comparisons take place on the images. The source spaces can include
arbitrary polynomial coefficients even when global sections have bounded degree.
-/

set_option autoImplicit false

namespace ProximityGap.McaShiftedRank

open LinearMap Module

variable {F V U Vq Uq B VH : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup Vq] [Module F Vq] [AddCommGroup Uq] [Module F Uq]
  [AddCommGroup B] [Module F B] [AddCommGroup VH] [Module F VH]

private theorem descend (A : V →ₗ[F] Vq) (E : V →ₗ[F] B) (h : ker A ≤ ker E) :
    ∃ g : range A →ₗ[F] B, ∀ x, g (A.rangeRestrict x) = E x := by
  refine ⟨((ker A).liftQ E h).comp A.quotKerEquivRange.symm.toLinearMap, fun x => ?_⟩
  change (ker A).liftQ E h (A.quotKerEquivRange.symm ⟨A x, _⟩) = _
  rw [quotKerEquivRange_symm_apply_image]
  rfl

variable [FiniteDimensional F Vq]

private theorem rank_le (A : V →ₗ[F] Vq) (E : V →ₗ[F] B) (h : ker A ≤ ker E) :
    finrank F (range E) ≤ finrank F (range A) := by
  obtain ⟨g, hg⟩ := descend A E h
  apply le_trans _ g.finrank_range_le
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  exact ⟨_, hg x⟩

variable (A : V →ₗ[F] Vq) (A' : U →ₗ[F] Uq) (mul : U →ₗ[F] V) (E : V →ₗ[F] B)

/-- The marked jets descend to the free chart image. Their kernel there
contains the image of multiplication, which detects every shifted jet. -/
theorem shifted_rank (hfree : ker A ≤ ker E) (hshift : ker (A.comp mul) ≤ ker A')
    (hvanish : E.comp mul = 0) :
    finrank F (range E) + finrank F (range A') ≤ finrank F (range A) := by
  obtain ⟨g, hg⟩ := descend A E hfree
  rw [← g.finrank_range_add_finrank_ker]
  apply Nat.add_le_add
  · apply Submodule.finrank_mono
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hg x⟩
  · apply le_trans (rank_le (A.rangeRestrict.comp mul) A' ?_)
    · apply Submodule.finrank_mono
      rintro _ ⟨x, rfl⟩
      rw [mem_ker, comp_apply, hg]
      exact DFunLike.congr_fun hvanish x
    · intro x hx
      exact hshift (mem_ker.mpr (congrArg Subtype.val (mem_ker.mp hx)))

variable [FiniteDimensional F B]

/-- A separate presentation of the global sections only needs image
containment. There is no need to construct a map to the free source. -/
theorem shifted_rank_of_range_le (EH : VH →ₗ[F] B) (himage : range EH ≤ range E)
    (hfree : ker A ≤ ker E) (hshift : ker (A.comp mul) ≤ ker A')
    (hvanish : E.comp mul = 0) :
    finrank F (range EH) + finrank F (range A') ≤ finrank F (range A) := by
  apply le_trans _ (shifted_rank A A' mul E hfree hshift hvanish)
  exact Nat.add_le_add_right (Submodule.finrank_mono himage) _

/-- A global degree cutoff may restrict the marked image without having
to realize the shifted image inside that same cutoff. -/
theorem shifted_rank_comp (ι : VH →ₗ[F] V)
    (hfree : ker A ≤ ker E) (hshift : ker (A.comp mul) ≤ ker A')
    (hvanish : E.comp mul = 0) :
    finrank F (range (E.comp ι)) + finrank F (range A') ≤ finrank F (range A) := by
  exact shifted_rank_of_range_le A A' mul E (E.comp ι) (range_comp_le_range _ _)
    hfree hshift hvanish

#print axioms shifted_rank
#print axioms shifted_rank_of_range_le
#print axioms shifted_rank_comp

end ProximityGap.McaShiftedRank
