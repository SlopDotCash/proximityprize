/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaylorStripKernel
import ArkLib.Research.ProximityGap.Frontier.QuadraticParentFinite
import ArkLib.Research.ProximityGap.Frontier.TaylorParentBlocks

/-! # Exact rank peeling on arbitrary sparse Taylor supports

A strip forces the low top-jet columns to be independent even modulo all
remaining columns. Consequently their deletion subtracts exactly their count
from the rank. The retained support may have arbitrary first-jet gaps.
The parent bound below keeps the actual sparse residual rank, allowing the
same operation to be repeated inside a parent instead of charging a full triangle.
-/
set_option autoImplicit false
namespace ProximityGap.TaylorSparseRank
open MvPolynomial Module LinearMap Finset
open QuadraticTaylorParent QuadraticParentFinite
noncomputable section
variable {F : Type*} [Field F]

private instance finiteSpace (S : Finset Exp) :
    Module.Finite F (restrictSupport F (S : Set Exp)) :=
  Module.Finite.of_basis (basisRestrictSupport F _)

/-- The actual truncated Taylor map on a finite, possibly disconnected support. -/
def transform (S : Finset Exp) (c : ℕ) :=
  (((weightedTruncation outputWeight c).comp (taylor (K := F)).toLinearMap).domRestrict
    (restrictSupport F (S : Set Exp)))

/-- Rank of the actual polynomial image, without a support-pattern relaxation. -/
def imageRank (S : Finset Exp) (c : ℕ) : ℕ :=
  finrank F (LinearMap.range (transform (F := F) S c))

private theorem space_dim (S : Finset Exp) :
    finrank F (restrictSupport F (S : Set Exp)) = S.card := by
  rw [Module.finrank_eq_card_basis (basisRestrictSupport F _),
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- If every kernel is retained, deleting any other columns subtracts exactly their count. -/
theorem rank_delete (S U : Finset Exp) (c : ℕ) (hUS : U ⊆ S)
    (hkeep : ∀ P : MvPolynomial (Fin 3) F, P.support ⊆ S →
      weightedTruncation outputWeight c (taylor P) = 0 → P.support ⊆ U) :
    imageRank (F := F) S c + U.card = S.card + imageRank (F := F) U c := by
  let E : LinearMap.ker (transform (F := F) S c) ≃ₗ[F]
      LinearMap.ker (transform (F := F) U c) :=
    { toFun := fun P => ⟨⟨P.val.val, hkeep P.val.val P.val.property P.property⟩, P.property⟩
      invFun := fun P => ⟨⟨P.val.val, fun e he => hUS (P.val.property he)⟩, P.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he := E.finrank_eq
  have hS := (transform (F := F) S c).finrank_range_add_finrank_ker
  have hU := (transform (F := F) U c).finrank_range_add_finrank_ker
  rw [space_dim] at hS hU
  unfold imageRank
  omega

/-- Arbitrary gaps are permitted, provided every potentially dependent column is retained. -/
theorem strip_rank_delete (S U : Finset Exp) (t lo W c s : ℕ) (hUS : U ⊆ S)
    (ht : ∀ e ∈ S, e 0 + e 1 + e 2 = t)
    (hw : ∀ e ∈ S, lo ≤ e 1 + 2 * e 2 ∧ e 1 + 2 * e 2 ≤ W)
    (hcost : ∀ i < s, i + 2 * (W - lo) < c)
    (hretain : ∀ e ∈ S, s ≤ e 2 → e ∈ U) :
    imageRank (F := F) S c + U.card = S.card + imageRank (F := F) U c := by
  apply rank_delete S U c hUS
  intro P hP hz e he
  have horder := (weightedTruncation_eq_zero_iff _ _ _).mp hz
  have hh := TaylorStripKernel.homogeneous_kernel_support P t lo W c s
    (fun e he => ht e (hP he)) (fun e he => hw e (hP he)) hcost horder
  exact hretain e (hP he) (hh e he)

/-- Closed exact rank formula after removing the forced independent low layers. -/
theorem strip_rank_peel (S : Finset Exp) (t lo W c : ℕ)
    (ht : ∀ e ∈ S, e 0 + e 1 + e 2 = t)
    (hw : ∀ e ∈ S, lo ≤ e 1 + 2 * e 2 ∧ e 1 + 2 * e 2 ≤ W) :
    imageRank (F := F) S c =
      (S.filter fun e => e 2 < c - 2 * (W - lo)).card +
      imageRank (F := F) (S.filter fun e => c - 2 * (W - lo) ≤ e 2) c := by
  classical
  have h := strip_rank_delete (F := F) S
    (S.filter fun e => c - 2 * (W - lo) ≤ e 2) t lo W c (c - 2 * (W - lo))
    (filter_subset _ _) ht hw (fun i hi => by omega)
    (fun e he hs => mem_filter.mpr ⟨he,hs⟩)
  have hc := card_filter_add_card_filter_not (s := S)
    (fun e => c - 2 * (W - lo) ≤ e 2)
  simp only [not_le] at hc
  omega

/-- Sparse residual ranks can be reused recursively under any certified nonzero parent. -/
theorem parent_rank (S U : Finset Exp) (P : MvPolynomial (Fin 3) F) (c s r : ℕ)
    (hne : P ≠ 0) (horder : taylor P ∈ restrictWeightedOrder outputWeight s)
    (hS : ∀ e ∈ U, (P * monomial e (1 : F)).support ⊆ S)
    (hr : imageRank (F := F) U (c - s) ≤ r) :
    imageRank (F := F) S c + U.card ≤ S.card + r := by
  have hmem : ∀ Q ∈ restrictSupport F (U : Set Exp),
      P * Q ∈ restrictSupport F (S : Set Exp) := by
    intro Q hQ
    rw [Q.as_sum, Finset.mul_sum]
    apply Submodule.sum_mem
    intro e he
    have hh : P * monomial e (1 : F) ∈ restrictSupport F (S : Set Exp) := hS e (hQ he)
    have hh' := (restrictSupport F (S : Set Exp)).smul_mem (Q.coeff e) hh
    simpa only [← mul_smul_comm, smul_monomial, smul_eq_mul, mul_one] using hh'
  have h := polynomial_parent_rank (restrictSupport F (S : Set Exp))
    (restrictSupport F (U : Set Exp)) P s c hne horder hmem
  rw [space_dim, space_dim] at h
  exact h.trans (Nat.add_le_add_left hr _)

/-- The sparse peeling bound applies to the actual normalized block, with no downset condition. -/
theorem block_rank_peel (P : Finset (ℕ × ℕ)) (t lo W outlo c : ℕ) :
    (TaylorParentBlocks.block (F := F) P t lo (W + 1) outlo c).rank ≤
      ((TaylorParentSupport.sources P t lo (W + 1)).filter
        fun e => e 2 < c - 2 * (W - lo)).card +
      imageRank (F := F) ((TaylorParentSupport.sources P t lo (W + 1)).filter
        fun e => c - 2 * (W - lo) ≤ e 2) c := by
  have hh := TaylorParentBlocks.rank_truncation (F := F) P t lo (W + 1) outlo c
  change _ ≤ imageRank (F := F) (TaylorParentSupport.sources P t lo (W + 1)) c at hh
  rw [strip_rank_peel _ t lo W c] at hh
  · exact hh
  · intro e he
    exact (TaylorParentSupport.mem_sources.mp he).1
  · intro e he
    have h := (TaylorParentSupport.mem_sources.mp he).2.2
    omega

/-- A parent can recurse only on the part of its residual support where kernels can remain. -/
theorem recursive_parent_strip (S U : Finset Exp) (P : MvPolynomial (Fin 3) F)
    (c s t lo W r : ℕ) (hne : P ≠ 0)
    (horder : taylor P ∈ restrictWeightedOrder outputWeight s)
    (hS : ∀ e ∈ U, (P * monomial e (1 : F)).support ⊆ S)
    (ht : ∀ e ∈ U, e 0 + e 1 + e 2 = t)
    (hw : ∀ e ∈ U, lo ≤ e 1 + 2 * e 2 ∧ e 1 + 2 * e 2 ≤ W)
    (hr : imageRank (F := F) (U.filter fun e => c - s - 2 * (W - lo) ≤ e 2) (c - s) ≤ r) :
    imageRank (F := F) S c + U.card ≤ S.card +
      (U.filter fun e => e 2 < c - s - 2 * (W - lo)).card + r := by
  have hR := strip_rank_peel (F := F) U t lo W (c - s) ht hw
  have hh := parent_rank S U P c s
    ((U.filter fun e => e 2 < c - s - 2 * (W - lo)).card + r) hne horder hS
    (by rw [hR]; exact Nat.add_le_add_left hr _)
  simpa only [Nat.add_assoc] using hh

#print axioms rank_delete
#print axioms strip_rank_delete
#print axioms strip_rank_peel
#print axioms parent_rank
#print axioms block_rank_peel
#print axioms recursive_parent_strip
end
end ProximityGap.TaylorSparseRank
