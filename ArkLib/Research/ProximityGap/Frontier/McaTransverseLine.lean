/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.DeepListMcaTransfer

/-! # Adding an affine message line to an existing population

Reserve one private site for each new label. The common part determines
the direction of the message line. A discrepancy on the private site
prevents a joint explanation even though the scalar combination fits.
-/

set_option autoImplicit false
namespace ProximityGap.McaTransverseLine
open Finset Polynomial Code
open scoped NNReal ENNReal

variable {F I : Type} [Field F] [Fintype I] [Nonempty I] [DecidableEq I]

omit [Nonempty I] in
/-- Each label uses the common agreements and its own private site.
The other sites impose no condition on this witness. -/
theorem event (D : I ↪ F) (P R : F[X]) (u v : I → F) (δ : ℝ≥0) {k : ℕ}
    (hP : P.natDegree < k) (hR : R.natDegree < k) (S : Finset I)
    (hk : k ≤ S.card) (hs : (1-δ) * Fintype.card I ≤ ((S.card+1 : ℕ) : ℝ≥0))
    (hu : ∀ i ∈ S, u i = P.eval (D i)) (hv : ∀ i ∈ S, v i = R.eval (D i))
    (x : I) (hx : x ∉ S) (t : F)
    (hfit : u x + t * v x = P.eval (D x) + t * R.eval (D x))
    (hdiff : v x ≠ R.eval (D x)) :
    mcaEvent (F := F) (ReedSolomon.code D k : Set (I → F)) δ u v t := by
  classical
  let : NeZero k := ⟨by omega⟩
  have hdeg : (P + C t * R).natDegree < k := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt hP
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) hR
  refine ⟨insert x S, by rwa [card_insert_of_notMem hx], ⟨fun i => (P + C t * R).eval (D i),
    ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval _ hdeg
      (fun _ => rfl), ?_⟩, ?_⟩
  · intro i hi
    change (P + C t * R).eval (D i) = u i + t * v i
    rw [eval_add, eval_mul, eval_C]
    rcases mem_insert.mp hi with rfl | hi
    · exact hfit.symm
    · rw [hu i hi, hv i hi]
  · rintro ⟨_,_,w,hw,hjoint⟩
    obtain ⟨b,hb,he⟩ := ReedSolomon.mem_code_iff_eval_of_ne_zero.mp hw
    have eq (i : I) (hi : i ∈ insert x S) : b.eval (D i) = v i :=
      (he i).trans (hjoint i hi).2
    have h : b = R := by
      apply Polynomial.eq_of_degrees_lt_of_eval_index_eq S D.injective.injOn
      · apply degree_le_natDegree.trans_lt
        exact_mod_cast (show b.natDegree < S.card by omega)
      · apply degree_le_natDegree.trans_lt
        exact_mod_cast (show R.natDegree < S.card by omega)
      · intro i hi
        exact (eq i (mem_insert_of_mem hi)).trans (hv i hi)
    exact hdiff ((eq x (mem_insert_self x S)).symm.trans (by rw [h]))

/-- Extend the lower bound for one received pair using the additional line. -/
theorem extend [Fintype F] [DecidableEq F] (D : I ↪ F) (P R : F[X])
    (u v : I → F) (δ : ℝ≥0) {k : ℕ} (hP : P.natDegree < k) (hR : R.natDegree < k)
    (S W : Finset I) (hk : k ≤ S.card)
    (hs : (1-δ) * Fintype.card I ≤ ((S.card+1 : ℕ) : ℝ≥0))
    (hu : ∀ i ∈ S, u i = P.eval (D i)) (hv : ∀ i ∈ S, v i = R.eval (D i))
    (hdis : Disjoint W S) (t : I → F) (ht : Set.InjOn t W)
    (hfit : ∀ x ∈ W, u x + t x * v x = P.eval (D x) + t x * R.eval (D x))
    (hdiff : ∀ x ∈ W, v x ≠ R.eval (D x))
    (L : Finset F) (hout : ∀ x ∈ W, t x ∉ L)
    (hL : ∀ z ∈ L, mcaEvent (F := F) (ReedSolomon.code D k : Set (I → F)) δ u v z) :
    ((L.card + W.card : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      epsMCA (F := F) (ReedSolomon.code D k : Set (I → F)) δ := by
  have dis : Disjoint L (W.image t) := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact hout x hx hz
  have hc : (L ∪ W.image t).card = L.card + W.card := by
    rw [card_union_of_disjoint dis, card_image_of_injOn ht]
  rw [← hc]
  apply MCAWitnessSpread.epsMCA_ge_card_div_of_mcaEvent_set
    (ReedSolomon.code D k : Set (I → F)) δ ![u,v] (L ∪ W.image t)
  intro z hz
  rcases mem_union.mp hz with hz | hz
  · exact hL z hz
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact event D P R u v δ hP hR S hk hs hu hv x
      (disjoint_left.mp hdis hx) (t x) (hfit x hx) (hdiff x hx)

#print axioms event
#print axioms extend
end ProximityGap.McaTransverseLine
