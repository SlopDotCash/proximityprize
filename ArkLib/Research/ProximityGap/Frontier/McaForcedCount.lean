/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaForcedVandermonde

/-! # Counting simultaneous coincidences with independent polynomial costs

Each outside point consumes at least one distinct second endpoint per
candidate over budget. The annihilators may depend on the pair, and
known roots inside the domain can be charged against the same budget.
-/

set_option autoImplicit false
open Polynomial Finset Code
open scoped NNReal ENNReal

namespace ProximityGap.McaForcedVandermonde
variable {F I J M : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [LinearOrder J] [AddCommGroup M] [Module F M]

private theorem charging (L : Finset J) (P : J × J → Prop) [DecidablePred P] {B : ℕ}
    (h : ∀ K ⊆ L, K.card = B+1 → ∃ e ∈ edges K, P e) :
    L.card - B ≤ ((edges L).filter P).card := by
  let E := (edges L).filter P
  let V := E.image Prod.snd
  have hh : (L \ V).card ≤ B := by
    by_contra! hn
    obtain ⟨K,hK,hc⟩ := exists_subset_card_eq (show B+1 ≤ (L \ V).card by omega)
    have hs : K ⊆ L := hK.trans sdiff_subset
    obtain ⟨e,he,hp⟩ := h K hs hc
    obtain ⟨ho,hlt⟩ := mem_filter.mp he
    obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp ho
    have hm : e ∈ E := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hs hi, hs hj, hne⟩, hlt⟩,hp⟩
    exact (mem_sdiff.mp (hK hj)).2 (mem_image.mpr ⟨e,hm,rfl⟩)
  have hv : V.card ≤ E.card := card_image_le
  have hm : L ⊆ L \ V ∪ V := by
    intro i hi
    by_cases he : i ∈ V
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,he⟩)
  have hL := (card_le_card hm).trans (card_union_le _ _)
  change L.card - B ≤ E.card
  omega

omit [Fintype F] [Fintype I] in
private theorem charge_roots (D : I ↪ F) (A : Finset F) (S : Finset I)
    (f : F[X]) (hn : f ≠ 0) (ha : ∀ z ∈ A, ∀ x, D x ≠ z)
    (hs : ∀ x ∈ S, f.eval (D x) = 0) :
    (A.filter (fun z => f.eval z = 0)).card + S.card ≤ f.natDegree := by
  let T := A.filter (fun z => f.eval z = 0)
  have hd : Disjoint T (S.map D) := by
    refine disjoint_left.mpr fun z hz hx => ?_
    obtain ⟨i,_,hi⟩ := mem_map.mp hx
    exact ha z (mem_filter.mp hz).1 i hi
  have hsub : T ∪ S.map D ⊆ f.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset,mem_roots hn]
    rcases mem_union.mp hz with h|h
    · exact (mem_filter.mp h).2
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    exact hs i hi
  have ht := card_le_card hsub
  rw [card_union_of_disjoint hd,card_map] at ht
  exact ht.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))

open Classical in
/-- On a safe grid every excess row costs one root at every outside
abscissa, even if the polynomial charging each pair was chosen separately.
A prescribed set of physical roots for each pair is charged in addition. -/
theorem simultaneous_budget (D : I ↪ F) (L : Finset J) (f : J → M →ₗ[F] F[X])
    (y : M → I → F) (δ : ℝ≥0) {k : ℕ} (hk : 0 < k)
    (hq : Nat.card F < 2^256)
    (hd : ∀ u, ∀ i ∈ L, (f i u).natDegree ≤ k)
    (ha : ∀ u, ∀ i ∈ L, ∃ S : Finset I,
      (1-δ)*Fintype.card I ≤ (S.card : ℝ≥0) ∧ k < S.card ∧
      ∀ x ∈ S, y u x = (f i u).eval (D x))
    (hsafe : ∀ v w : I → F,
      (univ.filter (mcaEvent (F:=F) (ReedSolomon.code D k : Set (I → F)) δ v w)).card ≤
        Nat.card F / 2^128)
    (G : J × J → F[X]) (S : J × J → Finset I)
    (hne : ∀ e ∈ edges L, G e ≠ 0)
    (hs : ∀ e ∈ edges L, ∀ x ∈ S e, (G e).eval (D x) = 0)
    (hG : ∀ e ∈ edges L, ∀ z : F, (∀ x, D x ≠ z) →
      (∀ u : M, (f e.1 u).eval z = (f e.2 u).eval z) → (G e).eval z = 0) :
    (Fintype.card F - Fintype.card I) * (L.card - Nat.card F / 2^128) +
      (∑ e ∈ edges L, (S e).card) ≤ ∑ e ∈ edges L, (G e).natDegree := by
  classical
  let A := (univ : Finset F) \ univ.map D
  let B := Nat.card F / 2^128
  have hA : A.card = Fintype.card F - Fintype.card I := by
    simp [A,card_sdiff_of_subset (subset_univ _)]
  have out (z : F) (hz : z ∈ A) : ∀ x, D x ≠ z :=
    fun x he => (mem_sdiff.mp hz).2 (mem_map.mpr ⟨x,mem_univ _,he⟩)
  have step (z : F) (hz : z ∈ A) :
      L.card - B ≤ ∑ e ∈ edges L, if (G e).eval z = 0 then 1 else 0 := by
    rw [sum_boole]
    refine charging L _ fun K hK hc => ?_
    obtain ⟨e,he,hf⟩ := forced_pair D K f y δ hk (show B < K.card by omega)
      (edge_room K _ hq hc) (fun u i hi => hd u i (hK hi))
      (fun u i hi => ha u i (hK hi)) hsafe z (out z hz)
    obtain ⟨ho,hlt⟩ := mem_filter.mp he
    obtain ⟨hi,hj,hne'⟩ := mem_offDiag.mp ho
    have he' : e ∈ edges L := mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨hK hi,hK hj,hne'⟩,hlt⟩
    exact ⟨e,he,hG e he' z (out z hz) hf⟩
  have hcount := sum_le_sum step
  rw [sum_const,smul_eq_mul,hA,sum_comm] at hcount
  refine (Nat.add_le_add_right hcount _).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  rw [sum_boole]
  exact charge_roots D A (S e) (G e) (hne e he) out (hs e he)

#print axioms simultaneous_budget
end ProximityGap.McaForcedVandermonde
