/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.DeepListMcaTransfer

/-! # Reusing a projected list on disjoint groups of sites

A scalar list has a rank-one restriction to a reserved region. Translate the
projection separately on each group to obtain many distinct bad scalars on
one received pair. See docs/research/proximity-gap/mca-derivative-pole.md.
-/

set_option autoImplicit false
namespace ProximityGap.McaProjectedList
open Finset Polynomial Code
open scoped NNReal ENNReal

variable {F I J : Type} [Field F] [Fintype F]

/-- Pick translates one at a time, excluding differences with earlier images. -/
theorem pack (V : Finset F) (W : Finset J)
    (h : W.card * V.card ^ 2 < Fintype.card F) :
    ∃ β : J → F, Set.InjOn (fun a : J × F => a.2 - β a.1) ↑(W ×ˢ V) := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert j W hj ih =>
    have h' : W.card * V.card ^ 2 < Fintype.card F :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_le_card (subset_insert j W))) h
    obtain ⟨β,hβ⟩ := ih h'
    let T := (W ×ˢ (V ×ˢ V)).image fun a => a.2.1 - (a.2.2 - β a.1)
    have hT : T.card < (univ : Finset F).card := by
      refine lt_of_le_of_lt card_image_le ?_
      simpa only [card_product, card_univ, pow_two] using h'
    obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card hT
    have sep (l : J) (hl : l ∈ W) (x y : F) (hx : x ∈ V) (hy : y ∈ V) :
        x - b ≠ y - β l := by
      intro he
      apply hb
      exact mem_image.mpr ⟨(l,x,y), mem_product.mpr ⟨hl,mem_product.mpr ⟨hx,hy⟩⟩,
        by dsimp; rw [← he]; abel⟩
    refine ⟨fun i => if i = j then b else β i, ?_⟩
    rintro ⟨i,x⟩ hi ⟨l,y⟩ hl he
    obtain ⟨hi,hx⟩ := mem_product.mp hi
    obtain ⟨hl,hy⟩ := mem_product.mp hl
    dsimp only at hi hx hl hy he
    rcases mem_insert.mp hi with rfl | hiW <;> rcases mem_insert.mp hl with rfl | hlW
    · simpa using he
    · have hn : l ≠ i := by rintro rfl; contradiction
      exact (sep l hlW x y hx hy (by simpa [hn] using he)).elim
    · have hn : i ≠ l := by rintro rfl; contradiction
      exact (sep i hiW y x hy hx (by simpa [hn] using he.symm)).elim
    · have h₁ : i ≠ j := by rintro rfl; contradiction
      have h₂ : l ≠ j := by rintro rfl; contradiction
      exact hβ (mem_product.mpr ⟨hiW,hx⟩) (mem_product.mpr ⟨hlW,hy⟩)
        (by simpa [h₁,h₂] using he)

#print axioms pack

variable [Fintype I] [Nonempty I] [DecidableEq J]

/-- Different groups can use different lists. Each entry of L selects one
amplitude on one group. The union of all amplitudes is contained in V. -/
theorem transfer (D : I ↪ F) (V : Finset F) (W : Finset J)
    (L : Finset (J × F)) (hL : L ⊆ W ×ˢ V)
    (R : Finset I) (group : I → J) (S : J × F → Finset I)
    (u A H : I → F) (p : J × F → F[X]) {k t g : ℕ} (hk : 0 < k) (ht : k ≤ t)
    (hg : 0 < g) (hroom : W.card * V.card ^ 2 < Fintype.card F)
    (hS : ∀ a ∈ L, (S a).card = t) (hout : ∀ a ∈ L, Disjoint (S a) R)
    (hdeg : ∀ a ∈ L, (p a).natDegree < k)
    (hfit : ∀ a ∈ L, ∀ i ∈ S a, (p a).eval (D i) = u i)
    (hproj : ∀ a ∈ L, ∀ i ∈ R, group i = a.1 → (p a).eval (D i) = A i + H i * a.2)
    (hne : ∀ i ∈ R, H i ≠ 0) (hsize : ∀ j ∈ W, (R.filter fun i => group i = j).card = g)
    (δ : ℝ≥0) (hδ : (1 - δ) * Fintype.card I ≤ ((t + g : ℕ) : ℝ≥0)) :
    (L.card : ℝ≥0∞) / Fintype.card F ≤
      epsMCA (F := F) (ReedSolomon.code D k : Set (I → F)) δ := by
  classical
  obtain ⟨β,hβ⟩ := pack V W hroom
  let vals := L.image (fun a : J × F => a.2 - β a.1)
  let v₀ := fun i => if i ∈ R then A i + H i * β (group i) else u i
  let v₁ := fun i => if i ∈ R then H i else 0
  have hv : vals.card = L.card := card_image_of_injOn (hβ.mono hL)
  rw [← hv]
  apply MCAWitnessSpread.epsMCA_ge_card_div_of_mcaEvent_set
    (ReedSolomon.code D k : Set (I → F)) δ ![v₀,v₁] vals
  intro γ hγ
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hγ
  have hj := (mem_product.mp (hL ha)).1
  let P := R.filter fun i => group i = a.1
  have hP : P.card = g := hsize a.1 hj
  have ho (i : I) (hi : i ∈ S a) : i ∉ R := disjoint_left.mp (hout a ha) hi
  have hdis : Disjoint (S a) P := (hout a ha).mono_right (filter_subset _ _)
  refine ⟨S a ∪ P, ?_, ⟨fun i => (p a).eval (D i),
    ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval _ (hdeg a ha)
      (fun _ => rfl), ?_⟩, ?_⟩
  · rwa [card_union_of_disjoint hdis, hS a ha, hP]
  · intro i hi
    change (p a).eval (D i) = v₀ i + (a.2 - β a.1) * v₁ i
    rcases mem_union.mp hi with hi | hi
    · simp [v₀,v₁,ho i hi,hfit a ha i hi]
    · obtain ⟨hr,hj'⟩ := mem_filter.mp hi
      simp only [v₀,v₁,ite_eq_left hr,hj',hproj a ha i hr hj']
      ring
  · rintro ⟨_,_,v,hv',hjoint⟩
    let : NeZero k := ⟨hk.ne'⟩
    obtain ⟨b,hb,he⟩ := ReedSolomon.mem_code_iff_eval_of_ne_zero.mp hv'
    have eq (i : I) (hi : i ∈ S a ∪ P) : b.eval (D i) = v₁ i :=
      (he i).trans (hjoint i hi).2
    have hz : b = 0 := by
      apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (S a) D.injective.injOn
      · apply degree_le_natDegree.trans_lt
        exact_mod_cast (show b.natDegree < (S a).card by rw [hS a ha]; omega)
      · simp
      · intro i hi
        rw [eq i (mem_union_left _ hi)]
        simp [v₁,ho i hi]
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by omega)
    have hr := (mem_filter.mp hi).1
    exact hne i hr (by simpa [hz,v₁,hr] using (eq i (mem_union_right _ hi)).symm)

#print axioms transfer
end ProximityGap.McaProjectedList
