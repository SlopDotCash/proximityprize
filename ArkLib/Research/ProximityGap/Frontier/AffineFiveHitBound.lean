/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineFourHitBound

/-! # An unconditional five-agreement affine MCA bound

Full four-site cores and their actual neighbors are charged directly from the
received rows. No local incidence price is an assumption.
-/
set_option autoImplicit false
namespace ProximityGap.AffineFiveHitBound
open Finset AffineCoreExclusion AffineFourHitBound
open scoped NNReal
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- Two direction fits sharing two sites glue to their union. -/
theorem fits_union (D : I ↪ F) (v : I → F) {A B : Finset I}
    (a : Fits D v A) (b : Fits D v B) (h : 2 ≤ (A ∩ B).card) : Fits D v (A ∪ B) := by
  obtain ⟨f,hf,ef⟩ := a
  obtain ⟨g,hg,eg⟩ := b
  have eq : f=g := ReedSolomon.eq_of_agree_of_card_le hf hg h (fun i hi =>
    (ef i (mem_inter.mp hi).1).trans (eg i (mem_inter.mp hi).2).symm)
  refine ⟨f,hf,fun i hi => ?_⟩
  rcases mem_union.mp hi with ha | hb
  · exact ef i ha
  · rw [eq]; exact eg i hb

/-- Three distinct triples with pairwise intersections of size at most one
cannot all fit inside a five-element set. -/
theorem triple_packing_five (S : Finset I) (hs : S.card=5) (L : Finset (Finset I))
    (sub : ∀ T ∈ L, T ⊆ S) (size : ∀ T ∈ L, T.card=3)
    (overlap : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) : L.card ≤ 2 := by
  by_cases small : L.card ≤ 1
  · omega
  obtain ⟨A,hA,B,hB,ne⟩ := one_lt_card.mp (by omega : 1 < L.card)
  have inter := overlap A hA B hB ne
  have unioncount := card_union_add_card_inter A B
  have unionle := card_le_card (union_subset (sub A hA) (sub B hB))
  have union : A ∪ B = S := eq_of_subset_of_card_le
    (union_subset (sub A hA) (sub B hB)) (by rw [size A hA,size B hB] at unioncount; omega)
  have only : L ⊆ {A,B} := by
    intro C hC
    by_contra off
    have ca : C ≠ A := fun eq => off (mem_insert.mpr (Or.inl eq))
    have cb : C ≠ B := fun eq => off (mem_insert.mpr (Or.inr (mem_singleton.mpr eq)))
    have ia := overlap C hC A hA ca
    have ib := overlap C hC B hB cb
    have eq : C = (C ∩ A) ∪ (C ∩ B) := by
      rw [← inter_union_distrib_left,union,inter_eq_left.mpr (sub C hC)]
    have bound := card_union_le (C ∩ A) (C ∩ B)
    rw [← eq,size C hC] at bound
    omega
  exact (card_le_card only).trans (by simp [ne])

open Classical in
/-- A five-site direction with no fitting four-subset has at least eight
non-fitting triples. This uses only affine uniqueness on pairs. -/
theorem five_density (D : I ↪ F) (v : I → F) (S : Finset I) (hs : S.card=5)
    (no_four : ∀ T ∈ S.powersetCard 4, ¬ Fits D v T) :
    8 ≤ ((S.powersetCard 3).filter fun T => ¬ Fits D v T).card := by
  classical
  let L := (S.powersetCard 3).filter (Fits D v)
  have sub : ∀ T ∈ L, T ⊆ S := fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).1
  have size : ∀ T ∈ L, T.card=3 := fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2
  have overlap : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1 := by
    intro A hA B hB ne
    by_contra! big
    have fit := fits_union D v (mem_filter.mp hA).2 (mem_filter.mp hB).2 (by omega)
    have cu : 4 ≤ (A ∪ B).card := by
      have ab := card_le_card (subset_union_left (s₁ := A) (s₂ := B))
      have bb := card_le_card (subset_union_right (s₁ := A) (s₂ := B))
      by_contra! small
      have ea : A=A ∪ B := eq_of_subset_of_card_le subset_union_left (by rw [size A hA]; omega)
      have eb : B=A ∪ B := eq_of_subset_of_card_le subset_union_right (by rw [size B hB]; omega)
      exact ne (ea.trans eb.symm)
    obtain ⟨T,ht,ct⟩ := exists_subset_card_eq cu
    exact no_four T (mem_powersetCard.mpr ⟨ht.trans (union_subset (sub A hA) (sub B hB)),ct⟩)
      (fits_mono D v fit ht)
  have cap := triple_packing_five S hs L sub size overlap
  have part := card_filter_add_card_filter_not (s := S.powersetCard 3) (p := Fits D v)
  rw [card_powersetCard,hs] at part
  change L.card + _ = 10 at part
  omega

/-- The full-support family theorem has no incidence hypotheses. -/
theorem family_bound (D : I ↪ F) (u v : I → F) (hn : Fintype.card I = 32)
    (Z : Finset F) (f : F → I → F)
    (witness : ∀ z ∈ Z, f z ∈ ReedSolomon.code D 2 ∧ 5 ≤ (hits u v z (f z)).card ∧
      ¬ Fits D v (hits u v z (f z))) : Z.card ≤ 760 := by
  classical
  let L := ((univ : Finset I).powersetCard 4).filter (IsCore D u v)
  let S (z : F) := hits u v z (f z)
  let slots (z : F) := ((S z).powersetCard 3).filter fun T => ¬ Fits D v T
  let exceptional (K : Finset I) := Z.filter fun z => (S z).card=5 ∧ K ⊆ S z
  let e (z : F) := (L.filter fun K => (S z).card=5 ∧ K ⊆ S z).card
  have cores : ∀ K ∈ L, IsCore D u v K := fun _ h => (mem_filter.mp h).2
  have sizes : ∀ K ∈ L, K.card=4 := fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2
  have density (z : F) (hz : z ∈ Z) : ((S z).card-1).choose 2 ≤ (slots z).card := by
    exact CircuitDensity.detecting_density (ReedSolomon.code D 2 : Set (I → F)) v (S z) 2
      (fun _ hc _ hd _ hcard hag => ReedSolomon.eq_of_agree_of_card_le hc hd hcard hag)
      (card_pos.mp (by have h := (witness z hz).2.1; change 5 ≤ (S z).card at h; omega))
      (witness z hz).2.2
  have row (z : F) (hz : z ∈ Z) : 8 ≤ (slots z).card + 2 * e z := by
    have large : 5 ≤ (S z).card := (witness z hz).2.1
    by_cases exact : (S z).card=5
    · by_cases any : ∃ T ∈ (S z).powersetCard 4, Fits D v T
      · obtain ⟨T,hT,fit⟩ := any
        obtain ⟨sub,ct⟩ := mem_powersetCard.mp hT
        have full := fitting_support_full D u v (witness z hz).1 exact (witness z hz).2.2 ct sub fit
        have member : T ∈ L.filter (fun K => (S z).card=5 ∧ K ⊆ S z) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ct⟩,full⟩,exact,sub⟩
        have ep : 0 < e z := card_pos.mpr ⟨T,member⟩
        have d := density z hz
        rw [exact] at d
        change 6 ≤ (slots z).card at d
        omega
      · have h := five_density D v (S z) exact (fun T ht hf => any ⟨T,ht,hf⟩)
        exact h.trans (Nat.le_add_right _ _)
    · have d := (Nat.choose_le_choose 2 (show 5 ≤ (S z).card-1 by omega)).trans (density z hz)
      change 10 ≤ (slots z).card at d
      omega
  have dis : (↑Z : Set F).PairwiseDisjoint slots := by
    intro z hz w hw ne
    apply disjoint_left.mpr
    intro T hT hT'
    exact (mem_filter.mp hT).2 (two_folds D u v ne (witness z hz).1 (witness w hw).1
      (mem_powersetCard.mp (mem_filter.mp hT).1).1
      (mem_powersetCard.mp (mem_filter.mp hT').1).1)
  let used := L.biUnion fun K => K.powersetCard 3
  have used_dis : (↑L : Set (Finset I)).PairwiseDisjoint (fun K => K.powersetCard 3) := by
    intro K hk H hh ne
    apply disjoint_left.mpr
    intro T ht ht'
    have st := (mem_powersetCard.mp ht).1
    have sh := (mem_powersetCard.mp ht').1
    have ct := (mem_powersetCard.mp ht).2
    apply ne
    apply core_eq D u v (cores K hk) (cores H hh)
    have hc := card_le_card (subset_inter st sh)
    omega
  have used_count : used.card = 4*L.card := by
    rw [card_biUnion used_dis]
    have eq : ∀ K ∈ L, (K.powersetCard 3).card = 4 := by
      intro K hk
      rw [card_powersetCard,sizes K hk]
      decide
    simp_rw [sum_congr rfl eq]
    simp [Nat.mul_comm]
  have disL : Disjoint used (Z.biUnion slots) := by
    apply disjoint_left.mpr
    intro T hT hT'
    obtain ⟨K,hK,ht⟩ := mem_biUnion.mp hT
    obtain ⟨z,_,hs⟩ := mem_biUnion.mp hT'
    exact (mem_filter.mp hs).2 (fits_mono D v (fits_core D u v (cores K hK))
      (mem_powersetCard.mp ht).1)
  have resource : (∑ z ∈ Z, (slots z).card)+4*L.card ≤ 4960 := by
    have sub : used ∪ Z.biUnion slots ⊆ (univ : Finset I).powersetCard 3 := by
      intro T hT
      rcases mem_union.mp hT with hl | hs
      · obtain ⟨K,_,ht⟩ := mem_biUnion.mp hl
        exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp ht).2⟩
      · obtain ⟨z,_,hT⟩ := mem_biUnion.mp hs
        exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp (mem_filter.mp hT).1).2⟩
    have h := card_le_card sub
    rw [card_union_of_disjoint disL,card_biUnion dis,used_count,card_powersetCard,card_univ,hn] at h
    have num : Nat.choose 32 3=4960 := by decide
    rw [num] at h
    omega
  have swap : ∑ K ∈ L, (exceptional K).card = ∑ z ∈ Z, e z := by
    simp only [exceptional,e,card_filter]
    rw [sum_comm]
  have local_price (K : Finset I) (hk : K ∈ L) :
      4 * (exceptional K).card + 3 * (neighbors L K).card ≤ 112 := by
    have h := exceptional_capacity D u v (r := 4) (by decide) (cores K hk) (sizes K hk)
      (neighbors L K) (fun H hh =>
        ⟨cores H (mem_filter.mp hh).1,sizes H (mem_filter.mp hh).1,
          (mem_filter.mp hh).2.1,(mem_filter.mp hh).2.2⟩)
      (exceptional K) f (fun z hz =>
        ⟨(witness z (mem_filter.mp hz).1).1,(mem_filter.mp hz).2.2,(mem_filter.mp hz).2.1⟩)
    simpa only [hn,Nat.reduceSub,Nat.reduceMul] using h
  have nbound := four_core_charge D u v L hn cores sizes
  have rbound := sum_le_sum local_price
  have rows := sum_le_sum row
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at rbound rows
  rw [swap] at rbound
  omega

open Classical in
/-- Unconditional actual bad-scalar count for every pair on an injective grid. -/
theorem mca_count_le [Fintype F] (D : I ↪ F) (hn : Fintype.card I = 32)
    (δ : ℝ≥0) (u v : I → F)
    (hδ : ∀ S : Finset I, (1-δ) * (Fintype.card I : ℝ≥0) ≤ S.card → 5 ≤ S.card) :
    (univ.filter (mcaEvent (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ u v)).card ≤ 760 := by
  classical
  let C := ReedSolomon.code D 2
  let Z := univ.filter (mcaEvent (F := F) (C : Set (I → F)) δ u v)
  have witness (z : F) (hz : z ∈ Z) :
      ∃ f ∈ C, 5 ≤ (hits u v z f).card ∧ ¬ Fits D v (hits u v z f) := by
    obtain ⟨T,ht,⟨f,hf,ef⟩,bad⟩ := (mem_filter.mp hz).2
    have sub : T ⊆ hits u v z f := fun i hi => mem_filter.mpr ⟨mem_univ _,ef i hi⟩
    refine ⟨f,hf,(hδ T ht).trans (card_le_card sub),?_⟩
    rintro ⟨b,hb,eb⟩
    apply bad
    refine ⟨f-z • b,C.sub_mem hf (C.smul_mem z hb),b,hb,fun i hi => ⟨?_,eb i (sub hi)⟩⟩
    change f i-z*b i=u i
    rw [ef i hi,eb i (sub hi)]
    ring
  choose! f hf hs hb using witness
  exact family_bound D u v hn Z f (fun z hz => ⟨hf z hz,hs z hz,hb z hz⟩)


#print axioms five_density
#print axioms family_bound
#print axioms mca_count_le
end ProximityGap.AffineFiveHitBound
