/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SixteenAffineMixedKernel
import ArkLib.Research.ProximityGap.Frontier.SmallGraphLines
/-! # Full four-core pencils force a short-line triple resource -/
set_option autoImplicit false
namespace ProximityGap.AffinePencilSparseKernel
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffineCoreFlagBounds AffinePlaneCoreExclusion
  AffinePencilGeometryKernel
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- A full core of size at least five leaves three outside pairs on every
full four-core. These pair sets are disjoint. -/
theorem outside_pairs (D : I ↪ F) (u v : I → F) (S : Finset I)
    (L : Finset (Finset I)) (hc : ∀ H ∈ L, IsCore D u v H)
    (sz : ∀ H ∈ L, H.card=4) (inside : ∀ H ∈ L, H ⊆ S)
    (K : Finset I) (hk : IsCore D u v K) (big : 5 ≤ K.card) (ks : K ⊆ S) :
    3*L.card ≤ (S.card-5).choose 2 := by
  classical
  have dis : (↑L : Set (Finset I)).PairwiseDisjoint (fun H => (H \ K).powersetCard 2) := by
    intro H hh J hj ne
    apply disjoint_left.mpr
    intro T ht ht'
    apply ne
    apply core_eq D u v (hc H hh) (hc J hj)
    have h := card_le_card (subset_inter
      ((mem_powersetCard.mp ht).1.trans sdiff_subset)
      ((mem_powersetCard.mp ht').1.trans sdiff_subset))
    rwa [(mem_powersetCard.mp ht).2] at h
  have sub : L.biUnion (fun H => (H \ K).powersetCard 2) ⊆ (S \ K).powersetCard 2 := by
    intro T ht
    obtain ⟨H,hh,ht⟩ := mem_biUnion.mp ht
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans
      (by intro i hi; exact mem_sdiff.mpr ⟨inside H hh (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩),(mem_powersetCard.mp ht).2⟩
  have each (H : Finset I) (hh : H ∈ L) : 3 ≤ ((H \ K).powersetCard 2).card := by
    have cap : (H ∩ K).card ≤ 1 := by
      by_contra! no
      have eq := core_eq D u v (hc H hh) hk (by omega)
      have h := sz H hh
      rw [eq] at h
      omega
    have part := card_sdiff_add_card_inter H K
    rw [sz H hh] at part
    rw [card_powersetCard]
    exact (by decide : 3 ≤ Nat.choose 3 2).trans
      (Nat.choose_le_choose 2 (by omega : 3 ≤ (H \ K).card))
  have bound := card_le_card sub
  rw [card_biUnion dis,card_powersetCard,card_sdiff_of_subset ks] at bound
  have lower := sum_le_sum each
  simp only [sum_const,nsmul_eq_mul] at lower
  have size : S.card-K.card ≤ S.card-5 := Nat.sub_le_sub_left big _
  have lower' : 3*L.card ≤ (S.card-K.card).choose 2 := by
    simpa [Nat.mul_comm] using lower.trans bound
  exact lower'.trans (Nat.choose_le_choose 2 size)

theorem short_triple_resource (D : I ↪ F) (u v : I → F) {S : Finset I}
    (hs : IsPlane D u v S)
    (short : ∀ K : Finset I, IsCore D u v K → K ⊆ S → K.card ≤ 4) :
    S.card.choose 3 ≤ (triples D u v S).card+(localCores (cores D u v 3) S).card+
      4*(localCores (cores D u v 4) S).card := by
  classical
  let A := localCores (cores D u v 3) S
  let B := localCores (cores D u v 4) S
  let J := (S.powersetCard 3).filter (Joint D u v)
  have sub : J ⊆ A ∪ B.biUnion (fun K => K.powersetCard 3) := by
    intro T ht
    obtain ⟨ts,ct⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
    obtain ⟨K,hk,tk⟩ := (joint_iff_core D u v T).mp (mem_filter.mp ht).2
    have ks : K ⊆ S := core_subset_plane D u v hk hs (by
      have h := card_le_card (subset_inter tk ts)
      rw [ct] at h
      omega)
    have low := card_le_card tk
    rw [ct] at low
    have high : K.card ≤ 4 := short K hk ks
    by_cases three : K.card=3
    · have eq : T=K := eq_of_subset_of_card_le tk (by omega)
      apply mem_union_left
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ct⟩,eq.symm ▸ hk⟩,ts⟩
    · have four : K.card=4 := by omega
      apply mem_union_right
      exact mem_biUnion.mpr ⟨K,mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,four⟩,hk⟩,ks⟩,mem_powersetCard.mpr ⟨tk,ct⟩⟩
  have each (K : Finset I) (hk : K ∈ B) : (K.powersetCard 3).card=4 := by
    rw [card_powersetCard,(mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hk).1).1).2]
    decide
  have cap := (card_le_card sub).trans (card_union_le _ _)
  have ub := card_biUnion_le (s := B) (t := fun K => K.powersetCard 3)
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul] at ub
  norm_cast at ub
  have part := card_filter_add_card_filter_not (s := S.powersetCard 3) (p := Joint D u v)
  rw [card_powersetCard] at part
  change J.card+(triples D u v S).card=S.card.choose 3 at part
  change S.card.choose 3 ≤ (triples D u v S).card+A.card+4*B.card
  omega


/-- Enough four-cores exclude every longer full core, hence account for
all joint triples using just the three- and four-core populations. -/
theorem dense_four_triples (D : I ↪ F) (u v : I → F) {S : Finset I}
    (hs : IsPlane D u v S)
    (dense : (S.card-5).choose 2 < 3*(localCores (cores D u v 4) S).card) :
    3*S.card.choose 3 ≤ 3*(triples D u v S).card+S.card.choose 2+
      6*(localCores (cores D u v 4) S).card := by
  classical
  let A := localCores (cores D u v 3) S
  let B := localCores (cores D u v 4) S
  have ac : ∀ K ∈ A, IsCore D u v K := fun K hk => (mem_filter.mp (mem_filter.mp hk).1).2
  have bc : ∀ K ∈ B, IsCore D u v K := fun K hk => (mem_filter.mp (mem_filter.mp hk).1).2
  have asz : ∀ K ∈ A, K.card=3 := fun K hk =>
    (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hk).1).1).2
  have bsz : ∀ K ∈ B, K.card=4 := fun K hk =>
    (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hk).1).1).2
  have ai : ∀ K ∈ A, K ⊆ S := fun K hk => (mem_filter.mp hk).2
  have bi : ∀ K ∈ B, K ⊆ S := fun K hk => (mem_filter.mp hk).2
  have short : ∀ K : Finset I, IsCore D u v K → K ⊆ S → K.card ≤ 4 := by
    intro K hk ks
    by_contra! big
    have h := outside_pairs D u v S B bc bsz bi K hk big ks
    exact dense.not_ge h
  have triple := short_triple_resource D u v hs short
  have pair := SixteenAffineMixedKernel.mixed_pairs D u v S A B ac bc asz bsz ai bi
  dsimp only [A,B] at pair
  omega

#print axioms outside_pairs
#print axioms short_triple_resource
#print axioms dense_four_triples
end ProximityGap.AffinePencilSparseKernel
