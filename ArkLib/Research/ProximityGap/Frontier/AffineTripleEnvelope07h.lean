/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineGeometricMcaBound

/-! # A verified lower envelope for nonjoint triples

A dense four-core family excludes all larger cores by packing pairs outside
one such core. The remaining joint triples are charged to disjoint core pairs.
This supplies an actual geometric lower envelope, not a numerical premise.
-/
set_option autoImplicit false
namespace ProximityGap.AffineTripleEnvelope07h
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffineCoreFlagBounds AffinePlaneSurplus
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- Subsets of size at least two belong to at most one full core. -/
theorem core_subsets_disjoint (D : I ↪ F) (u v : I → F)
    (L : Finset (Finset I)) (hc : ∀ K ∈ L, IsCore D u v K)
    (k : ℕ) (hk : 2 ≤ k) (f : Finset I → Finset I) (sub : ∀ K ∈ L, f K ⊆ K) :
    (↑L : Set (Finset I)).PairwiseDisjoint (fun K => (f K).powersetCard k) := by
  intro K hK H hH ne
  apply disjoint_left.mpr
  intro A ha hb
  apply ne
  apply core_eq D u v (hc K hK) (hc H hH)
  have hh := card_le_card (subset_inter
    ((mem_powersetCard.mp ha).1.trans (sub K hK))
    ((mem_powersetCard.mp hb).1.trans (sub H hH)))
  rw [(mem_powersetCard.mp ha).2] at hh
  omega

/-- Every four-core distinct from H uses at least three pairs off H. -/
theorem outside_pair_capacity (D : I ↪ F) (u v : I → F)
    (S H : Finset I) (hH : IsCore D u v H) (hHS : H ⊆ S)
    (L : Finset (Finset I)) (hc : ∀ K ∈ L, IsCore D u v K)
    (sz : ∀ K ∈ L, K.card=4) (inside : ∀ K ∈ L, K ⊆ S)
    (ne : ∀ K ∈ L, K ≠ H) : 3*L.card ≤ (S.card-H.card).choose 2 := by
  classical
  have dis := core_subsets_disjoint D u v L hc 2 (by decide) (fun K => K \ H)
    (fun _ _ => sdiff_subset)
  have sub : L.biUnion (fun K => (K \ H).powersetCard 2) ⊆ (S \ H).powersetCard 2 := by
    intro A ha
    obtain ⟨K,hk,ha⟩ := mem_biUnion.mp ha
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp ha).1.trans
      (fun i hi => mem_sdiff.mpr ⟨inside K hk (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩),(mem_powersetCard.mp ha).2⟩
  have cap := card_le_card sub
  rw [card_biUnion dis,card_powersetCard,card_sdiff_of_subset hHS] at cap
  have low (K : Finset I) (hk : K ∈ L) : 3 ≤ ((K \ H).powersetCard 2).card := by
    have inter : (K ∩ H).card ≤ 1 := by
      by_contra! bad
      exact ne K hk (core_eq D u v (hc K hk) hH (by omega))
    have co := card_sdiff_add_card_inter K H
    rw [sz K hk] at co
    rw [card_powersetCard]
    exact Nat.choose_le_choose 2 (show 3 ≤ (K \ H).card by omega)
  have hh := sum_le_sum low
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at hh
  omega

open Classical in
/-- All full cores of size at least two contained in S. -/
noncomputable def fullCores (D : I ↪ F) (u v : I → F) (S : Finset I) : Finset (Finset I) :=
  S.powerset.filter fun K => IsCore D u v K ∧ 2 ≤ K.card

/-- Full cores partition all joint triples of a nonjoint full plane. -/
theorem joint_triple_partition (D : I ↪ F) (u v : I → F)
    (S : Finset I) (hs : IsPlane D u v S) :
    (∑ K ∈ fullCores D u v S, K.card.choose 3) + (triples D u v S).card = S.card.choose 3 := by
  classical
  let L := fullCores D u v S
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hk => (mem_filter.mp hk).2.1
  have dis := core_subsets_disjoint D u v L hc 3 (by decide) id (fun _ _ => Subset.refl _)
  simp only [id_eq] at dis
  have eq : L.biUnion (fun K => K.powersetCard 3) =
      (S.powersetCard 3).filter (Joint D u v) := by
    ext T
    constructor
    · intro ht
      obtain ⟨K,hk,ht⟩ := mem_biUnion.mp ht
      have sub := (mem_powersetCard.mp ht).1
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans (mem_powerset.mp (mem_filter.mp hk).1),
        (mem_powersetCard.mp ht).2⟩,joint_mono D u v (joint_core D u v (hc K hk)) sub⟩
    · intro ht
      obtain ⟨hT,hj⟩ := mem_filter.mp ht
      obtain ⟨K,hk,sub⟩ := (joint_iff_core D u v T).mp hj
      have cc := card_le_card sub
      rw [(mem_powersetCard.mp hT).2] at cc
      have ks : K ⊆ S := by
        apply core_subset_plane D u v hk hs
        have hh := card_le_card (subset_inter sub (mem_powersetCard.mp hT).1)
        rw [(mem_powersetCard.mp hT).2] at hh
        omega
      exact mem_biUnion.mpr ⟨K,mem_filter.mpr ⟨mem_powerset.mpr ks,hk,by omega⟩,
        mem_powersetCard.mpr ⟨sub,(mem_powersetCard.mp hT).2⟩⟩
  have part := card_filter_add_card_filter_not (s := S.powersetCard 3) (p := Joint D u v)
  rw [← eq,card_biUnion dis,card_powersetCard] at part
  simpa only [card_powersetCard,L,triples] using part

/-- The same cores spend disjoint pairs, without assuming that every pair is covered. -/
theorem full_pair_resource (D : I ↪ F) (u v : I → F) (S : Finset I) :
    (∑ K ∈ fullCores D u v S, K.card.choose 2) ≤ S.card.choose 2 := by
  classical
  let L := fullCores D u v S
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hk => (mem_filter.mp hk).2.1
  have dis := core_subsets_disjoint D u v L hc 2 (by decide) id (fun _ _ => Subset.refl _)
  simp only [id_eq] at dis
  have sub : L.biUnion (fun K => K.powersetCard 2) ⊆ S.powersetCard 2 := by
    intro T ht
    obtain ⟨K,hk,ht⟩ := mem_biUnion.mp ht
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans (mem_powerset.mp (mem_filter.mp hk).1),
      (mem_powersetCard.mp ht).2⟩
  have hh := card_le_card sub
  rw [card_biUnion dis,card_powersetCard] at hh
  simpa only [card_powersetCard] using hh

/-- A full plane with no core larger than four has the pair/triple lower envelope. -/
theorem small_core_triples (D : I ↪ F) (u v : I → F)
    (S : Finset I) (hs : IsPlane D u v S)
    (small : ∀ K, IsCore D u v K → K ⊆ S → K.card ≤ 4) :
    3*S.card.choose 3 ≤ 3*(triples D u v S).card+S.card.choose 2+
      6*(localCores (cores D u v 4) S).card := by
  classical
  let L := fullCores D u v S
  have row (K : Finset I) (hk : K ∈ L) :
      3*K.card.choose 3 ≤ K.card.choose 2+6*(if K.card=4 then 1 else 0) := by
    have le := small K (mem_filter.mp hk).2.1 (mem_powerset.mp (mem_filter.mp hk).1)
    have lo := (mem_filter.mp hk).2.2
    interval_cases h : K.card <;> decide
  have rows := sum_le_sum row
  simp only [sum_add_distrib,← mul_sum,sum_boole] at rows
  have eq : L.filter (fun K => K.card=4) = localCores (cores D u v 4) S := by
    ext K
    simp only [L,fullCores,localCores,cores,mem_filter,mem_powerset,mem_powersetCard,
      subset_univ,true_and]
    constructor
    · rintro ⟨⟨sub,hc,_⟩,sz⟩
      exact ⟨⟨sz,hc⟩,sub⟩
    · rintro ⟨⟨sz,hc⟩,sub⟩
      exact ⟨⟨sub,hc,by omega⟩,sz⟩
  rw [eq] at rows
  have joint := joint_triple_partition D u v S hs
  have pairs := full_pair_resource D u v S
  change _ ≤ _ at rows
  dsimp [L] at rows
  omega

/-- Enough four-cores force the verified envelope: a larger core would require
more off-core pairs than exist. -/
theorem dense_four_core_envelope (D : I ↪ F) (u v : I → F)
    (S : Finset I) (hs : IsPlane D u v S)
    (dense : (S.card-5).choose 2 < 3*(localCores (cores D u v 4) S).card) :
    3*S.card.choose 3 ≤ 3*(triples D u v S).card+S.card.choose 2+
      6*(localCores (cores D u v 4) S).card := by
  classical
  apply small_core_triples D u v S hs
  intro H hH hHS
  by_contra! big
  let L := localCores (cores D u v 4) S
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hk => (mem_filter.mp (mem_filter.mp hk).1).2
  have sz : ∀ K ∈ L, K.card=4 := fun K hk =>
    (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hk).1).1).2
  have cap := outside_pair_capacity D u v S H hH hHS L hc sz
    (fun K hk => (mem_filter.mp hk).2) (fun K hk eq => by have hh := sz K hk; rw [eq] at hh; omega)
  dsimp [L] at cap
  have le := Nat.choose_le_choose 2 (show S.card-H.card ≤ S.card-5 by omega)
  omega

#print axioms outside_pair_capacity
#print axioms joint_triple_partition
#print axioms dense_four_core_envelope
end ProximityGap.AffineTripleEnvelope07h
