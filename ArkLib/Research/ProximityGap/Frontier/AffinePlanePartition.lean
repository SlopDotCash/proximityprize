/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineCoreTriangleCharge

/-! # Partitioning actual core intersections among all full planes -/
set_option autoImplicit false
namespace ProximityGap.AffinePlanePartition
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

open Classical in
noncomputable def planes (D : I ↪ F) (u v : I → F) (t : ℕ) : Finset (Finset I) :=
  univ.powerset.filter fun S => IsPlane D u v S ∧ t ≤ S.card

def localCores (L : Finset (Finset I)) (S : Finset I) : Finset (Finset I) :=
  L.filter fun K => K ⊆ S

theorem local_edges (L : Finset (Finset I)) (S : Finset I) :
    edges (localCores L S) = (edges L).filter fun e => e.1 ∪ e.2 ⊆ S := by
  ext e
  simp only [edges,localCores,product_eq_sprod,mem_filter,mem_product,union_subset_iff]
  tauto

/-- Every intersection edge appears in exactly one full plane, selected or not. -/
theorem edge_partition (D : I ↪ F) (u v : I → F) (L : Finset (Finset I)) {r t : ℕ}
    (hr : 3 ≤ r) (ht : t ≤ 2*r-1)
    (cores : ∀ K ∈ L, IsCore D u v K) (sizes : ∀ K ∈ L, K.card=r) :
    (∑ S ∈ planes D u v t, (edges (localCores L S)).card) = (edges L).card := by
  classical
  have one (e : Finset I × Finset I) (he : e ∈ edges L) :
      ((planes D u v t).filter fun S => e.1 ∪ e.2 ⊆ S).card=1 := by
    have lk := (mem_product.mp (mem_filter.mp he).1).1
    have lh := (mem_product.mp (mem_filter.mp he).1).2
    have ne := (mem_filter.mp he).2.1
    have meet := (mem_filter.mp he).2.2
    obtain ⟨S,hs,sub⟩ := core_pair_plane D u v (cores _ lk) (cores _ lh)
      (by rw [sizes _ lk]; omega) (by rw [sizes _ lh]; omega) ne meet
    have big : t ≤ S.card := by
      obtain ⟨a,ha⟩ := meet
      have ci : (e.1 ∩ e.2).card=1 := by
        rw [intersection_singleton D u v (cores _ lk) (cores _ lh) ne ha]; simp
      have c := card_union_add_card_inter e.1 e.2
      rw [sizes _ lk,sizes _ lh,ci] at c
      have le := card_le_card sub
      omega
    have ps : S ∈ planes D u v t := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hs,big⟩
    apply card_eq_one.mpr
    refine ⟨S,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨ps,sub⟩,?_⟩⟩
    intro T hT
    apply plane_eq D u v (mem_filter.mp (mem_filter.mp hT).1).2.1 hs
      (mem_filter.mp hT).2 sub
    · have c := card_le_card (subset_union_left (s₁ := e.1) (s₂ := e.2))
      rw [sizes _ lk] at c
      omega
    · exact core_union_bad D u v (cores _ lk) (cores _ lh)
        (by rw [sizes _ lk]; omega) (by rw [sizes _ lh]; omega) ne
  simp_rw [local_edges,card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  rw [sum_congr rfl one]
  simp

/-- Nonjoint triples in distinct full planes are disjoint. -/
theorem plane_triples_disjoint (D : I ↪ F) (u v : I → F) (t : ℕ) :
    (↑(planes D u v t) : Set (Finset I)).PairwiseDisjoint (triples D u v) := by
  classical
  intro S hS T hT ne
  apply disjoint_left.mpr
  intro U hU hU'
  apply ne
  apply plane_eq D u v (mem_filter.mp hS).2.1 (mem_filter.mp hT).2.1
    (mem_powersetCard.mp (mem_filter.mp hU).1).1
    (mem_powersetCard.mp (mem_filter.mp hU').1).1
    (by rw [(mem_powersetCard.mp (mem_filter.mp hU).1).2]; decide)
    (mem_filter.mp hU).2

/-- Full r-site cores spend choose(r,3) triples before any plane is charged. -/
theorem triple_resource (D : I ↪ F) (u v : I → F) (L : Finset (Finset I)) {r t : ℕ}
    (cores : ∀ K ∈ L, IsCore D u v K) (sizes : ∀ K ∈ L, K.card=r) :
    (∑ S ∈ planes D u v t, (triples D u v S).card) + r.choose 3 * L.card ≤
      (Fintype.card I).choose 3 := by
  classical
  let used := L.biUnion fun K => K.powersetCard 3
  have ud : (↑L : Set (Finset I)).PairwiseDisjoint (fun K => K.powersetCard 3) := by
    intro K hk H hh ne
    apply disjoint_left.mpr
    intro T ht ht'
    apply ne
    apply core_eq D u v (cores K hk) (cores H hh)
    have hc := card_le_card (subset_inter (mem_powersetCard.mp ht).1 (mem_powersetCard.mp ht').1)
    rw [(mem_powersetCard.mp ht).2] at hc
    omega
  have uc : used.card = r.choose 3 * L.card := by
    rw [card_biUnion ud]
    have eq : ∀ K ∈ L, (K.powersetCard 3).card=r.choose 3 := by
      intro K hk
      rw [card_powersetCard,sizes K hk]
    rw [sum_congr rfl eq]
    simp [Nat.mul_comm]
  let all := (planes D u v t).biUnion (triples D u v)
  have dis : Disjoint used all := by
    apply disjoint_left.mpr
    intro T ht ht'
    obtain ⟨K,hk,hT⟩ := mem_biUnion.mp ht
    obtain ⟨S,_,hT'⟩ := mem_biUnion.mp ht'
    exact (mem_filter.mp hT').2
      (joint_mono D u v (joint_core D u v (cores K hk)) (mem_powersetCard.mp hT).1)
  have sub : used ∪ all ⊆ univ.powersetCard 3 := by
    intro T ht
    rcases mem_union.mp ht with h | h
    · obtain ⟨K,_,hk⟩ := mem_biUnion.mp h
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hk).2⟩
    · obtain ⟨S,_,hs⟩ := mem_biUnion.mp h
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp (mem_filter.mp hs).1).2⟩
  have h := card_le_card sub
  rw [card_union_of_disjoint dis,uc,card_biUnion (plane_triples_disjoint D u v t),
    card_powersetCard,card_univ] at h
  omega

#print axioms edge_partition
#print axioms triple_resource
end ProximityGap.AffinePlanePartition
