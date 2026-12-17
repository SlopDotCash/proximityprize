/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineGeometricMcaBound
import ArkLib.Research.ProximityGap.Frontier.AffineFourCoreRank

/-! # Exterior-site pencils and repeated incidences for actual received rows

These are geometric transfer theorems, with no numerical local-price premise.
All full planes, including the vertical chart, participate in the accounting.
-/
set_option autoImplicit false
namespace ProximityGap.AffinePencilTransfer07h
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneCoreExclusion AffineCoreFlagBounds
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- Repeated incidences of a finite core family at received sites. -/
def excess (L : Finset (Finset I)) : ℕ := ∑ i, (degree L i-1)

/-- The exact support correction to the incidence sum. -/
theorem excess_identity (L : Finset (Finset I)) (r : ℕ)
    (sz : ∀ K ∈ L, K.card=r) :
    excess L + (L.biUnion id).card = r*L.card := by
  classical
  have positive (i : I) : i ∈ L.biUnion id ↔ 0 < degree L i := by
    simp only [mem_biUnion, id_eq, degree, card_pos, Finset.Nonempty, mem_filter]
  have point (i : I) : degree L i-1+(if i ∈ L.biUnion id then 1 else 0)=degree L i := by
    by_cases hi : i ∈ L.biUnion id
    · simp only [hi,ite_true]
      have := (positive i).mp hi
      omega
    · simp only [hi,ite_false,add_zero]
      have : degree L i=0 := by have := mt (positive i).mpr hi; omega
      omega
  have hh := congrArg (fun f : I → ℕ => ∑ i, f i) (funext point)
  simp only [sum_add_distrib] at hh
  simpa only [excess, sum_boole,filter_mem_eq_inter,univ_inter,degree_sum L sz,Nat.cast_id] using hh

/-- Exterior sites of different planes through one full core are disjoint. -/
theorem pencil_capacity (D : I ↪ F) (u v : I → F) {K : Finset I}
    (hk : IsCore D u v K) (ck : 2 ≤ K.card) (t : ℕ) :
    (∑ S ∈ (planes D u v t).filter (K ⊆ ·), (S.card-K.card)) ≤
      Fintype.card I-K.card := by
  classical
  let P := (planes D u v t).filter (K ⊆ ·)
  have dis : (↑P : Set (Finset I)).PairwiseDisjoint (fun S => S \ K) := by
    intro S hs T ht ne
    apply disjoint_left.mpr
    intro i hi hj
    exact ne (exterior_plane_pin D u v hk ck
      (mem_filter.mp (mem_filter.mp hs).1).2.1
      (mem_filter.mp (mem_filter.mp ht).1).2.1
      (mem_filter.mp hs).2 (mem_filter.mp ht).2
      (mem_sdiff.mp hi).2 (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1)
  have sub : P.biUnion (fun S => S \ K) ⊆ univ \ K := by
    intro i hi
    obtain ⟨S,_,hi⟩ := mem_biUnion.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
  have hh := card_le_card sub
  rw [card_biUnion dis,card_sdiff_of_subset (subset_univ _),card_univ] at hh
  have eq (S : Finset I) (hs : S ∈ P) : (S \ K).card=S.card-K.card :=
    card_sdiff_of_subset (mem_filter.mp hs).2
  rwa [sum_congr rfl eq] at hh

/-- Summing all core pencils charges each local core by the plane's exterior sites. -/
theorem total_pencil_capacity (D : I ↪ F) (u v : I → F)
    (L : Finset (Finset I)) (r t : ℕ) (hr : 2 ≤ r)
    (hc : ∀ K ∈ L, IsCore D u v K) (sz : ∀ K ∈ L, K.card=r) :
    (∑ S ∈ planes D u v t, (localCores L S).card*(S.card-r)) ≤
      (Fintype.card I-r)*L.card := by
  classical
  have each (K : Finset I) (hk : K ∈ L) :
      (∑ S ∈ (planes D u v t).filter (K ⊆ ·), (S.card-r)) ≤ Fintype.card I-r := by
    simpa only [sz K hk] using
      pencil_capacity D u v (hc K hk) (by rw [sz K hk]; exact hr) t
  have hh := sum_le_sum each
  have eq : (∑ K ∈ L, ∑ S ∈ (planes D u v t).filter (K ⊆ ·), (S.card-r)) =
      ∑ S ∈ planes D u v t, (localCores L S).card*(S.card-r) := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    rw [← sum_filter]
    simp only [localCores,sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [eq,sum_const,nsmul_eq_mul,Nat.cast_id] at hh
  simpa only [Nat.mul_comm] using hh

/-- Anchoring one core at each covered site transfers every repeated incidence
into a plane. This is the missing coverage inequality on actual received rows. -/
theorem excess_cover (D : I ↪ F) (u v : I → F)
    (L : Finset (Finset I)) (r t : ℕ) (hr : 3 ≤ r) (ht : t ≤ 2*r-1)
    (hc : ∀ K ∈ L, IsCore D u v K) (sz : ∀ K ∈ L, K.card=r) :
    r*L.card ≤ Fintype.card I + ∑ S ∈ planes D u v t, excess (localCores L S) := by
  classical
  have each (i : I) : degree L i ≤
      1 + ∑ S ∈ planes D u v t, (degree (localCores L S) i-1) := by
    apply AffineFourCoreRank.pencil_cover (L.filter fun K => i ∈ K)
      (planes D u v t) (fun S => (localCores L S).filter fun K => i ∈ K)
    intro K hk H hh ne
    have ck := hc K (mem_filter.mp hk).1
    have ch := hc H (mem_filter.mp hh).1
    have meet : (K ∩ H).Nonempty := ⟨i,mem_inter.mpr ⟨(mem_filter.mp hk).2,(mem_filter.mp hh).2⟩⟩
    obtain ⟨S,hs,sub⟩ := core_pair_plane D u v ck ch
      (by rw [sz K (mem_filter.mp hk).1]; omega)
      (by rw [sz H (mem_filter.mp hh).1]; omega) ne.symm meet
    have big : t ≤ S.card := by
      have ci : (K ∩ H).card=1 := by
        rw [intersection_singleton D u v ck ch ne.symm meet.choose_spec]
        simp
      have cu := card_union_add_card_inter K H
      rw [sz K (mem_filter.mp hk).1,sz H (mem_filter.mp hh).1,ci] at cu
      have le := card_le_card sub
      omega
    refine ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hs,big⟩,?_,?_⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hk).1,subset_union_left.trans sub⟩,
        (mem_filter.mp hk).2⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hh).1,subset_union_right.trans sub⟩,
        (mem_filter.mp hh).2⟩
  have hh := sum_le_sum (s := (univ : Finset I)) (fun i _ => each i)
  rw [degree_sum L sz,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.mul_one,
    sum_comm] at hh
  exact hh

/-- Integer degree tangents restricted to the actual union of the cores. -/
theorem union_tangent (D : I ↪ F) (u v : I → F) (L : Finset (Finset I))
    (a r : ℕ) (hc : ∀ K ∈ L, IsCore D u v K) (sz : ∀ K ∈ L, K.card=r) :
    2*a*r*L.card ≤ (edges L).card+(L.biUnion id).card*(a*(a+1)) := by
  classical
  let W := L.biUnion id
  have zero (i : I) (hi : i ∉ W) : degree L i=0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro K hk ik
    exact hi (mem_biUnion.mpr ⟨K,hk,ik⟩)
  have deg : ∑ i ∈ W, degree L i=r*L.card := by
    rw [← degree_sum L sz]
    exact sum_subset (subset_univ _) (fun i _ hi => zero i hi)
  have ed : ∑ i ∈ W, degree L i*(degree L i-1)=(edges L).card := by
    rw [edges_card,neighbor_sum D u v L hc]
    exact sum_subset (subset_univ _) (fun i _ hi => by simp only [zero i hi,zero_mul])
  have hh := sum_le_sum (s := W) (fun i _ => AffinePlaneSurplus.degree_cost a (degree L i))
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,deg,ed] at hh
  simpa only [Nat.mul_assoc] using hh

#print axioms union_tangent

#print axioms excess_identity
#print axioms total_pencil_capacity
#print axioms excess_cover
end ProximityGap.AffinePencilTransfer07h
