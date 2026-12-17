/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineGeometricMcaBound

/-! # Exterior-site and repeated-incidence resources on actual received rows

All planes are complete nonjoint affine planes, including the vertical chart.
The anchored covering argument is the one in AffineFourCoreRank, instantiated
here on actual full cores. No incidence or geometric price is assumed.
-/
set_option autoImplicit false
namespace ProximityGap.AffinePencilGeometryKernel
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffineCoreFlagBounds AffinePlaneCoreExclusion
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

def covered (L : Finset (Finset I)) : Finset I := L.biUnion id

def excess (L : Finset (Finset I)) : ℕ := ∑ i : I, (degree L i-1)

/-- The four-line incidence total splits into covered sites and repeated incidences. -/
theorem excess_card (L : Finset (Finset I)) (sz : ∀ K ∈ L, K.card=4) :
    excess L+(covered L).card=4*L.card := by
  classical
  have member (i : I) : i ∈ covered L ↔ 0 < degree L i := by
    simp only [covered,mem_biUnion,id_eq,degree,card_pos,nonempty_def,mem_filter]
  have point (i : I) : degree L i-1+(if i ∈ covered L then 1 else 0)=degree L i := by
    by_cases h : i ∈ covered L
    · have hp := (member i).mp h
      simp only [h,ite_true]
      omega
    · have hz : degree L i=0 := by have := mt (member i).mpr h; omega
      simp [h,hz]
  have h := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => point i)
  rw [sum_add_distrib,degree_sum L sz] at h
  simpa [excess] using h

/-- Supporting lines for the degree cost summed only over covered sites. -/
theorem covered_tangent (D : I ↪ F) (u v : I → F) (L : Finset (Finset I)) (a : ℕ)
    (hc : ∀ K ∈ L, IsCore D u v K) (sz : ∀ K ∈ L, K.card=4) :
    8*a*L.card ≤ (edges L).card+a*(a+1)*(covered L).card := by
  classical
  have zero (i : I) (hi : i ∉ covered L) : degree L i=0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    exact fun K hk ik => hi (mem_biUnion.mpr ⟨K,hk,ik⟩)
  have total : ∑ i ∈ covered L, degree L i=4*L.card := by
    rw [← degree_sum L sz]
    exact sum_subset (subset_univ _) (fun i _ hi => zero i hi)
  have edge : ∑ i ∈ covered L, degree L i*(degree L i-1)=(edges L).card := by
    rw [edges_card,neighbor_sum D u v L hc]
    exact sum_subset (subset_univ _) (fun i _ hi => by rw [zero i hi]; simp)
  have h := sum_le_sum (s := covered L) (fun i _ => degree_cost a (degree L i))
  rw [sum_add_distrib,← mul_sum,total,edge,sum_const,nsmul_eq_mul] at h
  nlinarith

/-- Covered-point degrees give a sharper population bound than all sites. -/
theorem covered_population (D : I ↪ F) (u v : I → F) (S : Finset I)
    (L : Finset (Finset I))
    (hc : ∀ K ∈ L, IsCore D u v K) (sz : ∀ K ∈ L, K.card=4)
    (inside : ∀ K ∈ L, K ⊆ S) :
    (covered L).card ≤ S.card ∧ 4*L.card ≤ (covered L).card*((S.card-1)/3) := by
  classical
  have sub : covered L ⊆ S := by
    intro i hi
    obtain ⟨K,hk,hi⟩ := mem_biUnion.mp hi
    exact inside K hk hi
  have zero (i : I) (hi : i ∉ covered L) : degree L i=0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    exact fun K hk ik => hi (mem_biUnion.mpr ⟨K,hk,ik⟩)
  have total : ∑ i ∈ covered L, degree L i=4*L.card := by
    rw [← degree_sum L sz]
    exact sum_subset (subset_univ _) (fun i _ hi => zero i hi)
  have h := sum_le_sum (s := covered L) (fun i _ =>
    (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
      (show degree L i*3 ≤ S.card-1 by
        simpa [Nat.mul_comm] using site_degree D u v S L 4 hc sz inside i))
  rw [total,sum_const,nsmul_eq_mul] at h
  exact ⟨card_le_card sub,h⟩

/-- All exterior sites in the pencil of a fixed full core are disjoint. -/
theorem exterior_capacity (D : I ↪ F) (u v : I → F) (K : Finset I)
    (hk : IsCore D u v K) (ck : K.card=4) (t : ℕ) :
    ∑ S ∈ (planes D u v t).filter (fun S => K ⊆ S), (S.card-4) ≤ Fintype.card I-4 := by
  classical
  let P := (planes D u v t).filter fun S => K ⊆ S
  have dis : (↑P : Set (Finset I)).PairwiseDisjoint (fun S => S \ K) := by
    intro S hs T ht ne
    apply disjoint_left.mpr
    intro i hi hi'
    exact ne (exterior_plane_pin D u v hk (by omega)
      (mem_filter.mp (mem_filter.mp hs).1).2.1
      (mem_filter.mp (mem_filter.mp ht).1).2.1
      (mem_filter.mp hs).2 (mem_filter.mp ht).2
      (mem_sdiff.mp hi).2 (mem_sdiff.mp hi).1 (mem_sdiff.mp hi').1)
  have sub : P.biUnion (fun S => S \ K) ⊆ univ \ K := by
    intro i hi
    obtain ⟨S,_,hi⟩ := mem_biUnion.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
  have h := card_le_card sub
  rw [card_biUnion dis,card_sdiff_of_subset (subset_univ K),card_univ,ck] at h
  have each (S : Finset I) (hs : S ∈ P) : (S \ K).card=S.card-4 := by
    rw [card_sdiff_of_subset (mem_filter.mp hs).2,ck]
  rwa [sum_congr rfl each] at h

/-- Total pencil incidence counts each exterior site at most once per full core. -/
theorem pencil_capacity (D : I ↪ F) (u v : I → F) (L : Finset (Finset I)) (t : ℕ)
    (hc : ∀ K ∈ L, IsCore D u v K) (sz : ∀ K ∈ L, K.card=4) :
    ∑ S ∈ planes D u v t, (localCores L S).card*(S.card-4) ≤
      (Fintype.card I-4)*L.card := by
  classical
  have swap : (∑ S ∈ planes D u v t, (localCores L S).card*(S.card-4)) =
      ∑ K ∈ L, ∑ S ∈ (planes D u v t).filter (fun S => K ⊆ S), (S.card-4) := by
    simp only [localCores,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
    simp only [sum_filter]
  rw [swap]
  have h := sum_le_sum (s := L) (fun K hk => exterior_capacity D u v K (hc K hk) (sz K hk) t)
  simpa [Nat.mul_comm] using h

/-- The anchored covering inequality, with its hypotheses proved from full cores. -/
theorem star_cover (D : I ↪ F) (u v : I → F) (L : Finset (Finset I))
    (hc : ∀ K ∈ L, IsCore D u v K) (sz : ∀ K ∈ L, K.card=4) (i : I) :
    degree L i-1 ≤ ∑ S ∈ planes D u v 5, (degree (localCores L S) i-1) := by
  classical
  let A := L.filter fun K => i ∈ K
  by_cases pos : A.Nonempty
  · obtain ⟨K,hk⟩ := pos
    let f (S : Finset I) := if K ⊆ S then ((localCores L S).filter fun H => i ∈ H).erase K else ∅
    have sub : A.erase K ⊆ (planes D u v 5).biUnion f := by
      intro H hH
      obtain ⟨ne,hm⟩ := mem_erase.mp hH
      obtain ⟨S,hs,ss⟩ := core_pair_plane D u v (hc K (mem_filter.mp hk).1)
        (hc H (mem_filter.mp hm).1) (by rw [sz K (mem_filter.mp hk).1]; decide)
        (by rw [sz H (mem_filter.mp hm).1]; decide) ne.symm
        ⟨i,mem_inter.mpr ⟨(mem_filter.mp hk).2,(mem_filter.mp hm).2⟩⟩
      have ks : K ⊆ S := subset_union_left.trans ss
      have hs' : H ⊆ S := subset_union_right.trans ss
      have big : 5 ≤ S.card := by
        have cap := card_le_card ss
        have ci : (K ∩ H).card ≤ 1 := by
          by_contra! more
          exact ne.symm (core_eq D u v (hc K (mem_filter.mp hk).1)
            (hc H (mem_filter.mp hm).1) (by omega))
        have cu := card_union_add_card_inter K H
        rw [sz K (mem_filter.mp hk).1,sz H (mem_filter.mp hm).1] at cu
        omega
      refine mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hs,big⟩,?_⟩
      simp only [f,ks,ite_true,mem_erase,mem_filter,localCores]
      exact ⟨ne,⟨(mem_filter.mp hm).1,hs'⟩,(mem_filter.mp hm).2⟩
    have h := (card_le_card sub).trans card_biUnion_le
    rw [card_erase_of_mem hk] at h
    apply h.trans
    apply sum_le_sum
    intro S _
    by_cases ks : K ⊆ S
    · have km : K ∈ (localCores L S).filter fun H => i ∈ H :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hk).1,ks⟩,(mem_filter.mp hk).2⟩
      simp only [f,ks,ite_true,card_erase_of_mem km,degree,le_refl]
    · simp [f,ks]
  · have hz : degree L i=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
    simp [hz]

/-- Every repeated global four-core incidence is paid for by a full plane. -/
theorem global_cover (D : I ↪ F) (u v : I → F) (L : Finset (Finset I))
    (hc : ∀ K ∈ L, IsCore D u v K) (sz : ∀ K ∈ L, K.card=4) :
    excess L ≤ ∑ S ∈ planes D u v 5, excess (localCores L S) := by
  have h := sum_le_sum (s := (univ : Finset I)) (fun i _ => star_cover D u v L hc sz i)
  rw [sum_comm] at h
  exact h

#print axioms excess_card
#print axioms covered_tangent
#print axioms pencil_capacity
#print axioms global_cover
end ProximityGap.AffinePencilGeometryKernel
