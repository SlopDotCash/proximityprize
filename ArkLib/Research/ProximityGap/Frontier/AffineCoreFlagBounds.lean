/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffinePlaneSurplus

/-! # Pair flags and local degree bounds for actual full affine cores -/
set_option autoImplicit false
namespace ProximityGap.AffineCoreFlagBounds
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- A pair on a full core and one site off that core form a nonjoint triple. -/
theorem pair_off_bad (D : I ↪ F) (u v : I → F) {K : Finset I}
    (hk : IsCore D u v K) {p q x : I} (hp : p ∈ K) (hq : q ∈ K)
    (ne : p ≠ q) (off : x ∉ K) : ¬Joint D u v {p,q,x} := by
  intro joint
  obtain ⟨M,hm,sub⟩ := (joint_iff_core D u v _).mp joint
  have km : K=M := by
    apply core_eq D u v hk hm
    have ss : {p,q} ⊆ K ∩ M := by
      refine insert_subset (mem_inter.mpr ⟨hp,sub (by simp)⟩) ?_
      exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hq,sub (by simp)⟩)
    simpa [ne] using card_le_card ss
  exact off (km.symm ▸ sub (by simp))

/-- Each ordered pair on an r-core and exterior site is a distinct flag of a
nonjoint triple; each triple has six possible ordered pair flags. -/
theorem pair_flags (D : I ↪ F) (u v : I → F) (S : Finset I)
    (L : Finset (Finset I)) (r : ℕ)
    (hc : ∀ K ∈ L, IsCore D u v K) (sz : ∀ K ∈ L, K.card=r)
    (inside : ∀ K ∈ L, K ⊆ S) :
    r*(r-1)*(S.card-r)*L.card ≤ 6*(triples D u v S).card := by
  classical
  let src := L.sigma fun K => K.offDiag.product (S \ K)
  let dst := (triples D u v S).sigma fun T => T.offDiag
  let out (x : (K : Finset I) × ((I × I) × I)) : (T : Finset I) × (I × I) :=
    ⟨{x.2.1.1,x.2.1.2,x.2.2},x.2.1⟩
  have data (x : (K : Finset I) × ((I × I) × I)) (hx : x ∈ src) :
      x.1 ∈ L ∧ x.2.1.1 ∈ x.1 ∧ x.2.1.2 ∈ x.1 ∧ x.2.1.1 ≠ x.2.1.2 ∧
      x.2.2 ∈ S ∧ x.2.2 ∉ x.1 := by
    obtain ⟨hk,hm⟩ := mem_sigma.mp hx
    obtain ⟨hp,ho⟩ := mem_product.mp hm
    exact ⟨hk,(mem_offDiag.mp hp).1,(mem_offDiag.mp hp).2.1,
      (mem_offDiag.mp hp).2.2,(mem_sdiff.mp ho).1,(mem_sdiff.mp ho).2⟩
  have distinct (x : (K : Finset I) × ((I × I) × I)) (hx : x ∈ src) :
      x.2.1.1 ≠ x.2.2 ∧ x.2.1.2 ≠ x.2.2 := by
    obtain ⟨_,hp,hq,_,_,off⟩ := data x hx
    exact ⟨fun eq => off (eq ▸ hp),fun eq => off (eq ▸ hq)⟩
  have memout (x : (K : Finset I) × ((I × I) × I)) (hx : x ∈ src) : out x ∈ dst := by
    obtain ⟨hk,hp,hq,ne,hs,off⟩ := data x hx
    have ds := distinct x hx
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,
      pair_off_bad D u v (hc _ hk) hp hq ne off⟩,?_⟩
    · exact insert_subset (inside _ hk hp) (insert_subset (inside _ hk hq) (singleton_subset_iff.mpr hs))
    · simp [out,ne,ds.1,ds.2]
    · exact mem_offDiag.mpr ⟨by simp [out],by simp [out],ne⟩
  have inj : Set.InjOn out (↑src : Set ((K : Finset I) × ((I × I) × I))) := by
    intro x hx y hy eq
    have pair : x.2.1=y.2.1 := congrArg (fun z => z.2) eq
    have pp : x.2.1.1=y.2.1.1 := congrArg Prod.fst pair
    have qq : x.2.1.2=y.2.1.2 := congrArg Prod.snd pair
    have tt : ({x.2.1.1,x.2.1.2,x.2.2} : Finset I)={y.2.1.1,y.2.1.2,y.2.2} :=
      congrArg Sigma.fst eq
    have oo : x.2.2=y.2.2 := by
      have mem : x.2.2 ∈ ({y.2.1.1,y.2.1.2,y.2.2} : Finset I) := tt ▸ (by simp)
      have ds := distinct x hx
      simpa only [mem_insert,mem_singleton,← pp,← qq,Ne.symm ds.1,Ne.symm ds.2,false_or] using mem
    obtain ⟨xk,xp,xq,xne,_,_⟩ := data x hx
    obtain ⟨yk,yp,yq,_,_,_⟩ := data y hy
    have ke : x.1=y.1 := by
      apply core_eq D u v (hc _ xk) (hc _ yk)
      have sub : {x.2.1.1,x.2.1.2} ⊆ x.1 ∩ y.1 := by
        apply insert_subset (mem_inter.mpr ⟨xp,by simpa only [pp] using yp⟩)
        exact singleton_subset_iff.mpr (mem_inter.mpr ⟨xq,by simpa only [qq] using yq⟩)
      simpa [xne] using card_le_card sub
    exact Sigma.ext ke (heq_of_eq (Prod.ext pair oo))
  have cap := card_le_card_of_injOn out memout inj
  have sc : src.card=r*(r-1)*(S.card-r)*L.card := by
    rw [card_sigma]
    have each (K : Finset I) (hk : K ∈ L) :
        (K.offDiag.product (S \ K)).card=r*(r-1)*(S.card-r) := by
      rw [product_eq_sprod,card_product,offDiag_card,card_sdiff_of_subset (inside K hk),sz K hk]
      simp only [Nat.mul_sub_left_distrib,Nat.mul_one]
    rw [sum_congr rfl each]
    simp [Nat.mul_comm]
  have dc : dst.card=6*(triples D u v S).card := by
    rw [card_sigma]
    have each (T : Finset I) (ht : T ∈ triples D u v S) : T.offDiag.card=6 := by
      rw [offDiag_card,(mem_powersetCard.mp (mem_filter.mp ht).1).2]
    rw [sum_congr rfl each]
    simp [Nat.mul_comm]
  rwa [sc,dc] at cap

/-- Cores through a site use disjoint remaining sites. -/
theorem site_degree (D : I ↪ F) (u v : I → F) (S : Finset I)
    (L : Finset (Finset I)) (r : ℕ)
    (hc : ∀ K ∈ L, IsCore D u v K) (sz : ∀ K ∈ L, K.card=r)
    (inside : ∀ K ∈ L, K ⊆ S) (i : I) :
    (r-1)*degree L i ≤ S.card-1 := by
  classical
  let A := L.filter fun K => i ∈ K
  have dis : (↑A : Set (Finset I)).PairwiseDisjoint (fun K => K.erase i) := by
    intro K hk H hh ne
    apply disjoint_left.mpr
    intro j hj hj'
    apply ne
    apply core_eq D u v (hc K (mem_filter.mp hk).1) (hc H (mem_filter.mp hh).1)
    have sub : {i,j} ⊆ K ∩ H := by
      apply insert_subset (mem_inter.mpr ⟨(mem_filter.mp hk).2,(mem_filter.mp hh).2⟩)
      exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hj).2,(mem_erase.mp hj').2⟩)
    simpa [(mem_erase.mp hj).1.symm] using card_le_card sub
  have sub : A.biUnion (fun K => K.erase i) ⊆ S.erase i := by
    intro j hj
    obtain ⟨K,hk,hj⟩ := mem_biUnion.mp hj
    exact mem_erase.mpr ⟨(mem_erase.mp hj).1,inside K (mem_filter.mp hk).1 (mem_erase.mp hj).2⟩
  by_cases ii : i ∈ S
  · have cap := card_le_card sub
    rw [card_biUnion dis,card_erase_of_mem ii] at cap
    have each (K : Finset I) (hk : K ∈ A) : (K.erase i).card=r-1 := by
      rw [card_erase_of_mem (mem_filter.mp hk).2,sz K (mem_filter.mp hk).1]
    rw [sum_congr rfl each,sum_const,nsmul_eq_mul] at cap
    change _ ≤ S.card-1 at cap
    dsimp [degree]
    nlinarith
  · have zero : degree L i=0 := by
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      exact fun K hk hi => ii (inside K hk hi)
    rw [zero,mul_zero]
    exact Nat.zero_le _

/-- Local degrees give both the core population and the ordered-edge cap. -/
theorem population_bounds (D : I ↪ F) (u v : I → F) (S : Finset I)
    (L : Finset (Finset I)) (r : ℕ) (hr : 2 ≤ r)
    (hc : ∀ K ∈ L, IsCore D u v K) (sz : ∀ K ∈ L, K.card=r)
    (inside : ∀ K ∈ L, K ⊆ S) :
    r*L.card ≤ S.card*((S.card-1)/(r-1)) ∧
    (edges L).card ≤ r*L.card*((S.card-1)/(r-1)-1) ∧
    (edges L).card ≤ L.card*(L.card-1) := by
  classical
  let m := (S.card-1)/(r-1)
  have bound (i : I) : degree L i ≤ m := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < r-1)).mpr
    simpa [Nat.mul_comm] using site_degree D u v S L r hc sz inside i
  have zero (i : I) (hi : i ∉ S) : degree L i=0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    exact fun K hk ik => hi (inside K hk ik)
  have sumdegree : ∑ i ∈ S, degree L i=r*L.card := by
    rw [← degree_sum L sz]
    exact sum_subset (subset_univ _) (fun i _ hi => zero i hi)
  have pop := sum_le_sum (s := S) (fun i _ => bound i)
  rw [sumdegree,sum_const,nsmul_eq_mul] at pop
  refine ⟨pop,?_,?_⟩
  · have cost (i : I) : degree L i*(degree L i-1) ≤ degree L i*(m-1) :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (bound i) 1)
    have total := sum_le_sum (s := (univ : Finset I)) (fun i _ => cost i)
    rw [← neighbor_sum D u v L hc,← edges_card,← sum_mul,degree_sum L sz] at total
    exact total
  · have sub : edges L ⊆ L.offDiag := by
      intro e he
      exact mem_offDiag.mpr ⟨(mem_product.mp (mem_filter.mp he).1).1,
        (mem_product.mp (mem_filter.mp he).1).2,(mem_filter.mp he).2.1⟩
    have h := card_le_card sub
    rw [offDiag_card] at h
    simpa only [Nat.mul_sub_left_distrib,Nat.mul_one] using h

#print axioms pair_flags
#print axioms population_bounds
end ProximityGap.AffineCoreFlagBounds
