/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffinePencilGeometryKernel
/-! # A simultaneous three-core and four-core price at length sixteen

The row-level bound improves the written 80-plane estimate to 78, uniformly
in the field and the injective evaluation grid.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace ProximityGap.SixteenAffinePencilKernel
/-- The large-plane price at length sixteen. -/
theorem local_price (s l w N T H : ℕ) (hs : 6 ≤ s) (upper : s ≤ 16)
    (covered : w ≤ s) (incidence : H+w=4*l) (pop : 4*l ≤ w*((s-1)/3))
    (pairs : N ≤ l*(l-1)) (stars : N ≤ 4*l*((s-1)/3-1))
    (flags : 2*(s-4)*l ≤ T) (anchors : 3*N ≤ 2*T)
    (density : (s-1).choose 2 ≤ T)
    (tangents : ∀ a : ℕ, a ≤ 5 → 8*a*l ≤ N+a*(a+1)*w) :
    108+77*H ≤ 13*T+30*l*(s-4) := by
  have hl : l ≤ s*((s-1)/3)/4 := (Nat.le_div_iff_mul_le (by decide)).mpr
    (by simpa [Nat.mul_comm] using pop.trans (Nat.mul_le_mul_right _ covered))
  have t1 := tangents 1 (by decide)
  have t2 := tangents 2 (by decide)
  have t3 := tangents 3 (by decide)
  have t4 := tangents 4 (by decide)
  have t5 := tangents 5 (by decide)
  clear tangents
  interval_cases s <;> norm_num [Nat.choose] at pop stars flags density hl
  all_goals interval_cases l <;> norm_num at pairs stars flags incidence t1 t2 t3 t4 t5 <;> omega
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffineCoreFlagBounds AffinePlaneCoreExclusion
  AffinePencilGeometryKernel
open scoped NNReal
variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Field F] [DecidableEq F]

omit [Nonempty I] in
/-- Exterior pencil capacity for full three-site cores. -/
theorem three_pencil_capacity (D : I ↪ F) (u v : I → F) (L : Finset (Finset I))
    (hc : ∀ K ∈ L, IsCore D u v K) (sz : ∀ K ∈ L, K.card=3) :
    ∑ S ∈ planes D u v 5, (localCores L S).card*(S.card-3) ≤
      (Fintype.card I-3)*L.card := by
  classical
  have one (K : Finset I) (hk : K ∈ L) :
      ∑ S ∈ (planes D u v 5).filter (fun S => K ⊆ S), (S.card-3) ≤ Fintype.card I-3 := by
    let P := (planes D u v 5).filter fun S => K ⊆ S
    have dis : (↑P : Set (Finset I)).PairwiseDisjoint (fun S => S \ K) := by
      intro S hs T ht ne
      apply disjoint_left.mpr
      intro i hi hi'
      exact ne (exterior_plane_pin D u v (hc K hk) (by rw [sz K hk]; decide)
        (mem_filter.mp (mem_filter.mp hs).1).2.1 (mem_filter.mp (mem_filter.mp ht).1).2.1
        (mem_filter.mp hs).2 (mem_filter.mp ht).2
        (mem_sdiff.mp hi).2 (mem_sdiff.mp hi).1 (mem_sdiff.mp hi').1)
    have sub : P.biUnion (fun S => S \ K) ⊆ univ \ K := by
      intro i hi
      obtain ⟨S,_,hi⟩ := mem_biUnion.mp hi
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
    have h := card_le_card sub
    rw [card_biUnion dis,card_sdiff_of_subset (subset_univ K),card_univ,sz K hk] at h
    have each (S : Finset I) (hs : S ∈ P) : (S \ K).card=S.card-3 := by
      rw [card_sdiff_of_subset (mem_filter.mp hs).2,sz K hk]
    rwa [sum_congr rfl each] at h
  have swap : (∑ S ∈ planes D u v 5, (localCores L S).card*(S.card-3)) =
      ∑ K ∈ L, ∑ S ∈ (planes D u v 5).filter (fun S => K ⊆ S), (S.card-3) := by
    simp only [localCores,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
    simp only [sum_filter]
  rw [swap]
  simpa [Nat.mul_comm] using sum_le_sum one

omit [Nonempty I] in
theorem variable_core_resource (D : I ↪ F) (u v : I → F) (L : Finset (Finset I)) {t : ℕ}
    (cores : ∀ K ∈ L, IsCore D u v K) :
    (∑ S ∈ planes D u v t, (triples D u v S).card) + (∑ K ∈ L, K.card.choose 3) ≤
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
  have uc : used.card = ∑ K ∈ L, K.card.choose 3 := by
    rw [card_biUnion ud]
    simp only [card_powersetCard]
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

omit [Nonempty I] in
/-- Joint triples spent on both full core sizes cannot be spent in any plane. -/
theorem mixed_resource (D : I ↪ F) (u v : I → F) :
    (∑ S ∈ planes D u v 5, (triples D u v S).card) +
      (cores D u v 3).card+4*(cores D u v 4).card ≤ (Fintype.card I).choose 3 := by
  classical
  let A := cores D u v 3
  let B := cores D u v 4
  have ac : ∀ K ∈ A, K.card=3 := fun K hk => (mem_powersetCard.mp (mem_filter.mp hk).1).2
  have bc : ∀ K ∈ B, K.card=4 := fun K hk => (mem_powersetCard.mp (mem_filter.mp hk).1).2
  have dis : Disjoint A B := disjoint_left.mpr (fun K ha hb => by have := ac K ha; have := bc K hb; omega)
  have h := variable_core_resource D u v (A ∪ B) (t := 5) (fun K hk => by
    rcases mem_union.mp hk with ha | hb
    · exact (mem_filter.mp ha).2
    · exact (mem_filter.mp hb).2)
  rw [sum_union dis] at h
  have aa : ∑ K ∈ A, K.card.choose 3=A.card := by
    rw [sum_congr rfl (fun K hk => congrArg (fun n => n.choose 3) (ac K hk))]
    simp
  have bb : ∑ K ∈ B, K.card.choose 3=4*B.card := by
    rw [sum_congr rfl (fun K hk => congrArg (fun n => n.choose 3) (bc K hk))]
    norm_num [Nat.choose, Nat.mul_comm]
  rw [aa,bb] at h
  simpa only [add_assoc] using h

omit [Nonempty I] in
/-- Every collinear triple in a nonjoint five-site plane is paid by its full
three-core or by one of the four triples in its full four-core. -/
theorem five_triple_resource (D : I ↪ F) (u v : I → F) {S : Finset I}
    (hs : IsPlane D u v S) (cs : S.card=5) :
    10 ≤ (triples D u v S).card+(localCores (cores D u v 3) S).card+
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
    have high : K.card ≤ 4 := by
      have cap := card_le_card ks
      rw [cs] at cap
      by_contra! more
      have eq : K=S := eq_of_subset_of_card_le ks (by omega)
      obtain ⟨_,_,_,_,_,_,bad⟩ := hs
      exact bad (eq ▸ joint_core D u v hk)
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
  rw [card_powersetCard,cs] at part
  change J.card+(triples D u v S).card=10 at part
  change 10 ≤ (triples D u v S).card+A.card+4*B.card
  omega

/-- The simultaneous local price, with all premises discharged on actual rows. -/
theorem plane_price (D : I ↪ F) (u v : I → F) (hn : Fintype.card I=16)
    {S : Finset I} (hs : IsPlane D u v S) (big : 5 ≤ S.card) :
    108+77*excess (localCores (cores D u v 4) S) ≤
      13*(triples D u v S).card+(localCores (cores D u v 3) S).card*(S.card-3)+
      30*(localCores (cores D u v 4) S).card*(S.card-4) := by
  classical
  let L := localCores (cores D u v 4) S
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hK => (mem_filter.mp (mem_filter.mp hK).1).2
  have sz : ∀ K ∈ L, K.card=4 := fun K hK =>
    (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hK).1).1).2
  have inside : ∀ K ∈ L, K ⊆ S := fun K hK => (mem_filter.mp hK).2
  have pop := population_bounds D u v S L 4 (by decide) hc sz inside
  have cover := covered_population D u v S L hc sz inside
  have inc := excess_card L sz
  change 108+77*excess L ≤ 13*(triples D u v S).card+
    (localCores (cores D u v 3) S).card*(S.card-3)+30*L.card*(S.card-4)
  by_cases five : S.card=5
  · have base := five_base D u v hs big
    simp only [exceptional,five,Nat.reduceAdd,ite_true] at base
    change 8 ≤ (triples D u v S).card+2*L.card at base
    have all := five_triple_resource D u v hs five
    change 10 ≤ (triples D u v S).card+(localCores (cores D u v 3) S).card+4*L.card at all
    rw [five] at pop cover ⊢
    norm_num at pop cover ⊢
    omega
  · have flags := pair_flags D u v S L 4 hc sz inside
    have anchors := triangle_charge D u v S L 4 hc sz inside
    have den := plane_density D u v hs (card_pos.mp (by omega))
    have upper : S.card ≤ 16 := by simpa [hn] using card_le_card (subset_univ S)
    have price := local_price S.card L.card (covered L).card (edges L).card
      (triples D u v S).card (excess L) (by omega) upper cover.1 inc cover.2
      pop.2.2 pop.2.1 (by nlinarith [flags]) (by nlinarith [anchors]) den
      (fun a _ => covered_tangent D u v L a hc sz)
    nlinarith [price]

/-- At most 78 nonjoint full planes with five agreements, over every field. -/
theorem five_plane_count (D : I ↪ F) (u v : I → F) (hn : Fintype.card I=16) :
    (planes D u v 5).card ≤ 78 := by
  classical
  let A := cores D u v 3
  let B := cores D u v 4
  have ac : ∀ K ∈ A, IsCore D u v K := fun K hk => (mem_filter.mp hk).2
  have bc : ∀ K ∈ B, IsCore D u v K := fun K hk => (mem_filter.mp hk).2
  have asz : ∀ K ∈ A, K.card=3 := fun K hk => (mem_powersetCard.mp (mem_filter.mp hk).1).2
  have bsz : ∀ K ∈ B, K.card=4 := fun K hk => (mem_powersetCard.mp (mem_filter.mp hk).1).2
  have cap3 := three_pencil_capacity D u v A ac asz
  have cap4 := pencil_capacity D u v B 5 bc bsz
  have res := mixed_resource D u v
  rw [hn] at cap3 cap4 res
  norm_num [Nat.choose] at cap3 cap4 res
  have cov := global_cover D u v B bc bsz
  have inc := excess_card B bsz
  have covered : (covered B).card ≤ 16 := by simpa [hn] using card_le_card (subset_univ (covered B))
  have rows := sum_le_sum (s := planes D u v 5) (fun S hs =>
    plane_price D u v hn (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at rows
  have cap4' : (∑ S ∈ planes D u v 5, 30*(localCores B S).card*(S.card-4)) ≤ 30*(12*B.card) := by
    simpa only [mul_assoc,← mul_sum] using Nat.mul_le_mul_left 30 cap4
  dsimp only [A,B] at cap3 cap4' res cov inc covered rows
  omega

open Classical in
/-- Literal finite nonjoint MCA labels at five agreements. -/
theorem mca_five_count [Fintype F] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=16) (δ : ℝ≥0)
    (hδ : ∀ S : Finset I, (1-δ)*(Fintype.card I : ℝ≥0) ≤ S.card → 5 ≤ S.card) :
    (univ.filter (mcaEvent (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ u v)).card ≤78 :=
  (mca_count_le_planes D u v 5 δ hδ).trans (five_plane_count D u v hn)

#print axioms local_price
#print axioms mixed_resource
#print axioms five_triple_resource
#print axioms plane_price
#print axioms five_plane_count
#print axioms mca_five_count
end ProximityGap.SixteenAffinePencilKernel
