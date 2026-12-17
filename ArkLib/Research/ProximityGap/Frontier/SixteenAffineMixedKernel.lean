/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SixteenAffinePencilKernel
/-! # Mixed core intersections lower the length-sixteen cap to 74 -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace ProximityGap.SixteenAffineMixedKernel
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffineCoreFlagBounds AffinePlaneCoreExclusion
  AffinePencilGeometryKernel
open scoped NNReal
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

def crossEdges (A B : Finset (Finset I)) : Finset (Finset I × Finset I) :=
  (A.product B).filter fun e => (e.1 ∩ e.2).Nonempty

omit [Fintype I] in
theorem local_cross (A B : Finset (Finset I)) (S : Finset I) :
    crossEdges (localCores A S) (localCores B S) =
      (crossEdges A B).filter fun e => e.1 ∪ e.2 ⊆ S := by
  ext e
  simp only [crossEdges,localCores,product_eq_sprod,mem_filter,mem_product,union_subset_iff]
  tauto

theorem cross_partition (D : I ↪ F) (u v : I → F) (A B : Finset (Finset I))
    (ac : ∀ K ∈ A, IsCore D u v K) (bc : ∀ K ∈ B, IsCore D u v K)
    (asz : ∀ K ∈ A, K.card=3) (bsz : ∀ K ∈ B, K.card=4) :
    (∑ S ∈ planes D u v 5, (crossEdges (localCores A S) (localCores B S)).card) = (crossEdges A B).card := by
  classical
  have one (e : Finset I × Finset I) (he : e ∈ crossEdges A B) :
      ((planes D u v 5).filter fun S => e.1 ∪ e.2 ⊆ S).card=1 := by
    have lk := (mem_product.mp (mem_filter.mp he).1).1
    have lh := (mem_product.mp (mem_filter.mp he).1).2
    have ne : e.1 ≠ e.2 := by
      intro eq
      have h := asz _ lk
      have h' := bsz _ lh
      rw [eq] at h
      omega
    have meet := (mem_filter.mp he).2
    obtain ⟨S,hs,sub⟩ := core_pair_plane D u v (ac _ lk) (bc _ lh)
      (by rw [asz _ lk]; omega) (by rw [bsz _ lh]; omega) ne meet
    have big : 5 ≤ S.card := by
      obtain ⟨a,ha⟩ := meet
      have ci : (e.1 ∩ e.2).card=1 := by
        rw [intersection_singleton D u v (ac _ lk) (bc _ lh) ne ha]; simp
      have c := card_union_add_card_inter e.1 e.2
      rw [asz _ lk,bsz _ lh,ci] at c
      have le := card_le_card sub
      omega
    have ps : S ∈ planes D u v 5 := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hs,big⟩
    apply card_eq_one.mpr
    refine ⟨S,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨ps,sub⟩,?_⟩⟩
    intro T hT
    apply plane_eq D u v (mem_filter.mp (mem_filter.mp hT).1).2.1 hs
      (mem_filter.mp hT).2 sub
    · have c := card_le_card (subset_union_left (s₁ := e.1) (s₂ := e.2))
      rw [asz _ lk] at c
      omega
    · exact core_union_bad D u v (ac _ lk) (bc _ lh)
        (by rw [asz _ lk]; omega) (by rw [bsz _ lh]; omega) ne
  simp_rw [local_cross,card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  rw [sum_congr rfl one]
  simp


/-- A mixed pair has a unique received intersection; count by that site. -/
theorem cross_degree_sum (D : I ↪ F) (u v : I → F) (A B : Finset (Finset I))
    (ac : ∀ K ∈ A, IsCore D u v K) (bc : ∀ K ∈ B, IsCore D u v K)
    (asz : ∀ K ∈ A, K.card=3) (bsz : ∀ K ∈ B, K.card=4) :
    (crossEdges A B).card = ∑ i : I, degree A i * degree B i := by
  classical
  let atSite (i : I) := (A.filter fun K => i ∈ K).product (B.filter fun K => i ∈ K)
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint atSite := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro e hi hj
    obtain ⟨ha,hb⟩ := mem_product.mp hi
    obtain ⟨ha',hb'⟩ := mem_product.mp hj
    have diff : e.1 ≠ e.2 := by
      intro eq
      have h := asz _ (mem_filter.mp ha).1
      have h' := bsz _ (mem_filter.mp hb).1
      rw [eq] at h
      omega
    have one := intersection_singleton D u v (ac _ (mem_filter.mp ha).1)
      (bc _ (mem_filter.mp hb).1) diff (mem_inter.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩)
    have jm := mem_inter.mpr ⟨(mem_filter.mp ha').2,(mem_filter.mp hb').2⟩
    rw [one] at jm
    exact ne (mem_singleton.mp jm).symm
  have eq : crossEdges A B = univ.biUnion atSite := by
    ext e
    simp only [crossEdges,atSite,product_eq_sprod,mem_filter,mem_product,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨⟨ha,hb⟩,⟨i,hi⟩⟩
      exact ⟨i,⟨ha,(mem_inter.mp hi).1⟩,⟨hb,(mem_inter.mp hi).2⟩⟩
    · rintro ⟨i,⟨ha,hi⟩,⟨hb,hi'⟩⟩
      exact ⟨⟨ha,hb⟩,⟨i,mem_inter.mpr ⟨hi,hi'⟩⟩⟩
  rw [eq,card_biUnion dis]
  simp only [atSite,product_eq_sprod,card_product,degree]

/-- Mixed full cores spend disjoint pairs even when their cardinalities differ. -/
theorem mixed_pairs (D : I ↪ F) (u v : I → F) (S : Finset I)
    (A B : Finset (Finset I))
    (ac : ∀ K ∈ A, IsCore D u v K) (bc : ∀ K ∈ B, IsCore D u v K)
    (asz : ∀ K ∈ A, K.card=3) (bsz : ∀ K ∈ B, K.card=4)
    (ai : ∀ K ∈ A, K ⊆ S) (bi : ∀ K ∈ B, K ⊆ S) :
    3*A.card+6*B.card ≤ S.card.choose 2 := by
  classical
  let L := A ∪ B
  have hc : ∀ K ∈ L, IsCore D u v K := by
    intro K hk
    rcases mem_union.mp hk with ha | hb
    · exact ac K ha
    · exact bc K hb
  have inside : ∀ K ∈ L, K ⊆ S := by
    intro K hk
    rcases mem_union.mp hk with ha | hb
    · exact ai K ha
    · exact bi K hb
  have dis : (↑L : Set (Finset I)).PairwiseDisjoint (fun K => K.powersetCard 2) := by
    intro K hk H hh ne
    apply disjoint_left.mpr
    intro T ht ht'
    apply ne
    apply core_eq D u v (hc K hk) (hc H hh)
    have h := card_le_card (subset_inter (mem_powersetCard.mp ht).1 (mem_powersetCard.mp ht').1)
    rwa [(mem_powersetCard.mp ht).2] at h
  have sub : L.biUnion (fun K => K.powersetCard 2) ⊆ S.powersetCard 2 := by
    intro T ht
    obtain ⟨K,hk,ht⟩ := mem_biUnion.mp ht
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans (inside K hk),
      (mem_powersetCard.mp ht).2⟩
  have h := card_le_card sub
  rw [card_biUnion dis,card_powersetCard] at h
  have ab : Disjoint A B := disjoint_left.mpr (fun K ha hb => by
    have := asz K ha; have := bsz K hb; omega)
  change (∑ K ∈ A ∪ B, (K.powersetCard 2).card) ≤ S.card.choose 2 at h
  rw [sum_union ab] at h
  have ca : (∑ K ∈ A, (K.powersetCard 2).card)=3*A.card := by
    simp_rw [card_powersetCard]
    rw [sum_congr rfl (fun K hk => congrArg (fun n => n.choose 2) (asz K hk))]
    norm_num [Nat.choose,Nat.mul_comm]
  have cb : (∑ K ∈ B, (K.powersetCard 2).card)=6*B.card := by
    simp_rw [card_powersetCard]
    rw [sum_congr rfl (fun K hk => congrArg (fun n => n.choose 2) (bsz K hk))]
    norm_num [Nat.choose,Nat.mul_comm]
  rwa [ca,cb] at h

/-- A finite exact price; the mixed intersection bound E<=ab suffices. -/
theorem local_price (s a b w N E T H : ℕ) (hs : 6 ≤ s) (upper : s ≤ 16)
    (covered : w ≤ s) (incidence : H+w=4*b) (pop : 4*b ≤ w*((s-1)/3))
    (pairs : N ≤ b*(b-1)) (stars : N ≤ 4*b*((s-1)/3-1))
    (flags : 2*(s-4)*b ≤ T) (flags3 : (s-3)*a ≤ T) (anchors : 3*N ≤ 2*T)
    (density : (s-1).choose 2 ≤ T) (jointpairs : 3*a+6*b ≤ s.choose 2)
    (cross : E ≤ a*b)
    (tangents : ∀ c : ℕ, c ≤ 5 → 8*c*b ≤ N+c*(c+1)*w) :
    48+49*H+7*E ≤ 5*T+2*a*(s-3)+18*b*(s-4) := by
  have hb : b ≤ s*((s-1)/3)/4 := (Nat.le_div_iff_mul_le (by decide)).mpr
    (by simpa [Nat.mul_comm] using pop.trans (Nat.mul_le_mul_right _ covered))
  have t1 := tangents 1 (by decide)
  have t2 := tangents 2 (by decide)
  have t3 := tangents 3 (by decide)
  have t4 := tangents 4 (by decide)
  have t5 := tangents 5 (by decide)
  clear tangents
  interval_cases s <;> norm_num [Nat.choose] at pop stars flags flags3 density hb jointpairs
  all_goals interval_cases b <;> norm_num at pairs stars flags incidence t1 t2 t3 t4 t5 cross jointpairs ⊢ <;> omega

variable [Nonempty I]
/-- The mixed local price holds on actual received rows. -/
theorem plane_price (D : I ↪ F) (u v : I → F) (hn : Fintype.card I=16)
    {S : Finset I} (hs : IsPlane D u v S) (big : 5 ≤ S.card) :
    48+49*excess (localCores (cores D u v 4) S)+
      7*(crossEdges (localCores (cores D u v 3) S) (localCores (cores D u v 4) S)).card ≤
      5*(triples D u v S).card+2*(localCores (cores D u v 3) S).card*(S.card-3)+
      18*(localCores (cores D u v 4) S).card*(S.card-4) := by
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
  have pop := population_bounds D u v S B 4 (by decide) bc bsz bi
  have cover := covered_population D u v S B bc bsz bi
  have inc := excess_card B bsz
  change 48+49*excess B+7*(crossEdges A B).card ≤
    5*(triples D u v S).card+2*A.card*(S.card-3)+18*B.card*(S.card-4)
  by_cases five : S.card=5
  · have base := five_base D u v hs big
    simp only [exceptional,five,Nat.reduceAdd,ite_true] at base
    change 8 ≤ (triples D u v S).card+2*B.card at base
    have all := SixteenAffinePencilKernel.five_triple_resource D u v hs five
    change 10 ≤ (triples D u v S).card+A.card+4*B.card at all
    have empty : crossEdges A B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp he).1
      have union := card_le_card (union_subset (ai _ ha) (bi _ hb))
      have card := card_union_add_card_inter e.1 e.2
      rw [asz _ ha,bsz _ hb] at card
      rw [five] at union
      have eq := core_eq D u v (ac _ ha) (bc _ hb) (by omega)
      have h := asz _ ha
      have h' := bsz _ hb
      rw [eq] at h
      omega
    rw [empty,card_empty,five] at ⊢
    rw [five] at pop cover
    norm_num at pop cover ⊢
    omega
  · have flags := pair_flags D u v S B 4 bc bsz bi
    have flags3 := pair_flags D u v S A 3 ac asz ai
    have anchors := triangle_charge D u v S B 4 bc bsz bi
    have den := plane_density D u v hs (card_pos.mp (by omega))
    have upper : S.card ≤ 16 := by simpa [hn] using card_le_card (subset_univ S)
    have pairs := mixed_pairs D u v S A B ac bc asz bsz ai bi
    have cross : (crossEdges A B).card ≤ A.card*B.card := by
      exact (card_filter_le _ _).trans_eq (card_product A B)
    have price := local_price S.card A.card B.card (covered B).card (edges B).card
      (crossEdges A B).card (triples D u v S).card (excess B) (by omega) upper
      cover.1 inc cover.2 pop.2.2 pop.2.1 (by nlinarith [flags])
      (by nlinarith [flags3]) (by nlinarith [anchors]) den pairs cross
      (fun a _ => covered_tangent D u v B a bc bsz)
    exact price

/-- Point price for mixed core intersections. No bound on the four-core degree is needed. -/
theorem site_price (a b : ℕ) (ha : a ≤ 7) :
    7*a+49*b ≤ 49*(b-1)+7*(a*b)+49 := by
  by_cases hb : b=0
  · subst b
    omega
  · have h : a ≤ a*b := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- Universal all-characteristic bound on all five-rich nonjoint full planes. -/
theorem five_plane_count (D : I ↪ F) (u v : I → F) (hn : Fintype.card I=16) :
    (planes D u v 5).card ≤ 74 := by
  classical
  let A := cores D u v 3
  let B := cores D u v 4
  have ac : ∀ K ∈ A, IsCore D u v K := fun K hk => (mem_filter.mp hk).2
  have bc : ∀ K ∈ B, IsCore D u v K := fun K hk => (mem_filter.mp hk).2
  have asz : ∀ K ∈ A, K.card=3 := fun K hk => (mem_powersetCard.mp (mem_filter.mp hk).1).2
  have bsz : ∀ K ∈ B, K.card=4 := fun K hk => (mem_powersetCard.mp (mem_filter.mp hk).1).2
  have cap3 := SixteenAffinePencilKernel.three_pencil_capacity D u v A ac asz
  have cap4 := pencil_capacity D u v B 5 bc bsz
  have res := SixteenAffinePencilKernel.mixed_resource D u v
  rw [hn] at cap3 cap4 res
  norm_num [Nat.choose] at cap3 cap4 res
  have cov := global_cover D u v B bc bsz
  have point (i : I) := site_price (degree A i) (degree B i) (by
    have h := site_degree D u v univ A 3 ac asz (fun _ _ => subset_univ _) i
    rw [card_univ,hn] at h
    omega)
  have site := sum_le_sum (s := (univ : Finset I)) (fun i _ => point i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,hn,nsmul_eq_mul] at site
  rw [degree_sum A asz,degree_sum B bsz,← cross_degree_sum D u v A B ac bc asz bsz] at site
  change 7*(3*A.card)+49*(4*B.card) ≤ 49*excess B+7*(crossEdges A B).card+16*49 at site
  have rows := sum_le_sum (s := planes D u v 5) (fun S hs =>
    plane_price D u v hn (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at rows
  rw [cross_partition D u v A B ac bc asz bsz] at rows
  have cap3' : (∑ S ∈ planes D u v 5, 2*(localCores A S).card*(S.card-3)) ≤ 2*(13*A.card) := by
    simpa only [mul_assoc,← mul_sum] using Nat.mul_le_mul_left 2 cap3
  have cap4' : (∑ S ∈ planes D u v 5, 18*(localCores B S).card*(S.card-4)) ≤ 18*(12*B.card) := by
    simpa only [mul_assoc,← mul_sum] using Nat.mul_le_mul_left 18 cap4
  dsimp only [A,B] at cap3' cap4' res cov site rows
  omega

open Classical in
/-- The literal finite nonjoint MCA count at five agreements is at most 74. -/
theorem mca_five_count [Fintype F] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=16) (δ : ℝ≥0)
    (hδ : ∀ S : Finset I, (1-δ)*(Fintype.card I : ℝ≥0) ≤ S.card → 5 ≤ S.card) :
    (univ.filter (mcaEvent (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ u v)).card ≤74 :=
  (mca_count_le_planes D u v 5 δ hδ).trans (five_plane_count D u v hn)

#print axioms cross_partition
#print axioms cross_degree_sum
#print axioms mixed_pairs
#print axioms local_price
#print axioms plane_price
#print axioms five_plane_count
#print axioms mca_five_count
end ProximityGap.SixteenAffineMixedKernel
