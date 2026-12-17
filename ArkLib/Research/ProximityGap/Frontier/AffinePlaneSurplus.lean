/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffinePlaneCoreExclusion

/-! # Unconditional surplus charges from intersecting full affine cores -/
set_option autoImplicit false
namespace ProximityGap.AffinePlaneSurplus
open scoped NNReal
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneCoreExclusion
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- Two joint supports sharing two sites have one simultaneous affine explanation. -/
theorem joint_union (D : I ↪ F) (u v : I → F) {A B : Finset I}
    (ha : Joint D u v A) (hb : Joint D u v B) (two : 2 ≤ (A ∩ B).card) :
    Joint D u v (A ∪ B) := by
  obtain ⟨K,hk,ak⟩ := (joint_iff_core D u v A).mp ha
  obtain ⟨H,hh,bh⟩ := (joint_iff_core D u v B).mp hb
  have eq := core_eq D u v hk hh (two.trans (card_le_card (inter_subset_inter ak bh)))
  exact joint_mono D u v (joint_core D u v hh) (union_subset (eq ▸ ak) bh)

/-- A joint support missing one site of a nonjoint full plane is a full core. -/
theorem joint_support_full (D : I ↪ F) (u v : I → F) {S T : Finset I} {r : ℕ}
    (hr : 2 ≤ r) (hs : IsPlane D u v S) (cs : S.card=r+1)
    (ct : T.card=r) (ts : T ⊆ S) (jt : Joint D u v T) : IsCore D u v T := by
  obtain ⟨K,hk,tk⟩ := (joint_iff_core D u v T).mp jt
  have ks : K ⊆ S := core_subset_plane D u v hk hs (by
    have le := card_le_card (subset_inter tk ts)
    omega)
  have upper : K.card ≤ r := by
    have le := card_le_card ks
    by_contra! more
    have eq : K=S := eq_of_subset_of_card_le ks (by omega)
    obtain ⟨_,_,_,_,_,_,bad⟩ := hs
    exact bad (eq ▸ joint_core D u v hk)
  have eq : T=K := eq_of_subset_of_card_le tk (by omega)
  exact eq.symm ▸ hk

/-- The five-site packing lemma applied to simultaneous affine fits. -/
theorem five_joint_density (D : I ↪ F) (u v : I → F) (S : Finset I) (cs : S.card=5)
    (no_four : ∀ T ∈ S.powersetCard 4, ¬Joint D u v T) :
    8 ≤ (triples D u v S).card := by
  classical
  let L := (S.powersetCard 3).filter (Joint D u v)
  have sub : ∀ T ∈ L, T ⊆ S := fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).1
  have size : ∀ T ∈ L, T.card=3 := fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2
  have overlap : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1 := by
    intro A hA B hB ne
    by_contra! big
    have fit := joint_union D u v (mem_filter.mp hA).2 (mem_filter.mp hB).2 (by omega)
    have cu : 4 ≤ (A ∪ B).card := by
      by_contra! small
      have ea : A=A ∪ B := eq_of_subset_of_card_le subset_union_left (by rw [size A hA]; omega)
      have eb : B=A ∪ B := eq_of_subset_of_card_le subset_union_right (by rw [size B hB]; omega)
      exact ne (ea.trans eb.symm)
    obtain ⟨T,ht,ct⟩ := exists_subset_card_eq cu
    exact no_four T (mem_powersetCard.mpr ⟨ht.trans (union_subset (sub A hA) (sub B hB)),ct⟩)
      (joint_mono D u v fit ht)
  have cap := AffineFiveHitBound.triple_packing_five S cs L sub size overlap
  have part := card_filter_add_card_filter_not (s := S.powersetCard 3) (p := Joint D u v)
  rw [card_powersetCard,cs] at part
  change L.card + (triples D u v S).card = 10 at part
  omega

open Classical in
noncomputable def cores (D : I ↪ F) (u v : I → F) (r : ℕ) : Finset (Finset I) :=
  (univ.powersetCard r).filter (IsCore D u v)

def exceptional (L : Finset (Finset I)) (r : ℕ) (S : Finset I) : ℕ :=
  if S.card=r+1 then (localCores L S).card else 0

/-- Every five-rich full plane pays eight triples, except for its single
missing site over a full four-core. -/
theorem five_base (D : I ↪ F) (u v : I → F) {S : Finset I}
    (hs : IsPlane D u v S) (big : 5 ≤ S.card) :
    8 ≤ (triples D u v S).card+2*exceptional (cores D u v 4) 4 S := by
  classical
  have den := plane_density D u v hs (card_pos.mp (by omega))
  by_cases exact : S.card=5
  · by_cases any : ∃ T ∈ S.powersetCard 4, Joint D u v T
    · obtain ⟨T,ht,jt⟩ := any
      obtain ⟨ts,ct⟩ := mem_powersetCard.mp ht
      have full := joint_support_full D u v (by decide : 2 ≤ 4) hs exact ct ts jt
      have member : T ∈ localCores (cores D u v 4) S :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ct⟩,full⟩,ts⟩
      have pos := card_pos.mpr ⟨T,member⟩
      rw [exact] at den
      change 6 ≤ (triples D u v S).card at den
      simp only [exceptional,exact,ite_true,Nat.reduceAdd]
      omega
    · have d := five_joint_density D u v S exact (fun T ht jt => any ⟨T,ht,jt⟩)
      omega
  · have d := (Nat.choose_le_choose 2 (show 5 ≤ S.card-1 by omega)).trans den
    change 10 ≤ (triples D u v S).card at d
    omega

/-- Every four-rich full plane pays four triples except over a full three-core. -/
theorem four_base (D : I ↪ F) (u v : I → F) {S : Finset I}
    (hs : IsPlane D u v S) (big : 4 ≤ S.card) :
    4 ≤ (triples D u v S).card+exceptional (cores D u v 3) 3 S := by
  classical
  have den := plane_density D u v hs (card_pos.mp (by omega))
  by_cases exact : S.card=4
  · by_cases any : ∃ T ∈ S.powersetCard 3, Joint D u v T
    · obtain ⟨T,ht,jt⟩ := any
      obtain ⟨ts,ct⟩ := mem_powersetCard.mp ht
      have full := joint_support_full D u v (by decide : 2 ≤ 3) hs exact ct ts jt
      have member : T ∈ localCores (cores D u v 3) S :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ct⟩,full⟩,ts⟩
      have pos := card_pos.mpr ⟨T,member⟩
      rw [exact] at den
      change 3 ≤ (triples D u v S).card at den
      simp only [exceptional,exact,ite_true,Nat.reduceAdd]
      omega
    · have eq : triples D u v S=S.powersetCard 3 := by
        apply filter_eq_self.mpr
        exact fun T ht jt => any ⟨T,ht,jt⟩
      rw [eq,card_powersetCard,exact]
      change 4 ≤ 4+_
      omega
  · have d := (Nat.choose_le_choose 2 (show 4 ≤ S.card-1 by omega)).trans den
    change 6 ≤ (triples D u v S).card at d
    omega

/-- An integer supporting line for the site-degree cost, with arbitrary slope. -/
theorem degree_cost (a d : ℕ) : 2*a*d ≤ d*(d-1)+a*(a+1) := by
  by_cases zero : d=0
  · simp [zero]
  have d1 : d-1+1=d := by omega
  by_cases small : d ≤ a
  · have ad : a-d+d=a := Nat.sub_add_cancel small
    have ad1 : a+1-d+d=a+1 := Nat.sub_add_cancel (by omega)
    have h := Nat.zero_le ((a-d)*(a+1-d))
    nlinarith
  · have da : d-a+a=d := Nat.sub_add_cancel (by omega)
    have da1 : d-(a+1)+(a+1)=d := Nat.sub_add_cancel (by omega)
    have h := Nat.zero_le ((d-a)*(d-(a+1)))
    nlinarith

/-- Sum an integer supporting line on an actual full-core family. -/
theorem degree_tangent (D : I ↪ F) (u v : I → F) (L : Finset (Finset I)) (a r : ℕ)
    (hc : ∀ K ∈ L, IsCore D u v K) (sz : ∀ K ∈ L, K.card=r) :
    2*a*r*L.card ≤ (edges L).card+Fintype.card I*(a*(a+1)) := by
  have h := sum_le_sum (s := (univ : Finset I)) fun i _ => degree_cost a (degree L i)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    degree_sum L sz,← neighbor_sum D u v L hc,← edges_card] at h
  nlinarith

/-- A positive local edge count forces the complete two-core triangle supply. -/
theorem edge_density (D : I ↪ F) (u v : I → F) (S : Finset I) (r : ℕ)
    (pos : 0 < (edges (localCores (cores D u v r) S)).card) :
    (2*r-1).choose 3 ≤ (triples D u v S).card+2*r.choose 3 := by
  classical
  obtain ⟨e,he⟩ := card_pos.mp pos
  obtain ⟨⟨ke,he'⟩,ne,meet⟩ := (mem_filter.mp he).imp_left mem_product.mp
  have hk := (mem_filter.mp (mem_filter.mp ke).1).2
  have hh := (mem_filter.mp (mem_filter.mp he').1).2
  have ck := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp ke).1).1).2
  have ch := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he').1).1).2
  exact core_pair_density D u v hk hh ne meet ck ch
    (union_subset (mem_filter.mp ke).2 (mem_filter.mp he').2)

/-- The local surplus coefficient 19/9 per unoriented four-core intersection
comes from 27 forced triples and the six-anchor injection. -/
theorem five_surplus [Nonempty I] (D : I ↪ F) (u v : I → F) {S : Finset I}
    (hs : IsPlane D u v S) (big : 5 ≤ S.card) :
    144+19*(edges (localCores (cores D u v 4) S)).card ≤
      18*(triples D u v S).card+36*exceptional (cores D u v 4) 4 S := by
  classical
  have base := five_base D u v hs big
  by_cases zero : (edges (localCores (cores D u v 4) S)).card=0
  · omega
  have den := edge_density D u v S 4 (by omega)
  change 35 ≤ (triples D u v S).card+8 at den
  have charge := triangle_charge D u v S (localCores (cores D u v 4) S) 4
    (fun K hK => (mem_filter.mp (mem_filter.mp hK).1).2)
    (fun K hK => (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hK).1).1).2)
    (fun K hK => (mem_filter.mp hK).2)
  change 9* _ ≤ 6* _ at charge
  omega

/-- A characteristic-free two-thirds surplus per unoriented three-core edge. -/
theorem four_surplus [Nonempty I] (D : I ↪ F) (u v : I → F) {S : Finset I}
    (hs : IsPlane D u v S) (big : 4 ≤ S.card) :
    12+(edges (localCores (cores D u v 3) S)).card ≤
      3*(triples D u v S).card+3*exceptional (cores D u v 3) 3 S := by
  classical
  have base := four_base D u v hs big
  by_cases zero : (edges (localCores (cores D u v 3) S)).card=0
  · omega
  have den := edge_density D u v S 3 (by omega)
  change 10 ≤ (triples D u v S).card+2 at den
  have charge := triangle_charge D u v S (localCores (cores D u v 3) S) 3
    (fun K hK => (mem_filter.mp (mem_filter.mp hK).1).2)
    (fun K hK => (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hK).1).1).2)
    (fun K hK => (mem_filter.mp hK).2)
  change 4* _ ≤ 6* _ at charge
  omega

/-- The exceptional-plane budget, summed without dropping the vertical chart. -/
theorem collapse_sum (D : I ↪ F) (u v : I → F) (r t : ℕ) (hr : 3 ≤ r) :
    r*(∑ S ∈ planes D u v t, exceptional (cores D u v r) r S)+
      (r-1)*(edges (cores D u v r)).card ≤
      r*(Fintype.card I-r)*(cores D u v r).card := by
  classical
  let L := cores D u v r
  let P := planes D u v t
  let R (K : Finset I) := P.filter fun S => S.card=r+1 ∧ K ⊆ S
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hK => (mem_filter.mp hK).2
  have sz : ∀ K ∈ L, K.card=r := fun K hK => (mem_powersetCard.mp (mem_filter.mp hK).1).2
  have price (K : Finset I) (hk : K ∈ L) :
      r*(R K).card+(r-1)*(neighbors L K).card ≤ r*(Fintype.card I-r) :=
    exceptional_capacity_planes D u v hr (hc K hk) (sz K hk) (neighbors L K)
      (fun H hH => ⟨hc H (mem_filter.mp hH).1,sz H (mem_filter.mp hH).1,
        (mem_filter.mp hH).2.1,(mem_filter.mp hH).2.2⟩) (R K)
      (fun S hS => ⟨(mem_filter.mp (mem_filter.mp hS).1).2.1,
        (mem_filter.mp hS).2.2,(mem_filter.mp hS).2.1⟩)
  have swap : (∑ K ∈ L, (R K).card)=∑ S ∈ P, exceptional L r S := by
    simp only [R,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    by_cases eq : S.card=r+1
    · simp only [exceptional,eq,ite_true,true_and,localCores,card_filter]
    · simp [exceptional,eq]
  have h := sum_le_sum price
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  rw [swap,← edges_card] at h
  nlinarith

/-- At most 714 geometric five-rich nonjoint planes on any injective 32-site grid. -/
theorem five_plane_count [Nonempty I] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) : (planes D u v 5).card ≤ 714 := by
  classical
  let L := cores D u v 4
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hK => (mem_filter.mp hK).2
  have sz : ∀ K ∈ L, K.card=4 := fun K hK => (mem_powersetCard.mp (mem_filter.mp hK).1).2
  have d2 := degree_tangent D u v L 2 4 hc sz
  have d3 := degree_tangent D u v L 3 4 hc sz
  have resource := triple_resource D u v L (t := 5) hc sz
  have collapse := collapse_sum D u v 4 5 (by decide)
  have rows := sum_le_sum (s := planes D u v 5) (fun S hs =>
    five_surplus D u v (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at rows
  rw [edge_partition D u v L (by decide) (by decide) hc sz] at rows
  rw [hn] at d2 d3 resource collapse
  change _+4*L.card ≤ 4960 at resource
  change 16*L.card ≤ (edges L).card+192 at d2
  change 24*L.card ≤ (edges L).card+384 at d3
  change 4* _+3*(edges L).card ≤ 112*L.card at collapse
  omega

/-- At most 1453 geometric four-rich nonjoint planes, without a characteristic restriction. -/
theorem four_plane_count [Nonempty I] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) : (planes D u v 4).card ≤ 1453 := by
  classical
  let L := cores D u v 3
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hK => (mem_filter.mp hK).2
  have sz : ∀ K ∈ L, K.card=3 := fun K hK => (mem_powersetCard.mp (mem_filter.mp hK).1).2
  have d4 := degree_tangent D u v L 4 3 hc sz
  have d5 := degree_tangent D u v L 5 3 hc sz
  have resource := triple_resource D u v L (t := 4) hc sz
  have collapse := collapse_sum D u v 3 4 (by decide)
  have rows := sum_le_sum (s := planes D u v 4) (fun S hs =>
    four_surplus D u v (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at rows
  rw [edge_partition D u v L (by decide) (by decide) hc sz] at rows
  rw [hn] at d4 d5 resource collapse
  change _+1*L.card ≤ 4960 at resource
  change 24*L.card ≤ (edges L).card+640 at d4
  change 30*L.card ≤ (edges L).card+960 at d5
  change 3* _+2*(edges L).card ≤ 87*L.card at collapse
  omega

open Classical in
/-- The literal nonjoint MCA labels inject into full nonjoint planes. -/
theorem mca_count_le_planes [Fintype F] (D : I ↪ F) (u v : I → F) (t : ℕ)
    (δ : ℝ≥0)
    (hδ : ∀ S : Finset I, (1-δ)*(Fintype.card I : ℝ≥0) ≤ S.card → t ≤ S.card) :
    (univ.filter (mcaEvent (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ u v)).card ≤
      (planes D u v t).card := by
  classical
  let C := ReedSolomon.code D 2
  let Z := univ.filter (mcaEvent (F := F) (C : Set (I → F)) δ u v)
  have witness (z : F) (hz : z ∈ Z) :
      ∃ f ∈ C, t ≤ (hits u v z f).card ∧ ¬Joint D u v (hits u v z f) := by
    obtain ⟨T,ht,⟨f,hf,ef⟩,bad⟩ := (mem_filter.mp hz).2
    have sub : T ⊆ hits u v z f := fun i hi => mem_filter.mpr ⟨mem_univ _,ef i hi⟩
    refine ⟨f,hf,(hδ T ht).trans (card_le_card sub),?_⟩
    exact fun hj => bad (joint_mono D u v hj sub)
  choose! f hf hs hb using witness
  let S (z : F) := hits u v z (f z)
  have member (z : F) (hz : z ∈ Z) : S z ∈ planes D u v t := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (subset_univ _),?_,hs z hz⟩
    refine ⟨1,z,f z,hf z hz,Or.inl one_ne_zero,?_,hb z hz⟩
    ext i
    simp [S,hits,plane]
  apply card_le_card_of_injOn S member
  intro z hz w hw eq
  by_contra ne
  have fits := AffineFourHitBound.two_folds D u v ne (hf z hz) (hf w hw)
    (Subset.refl (S z)) eq.subset
  exact hb z hz ((joint_iff_fits D u v (hf z hz) (Subset.refl (S z))).mpr fits)

open Classical in
/-- An unconditional 714-label bound for actual MCA at five agreements. -/
theorem mca_five_count [Fintype F] [Nonempty I] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) (δ : ℝ≥0)
    (hδ : ∀ S : Finset I, (1-δ)*(Fintype.card I : ℝ≥0) ≤ S.card → 5 ≤ S.card) :
    (univ.filter (mcaEvent (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ u v)).card ≤714 :=
  (mca_count_le_planes D u v 5 δ hδ).trans (five_plane_count D u v hn)

open Classical in
/-- An unconditional 1453-label bound for actual MCA at four agreements. -/
theorem mca_four_count [Fintype F] [Nonempty I] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) (δ : ℝ≥0)
    (hδ : ∀ S : Finset I, (1-δ)*(Fintype.card I : ℝ≥0) ≤ S.card → 4 ≤ S.card) :
    (univ.filter (mcaEvent (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ u v)).card ≤1453 :=
  (mca_count_le_planes D u v 4 δ hδ).trans (four_plane_count D u v hn)

#print axioms five_plane_count
#print axioms four_plane_count
#print axioms mca_five_count
#print axioms mca_four_count
end ProximityGap.AffinePlaneSurplus
