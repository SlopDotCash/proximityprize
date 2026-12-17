/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineWeightedTransfer07h

/-! # Mixed full-core resources directly from received rows -/
set_option autoImplicit false
namespace ProximityGap.AffineMixedTransfer07h
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffineCoreFlagBounds
  AffinePencilTransfer07h AffineTripleEnvelope07h AffineWeightedTransfer07h
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

theorem variable_pair_flags (D : I ↪ F) (u v : I → F) (S : Finset I)
    (L : Finset (Finset I))
    (hc : ∀ K ∈ L, IsCore D u v K)
    (inside : ∀ K ∈ L, K ⊆ S) :
    (∑ K ∈ L, K.card*(K.card-1)*(S.card-K.card)) ≤ 6*(triples D u v S).card := by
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
  have sc : src.card=∑ K ∈ L, K.card*(K.card-1)*(S.card-K.card) := by
    rw [card_sigma]
    apply sum_congr rfl
    intro K hk
    rw [product_eq_sprod,card_product,offDiag_card,card_sdiff_of_subset (inside K hk)]
    simp only [Nat.mul_sub_left_distrib,Nat.mul_one]
  have dc : dst.card=6*(triples D u v S).card := by
    rw [card_sigma]
    have each (T : Finset I) (ht : T ∈ triples D u v S) : T.offDiag.card=6 := by
      rw [offDiag_card,(mem_powersetCard.mp (mem_filter.mp ht).1).2]
    rw [sum_congr rfl each]
    simp [Nat.mul_comm]
  rwa [sc,dc] at cap

omit [Fintype I] [DecidableEq I] in
/-- Uniform families of distinct sizes are disjoint. -/
theorem sizes_disjoint (A B : Finset (Finset I)) (a b : ℕ) (ne : a ≠ b)
    (sa : ∀ K ∈ A, K.card=a) (sb : ∀ K ∈ B, K.card=b) : Disjoint A B := by
  apply disjoint_left.mpr
  intro K ha hb
  exact ne ((sa K ha).symm.trans (sb K hb))

omit [Fintype I] [DecidableEq I] in
/-- Evaluate a cardinality weight on a uniform family. -/
theorem sum_uniform (A : Finset (Finset I)) (a : ℕ)
    (sa : ∀ K ∈ A, K.card=a) (f : ℕ → ℕ) : ∑ K ∈ A, f K.card=f a*A.card := by
  rw [sum_congr rfl (fun K hk => congrArg f (sa K hk))]
  simp [Nat.mul_comm]

/-- A mixed family spends disjoint pairs. -/
theorem variable_pair_resource (D : I ↪ F) (u v : I → F)
    (S : Finset I) (L : Finset (Finset I))
    (hc : ∀ K ∈ L, IsCore D u v K) (sub : ∀ K ∈ L, K ⊆ S) :
    (∑ K ∈ L, K.card.choose 2) ≤ S.card.choose 2 := by
  classical
  have dis := core_subsets_disjoint D u v L hc 2 (by decide) id (fun _ _ => Subset.refl _)
  simp only [id_eq] at dis
  have ss : L.biUnion (fun K => K.powersetCard 2) ⊆ S.powersetCard 2 := by
    intro T ht
    obtain ⟨K,hk,ht⟩ := mem_biUnion.mp ht
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans (sub K hk),(mem_powersetCard.mp ht).2⟩
  have hh := card_le_card ss
  rw [card_biUnion dis,card_powersetCard] at hh
  simpa only [card_powersetCard] using hh

/-- All sizes can be packed off a single different full core. -/
theorem variable_outside_pairs (D : I ↪ F) (u v : I → F) (S H : Finset I)
    (hH : IsCore D u v H) (hHS : H ⊆ S) (L : Finset (Finset I))
    (hc : ∀ K ∈ L, IsCore D u v K) (sub : ∀ K ∈ L, K ⊆ S)
    (ne : ∀ K ∈ L, K ≠ H) :
    (∑ K ∈ L, (K.card-1).choose 2) ≤ (S.card-H.card).choose 2 := by
  classical
  have dis := core_subsets_disjoint D u v L hc 2 (by decide) (fun K => K \ H)
    (fun _ _ => sdiff_subset)
  have ss : L.biUnion (fun K => (K \ H).powersetCard 2) ⊆ (S \ H).powersetCard 2 := by
    intro T ht
    obtain ⟨K,hk,ht⟩ := mem_biUnion.mp ht
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans
      (fun i hi => mem_sdiff.mpr ⟨sub K hk (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩),
      (mem_powersetCard.mp ht).2⟩
  have cap := card_le_card ss
  rw [card_biUnion dis,card_powersetCard,card_sdiff_of_subset hHS] at cap
  simp only [card_powersetCard] at cap
  have each (K : Finset I) (hk : K ∈ L) :
      (K.card-1).choose 2 ≤ (K \ H).card.choose 2 := by
    have inter : (K ∩ H).card ≤ 1 := by
      by_contra! bad
      exact ne K hk (core_eq D u v (hc K hk) hH (by omega))
    have co := card_sdiff_add_card_inter K H
    exact Nat.choose_le_choose 2 (by omega)
  exact (sum_le_sum each).trans cap

/-- Exact-size global full cores in a given plane. -/
noncomputable abbrev family (D : I ↪ F) (u v : I → F) (S : Finset I) (r : ℕ) :=
  localCores (cores D u v r) S

theorem family_core (D : I ↪ F) (u v : I → F) (S : Finset I) (r : ℕ)
    (K : Finset I) (hk : K ∈ family D u v S r) : IsCore D u v K := by
  classical
  exact (mem_filter.mp (mem_filter.mp hk).1).2

theorem family_size (D : I ↪ F) (u v : I → F) (S : Finset I) (r : ℕ)
    (K : Finset I) (hk : K ∈ family D u v S r) : K.card=r := by
  classical
  exact (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hk).1).1).2

theorem family_sub (D : I ↪ F) (u v : I → F) (S : Finset I) (r : ℕ)
    (K : Finset I) (hk : K ∈ family D u v S r) : K ⊆ S := by
  classical
  exact (mem_filter.mp hk).2

/-- The strengthened mixed flag count; the two families spend the same six flags. -/
theorem mixed_flags (D : I ↪ F) (u v : I → F) (S : Finset I) :
    (S.card-3)*(family D u v S 3).card+2*(S.card-4)*(family D u v S 4).card ≤
      (triples D u v S).card := by
  classical
  let A := family D u v S 3
  let B := family D u v S 4
  have sa := family_size D u v S 3
  have sb := family_size D u v S 4
  have dis : Disjoint A B := sizes_disjoint A B 3 4 (by decide) sa sb
  have hc : ∀ K ∈ A ∪ B, IsCore D u v K := by
    intro K hk
    rcases mem_union.mp hk with hk | hk
    · exact family_core D u v S 3 K hk
    · exact family_core D u v S 4 K hk
  have sub : ∀ K ∈ A ∪ B, K ⊆ S := by
    intro K hk
    rcases mem_union.mp hk with hk | hk
    · exact family_sub D u v S 3 K hk
    · exact family_sub D u v S 4 K hk
  have h := variable_pair_flags D u v S (A ∪ B) hc sub
  rw [sum_union dis,sum_uniform A 3 sa (fun r => r*(r-1)*(S.card-r)),
    sum_uniform B 4 sb (fun r => r*(r-1)*(S.card-r))] at h
  dsimp [A,B] at h
  nlinarith

/-- Dense mixed families exclude all cores larger than four. -/
theorem mixed_dense_small (D : I ↪ F) (u v : I → F) (S : Finset I)
    (dense : (S.card-5).choose 2 < (family D u v S 3).card+3*(family D u v S 4).card)
    (H : Finset I) (hH : IsCore D u v H) (hHS : H ⊆ S) : H.card ≤ 4 := by
  classical
  by_contra! big
  let A := family D u v S 3
  let B := family D u v S 4
  have sa := family_size D u v S 3
  have sb := family_size D u v S 4
  have dis : Disjoint A B := sizes_disjoint A B 3 4 (by decide) sa sb
  have hc : ∀ K ∈ A ∪ B, IsCore D u v K := by
    intro K hk
    rcases mem_union.mp hk with hk | hk
    · exact family_core D u v S 3 K hk
    · exact family_core D u v S 4 K hk
  have sub : ∀ K ∈ A ∪ B, K ⊆ S := by
    intro K hk
    rcases mem_union.mp hk with hk | hk
    · exact family_sub D u v S 3 K hk
    · exact family_sub D u v S 4 K hk
  have ne : ∀ K ∈ A ∪ B, K ≠ H := by
    intro K hk eq
    rcases mem_union.mp hk with hk | hk
    · have hh := sa K hk; rw [eq] at hh; omega
    · have hh := sb K hk; rw [eq] at hh; omega
  have h := variable_outside_pairs D u v S H hH hHS (A ∪ B) hc sub ne
  rw [sum_union dis,sum_uniform A 3 sa (fun r => (r-1).choose 2),
    sum_uniform B 4 sb (fun r => (r-1).choose 2)] at h
  norm_num [Nat.choose] at h
  have le := Nat.choose_le_choose 2 (show S.card-H.card ≤ S.card-5 by omega)
  dsimp [A,B] at h
  omega

#print axioms variable_pair_flags
#print axioms mixed_flags
#print axioms mixed_dense_small

/-- Mixed intersections, counted once with the three-core first. -/
def crossEdges (A B : Finset (Finset I)) : Finset (Finset I × Finset I) :=
  Finset.filter (fun e : Finset I × Finset I => (e.1 ∩ e.2).Nonempty) (A.product B)

/-- Every mixed intersection is counted at its unique received-site anchor. -/
theorem cross_anchor_sum (D : I ↪ F) (u v : I → F) (A B : Finset (Finset I))
    (ha : ∀ K ∈ A, IsCore D u v K) (hb : ∀ K ∈ B, IsCore D u v K)
    (dis : Disjoint A B) :
    (crossEdges A B).card = ∑ i : I, degree A i*degree B i := by
  classical
  let f (i : I) := (A.filter (i ∈ ·)).product (B.filter (i ∈ ·))
  have eq : univ.biUnion f=crossEdges A B := by
    ext e
    simp only [mem_biUnion,mem_univ,true_and,f,crossEdges,product_eq_sprod,mem_product,mem_filter,
      nonempty_def,mem_inter]
    tauto
  have dd : (↑(univ : Finset I) : Set I).PairwiseDisjoint f := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro e hi hj
    obtain ⟨⟨ka,ik⟩,⟨hb',ih⟩⟩ := mem_product.mp hi |>.imp mem_filter.mp mem_filter.mp
    obtain ⟨⟨_,jk⟩,⟨_,jh⟩⟩ := mem_product.mp hj |>.imp mem_filter.mp mem_filter.mp
    have kh : e.1=e.2 := by
      apply core_eq D u v (ha _ ka) (hb _ hb')
      have ss : {i,j} ⊆ e.1 ∩ e.2 := insert_subset (mem_inter.mpr ⟨ik,ih⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨jk,jh⟩))
      simpa [ne] using card_le_card ss
    exact (disjoint_left.mp dis) ka (kh ▸ hb')
  rw [← eq,card_biUnion dd]
  apply sum_congr rfl
  intro i _
  simp only [f,product_eq_sprod,card_product,degree]

/-- Elementary mixed caps use pair uniqueness and the local site capacities. -/
theorem cross_caps (D : I ↪ F) (u v : I → F) (S : Finset I) :
    (crossEdges (family D u v S 3) (family D u v S 4)).card ≤
      (family D u v S 3).card*(family D u v S 4).card ∧
    (crossEdges (family D u v S 3) (family D u v S 4)).card ≤
      3*(family D u v S 3).card*((S.card-1)/3) ∧
    (crossEdges (family D u v S 3) (family D u v S 4)).card ≤
      4*(family D u v S 4).card*((S.card-1)/2) := by
  classical
  let A := family D u v S 3
  let B := family D u v S 4
  have sa := family_size D u v S 3
  have sb := family_size D u v S 4
  have ca := family_core D u v S 3
  have cb := family_core D u v S 4
  have da (i : I) : degree A i ≤ (S.card-1)/2 := by
    have h := site_degree D u v S A 3 ca sa (family_sub D u v S 3) i
    omega
  have db (i : I) : degree B i ≤ (S.card-1)/3 := by
    have h := site_degree D u v S B 4 cb sb (family_sub D u v S 4) i
    omega
  have anchor := cross_anchor_sum D u v A B ca cb (sizes_disjoint A B 3 4 (by decide) sa sb)
  refine ⟨?_,?_,?_⟩
  · have h := card_le_card (filter_subset (s := A.product B) (p := fun e => (e.1 ∩ e.2).Nonempty))
    simpa only [crossEdges,A,B,product_eq_sprod,card_product] using h
  · rw [anchor]
    have h := sum_le_sum (s := (univ : Finset I)) (fun i _ => Nat.mul_le_mul_left (degree A i) (db i))
    rw [← sum_mul,degree_sum A sa] at h
    exact h
  · rw [anchor]
    have h := sum_le_sum (s := (univ : Finset I)) (fun i _ => Nat.mul_le_mul_right (degree B i) (da i))
    rw [← mul_sum,degree_sum B sb] at h
    nlinarith

/-- Mixed edges partition among the same full planes as homogeneous edges. -/
theorem cross_partition (D : I ↪ F) (u v : I → F)
    (A B : Finset (Finset I))
    (ca : ∀ K ∈ A, IsCore D u v K) (sa : ∀ K ∈ A, K.card=3)
    (cb : ∀ K ∈ B, IsCore D u v K) (sb : ∀ K ∈ B, K.card=4) :
    (∑ S ∈ planes D u v 5, (crossEdges (localCores A S) (localCores B S)).card)=
      (crossEdges A B).card := by
  classical
  have leq (S : Finset I) : crossEdges (localCores A S) (localCores B S)=
      (crossEdges A B).filter fun e => e.1 ∪ e.2 ⊆ S := by
    ext e
    simp only [crossEdges,localCores,mem_filter,product_eq_sprod,mem_product,union_subset_iff]
    tauto
  have one (e : Finset I × Finset I) (he : e ∈ crossEdges A B) :
      ((planes D u v 5).filter fun S => e.1 ∪ e.2 ⊆ S).card=1 := by
    obtain ⟨hp,meet⟩ := mem_filter.mp he
    obtain ⟨ka,hb⟩ := mem_product.mp hp
    have ne : e.1 ≠ e.2 := by intro h; have h1 := sa _ ka; have h2 := sb _ hb; rw [h] at h1; omega
    obtain ⟨S,hs,sub⟩ := core_pair_plane D u v (ca _ ka) (cb _ hb)
      (by rw [sa _ ka]; decide) (by rw [sb _ hb]; decide) ne meet
    have ci : (e.1 ∩ e.2).card=1 := by
      rw [intersection_singleton D u v (ca _ ka) (cb _ hb) ne meet.choose_spec]
      simp
    have cu := card_union_add_card_inter e.1 e.2
    rw [sa _ ka,sb _ hb,ci] at cu
    have big : 5 ≤ S.card := by have := card_le_card sub; omega
    apply card_eq_one.mpr
    refine ⟨S,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hs,big⟩,sub⟩,?_⟩⟩
    intro T ht
    exact plane_eq D u v (mem_filter.mp (mem_filter.mp ht).1).2.1 hs
      (mem_filter.mp ht).2 sub (by omega) (core_union_bad D u v (ca _ ka) (cb _ hb)
        (by rw [sa _ ka]; decide) (by rw [sb _ hb]; decide) ne)
  simp_rw [leq,card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  rw [sum_congr rfl one]
  simp

/-- Identify an exact-size slice of the variable core family. -/
theorem full_slice (D : I ↪ F) (u v : I → F) (S : Finset I) (r : ℕ) (hr : 2 ≤ r) :
    (fullCores D u v S).filter (fun K => K.card=r)=family D u v S r := by
  classical
  ext K
  simp only [fullCores,family,localCores,cores,mem_filter,mem_powerset,mem_powersetCard,
    subset_univ,true_and]
  constructor
  · rintro ⟨⟨sub,hc,_⟩,sz⟩
    exact ⟨⟨sz,hc⟩,sub⟩
  · rintro ⟨⟨sz,hc⟩,sub⟩
    exact ⟨⟨sub,hc,by omega⟩,sz⟩

/-- The exact joint-triple debit when the largest core is at most four. -/
theorem small_joint_identity (D : I ↪ F) (u v : I → F)
    (S : Finset I) (hs : IsPlane D u v S)
    (small : ∀ K, IsCore D u v K → K ⊆ S → K.card ≤ 4) :
    (triples D u v S).card+(family D u v S 3).card+4*(family D u v S 4).card=S.card.choose 3 := by
  classical
  have each (K : Finset I) (hk : K ∈ fullCores D u v S) :
      K.card.choose 3=(if K.card=3 then 1 else 0)+4*(if K.card=4 then 1 else 0) := by
    have hi := small K (mem_filter.mp hk).2.1 (mem_powerset.mp (mem_filter.mp hk).1)
    have lo := (mem_filter.mp hk).2.2
    interval_cases K.card <;> decide
  have hh := sum_congr rfl each
  simp only [sum_add_distrib,← mul_sum,sum_boole,full_slice D u v S 3 (by decide),
    full_slice D u v S 4 (by decide),Nat.cast_id] at hh
  have part := joint_triple_partition D u v S hs
  omega

/-- Retaining the full three- and four-core releases gives the mixed lower charge. -/
theorem mixed_charge_lower (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) (S : Finset I) :
    (triples D u v S).card+((family D u v S 3).card : ℚ)*(S.card-3 : ℕ)/29+
      ((family D u v S 4).card : ℚ)*(S.card-4 : ℕ)/7 ≤ charge D u v S := by
  classical
  let A := family D u v S 3
  let B := family D u v S 4
  have sa := family_size D u v S 3
  have sb := family_size D u v S 4
  have dis : Disjoint A B := sizes_disjoint A B 3 4 (by decide) sa sb
  have sub : A ∪ B ⊆ fullCores D u v S := by
    dsimp [A,B]
    rw [← full_slice D u v S 3 (by decide),← full_slice D u v S 4 (by decide)]
    exact union_subset (filter_subset _ _) (filter_subset _ _)
  have low := sum_le_sum_of_subset_of_nonneg sub
    (fun K _ _ => coreCharge_nonneg (Fintype.card I) S K)
  have ea (K : Finset I) (hk : K ∈ A) : coreCharge (Fintype.card I) S K=(S.card-3 : ℕ)/29 := by
    simp only [coreCharge,sa K hk,hn]
    norm_num [Nat.choose]
  have eb (K : Finset I) (hk : K ∈ B) : coreCharge (Fintype.card I) S K=(S.card-4 : ℕ)/7 := by
    simp only [coreCharge,sb K hk,hn]
    norm_num [Nat.choose]
    ring
  rw [sum_union dis,sum_congr rfl ea,sum_congr rfl eb,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at low
  unfold charge
  dsimp [A,B] at low
  linarith

#print axioms cross_anchor_sum
#print axioms cross_partition
#print axioms small_joint_identity
#print axioms mixed_charge_lower
/-- Cores of all sizes through a site use disjoint remaining sites. -/
theorem variable_site_capacity (D : I ↪ F) (u v : I → F) (S : Finset I)
    (L : Finset (Finset I)) (hc : ∀ K ∈ L, IsCore D u v K)
    (inside : ∀ K ∈ L, K ⊆ S) (i : I) :
    (∑ K ∈ L.filter (i ∈ ·), (K.card-1)) ≤ S.card-1 := by
  classical
  let A := L.filter (i ∈ ·)
  have dis : (↑A : Set (Finset I)).PairwiseDisjoint (fun K => K.erase i) := by
    intro K hk H hh ne
    apply disjoint_left.mpr
    intro j hj hj'
    apply ne
    apply core_eq D u v (hc K (mem_filter.mp hk).1) (hc H (mem_filter.mp hh).1)
    have ss : {i,j} ⊆ K ∩ H := insert_subset
      (mem_inter.mpr ⟨(mem_filter.mp hk).2,(mem_filter.mp hh).2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hj).2,(mem_erase.mp hj').2⟩))
    simpa [(mem_erase.mp hj).1.symm] using card_le_card ss
  have ss : A.biUnion (fun K => K.erase i) ⊆ S.erase i := by
    intro j hj
    obtain ⟨K,hk,hj⟩ := mem_biUnion.mp hj
    exact mem_erase.mpr ⟨(mem_erase.mp hj).1,inside K (mem_filter.mp hk).1 (mem_erase.mp hj).2⟩
  by_cases ii : i ∈ S
  · have cap := card_le_card ss
    rw [card_biUnion dis,card_erase_of_mem ii] at cap
    have each (K : Finset I) (hk : K ∈ A) : (K.erase i).card=K.card-1 :=
      card_erase_of_mem (mem_filter.mp hk).2
    rwa [sum_congr rfl each] at cap
  · have zero : A=∅ := by
      apply filter_eq_empty_iff.mpr
      intro K hk ik
      exact ii (inside K hk ik)
    change (∑ K ∈ A, (K.card-1)) ≤ _
    rw [zero,sum_empty]
    exact Nat.zero_le _

/-- Mixed point capacities with both true full-core sizes. -/
theorem mixed_site_capacity (D : I ↪ F) (u v : I → F) (S : Finset I) (i : I) :
    2*degree (family D u v S 3) i+3*degree (family D u v S 4) i ≤ S.card-1 := by
  classical
  let A := family D u v S 3
  let B := family D u v S 4
  have sa := family_size D u v S 3
  have sb := family_size D u v S 4
  have dis : Disjoint A B := sizes_disjoint A B 3 4 (by decide) sa sb
  have hc : ∀ K ∈ A ∪ B, IsCore D u v K := by
    intro K hk
    rcases mem_union.mp hk with hk | hk
    · exact family_core D u v S 3 K hk
    · exact family_core D u v S 4 K hk
  have sub : ∀ K ∈ A ∪ B, K ⊆ S := by
    intro K hk
    rcases mem_union.mp hk with hk | hk
    · exact family_sub D u v S 3 K hk
    · exact family_sub D u v S 4 K hk
  have h := variable_site_capacity D u v S (A ∪ B) hc sub i
  rw [filter_union,sum_union (dis.mono (filter_subset _ _) (filter_subset _ _))] at h
  rw [sum_uniform _ 3 (fun K hk => sa K (mem_filter.mp hk).1) (fun r => r-1),
    sum_uniform _ 4 (fun K hk => sb K (mem_filter.mp hk).1) (fun r => r-1)] at h
  exact h

/-- The joint-triple debit and pair capacity of both sizes, without a maximum-line assumption. -/
theorem mixed_resources (D : I ↪ F) (u v : I → F) (S : Finset I) (hs : IsPlane D u v S) :
    3*(family D u v S 3).card+6*(family D u v S 4).card ≤ S.card.choose 2 ∧
    (triples D u v S).card+(family D u v S 3).card+4*(family D u v S 4).card ≤ S.card.choose 3 := by
  classical
  let A := family D u v S 3
  let B := family D u v S 4
  have sa := family_size D u v S 3
  have sb := family_size D u v S 4
  have dis : Disjoint A B := sizes_disjoint A B 3 4 (by decide) sa sb
  have sub : A ∪ B ⊆ fullCores D u v S := by
    dsimp [A,B]
    rw [← full_slice D u v S 3 (by decide),← full_slice D u v S 4 (by decide)]
    exact union_subset (filter_subset _ _) (filter_subset _ _)
  have hc : ∀ K ∈ A ∪ B, IsCore D u v K := fun K hk => (mem_filter.mp (sub hk)).2.1
  have inside : ∀ K ∈ A ∪ B, K ⊆ S := fun K hk => mem_powerset.mp (mem_filter.mp (sub hk)).1
  have pp := variable_pair_resource D u v S (A ∪ B) hc inside
  rw [sum_union dis,sum_uniform A 3 sa (fun r => r.choose 2),
    sum_uniform B 4 sb (fun r => r.choose 2)] at pp
  norm_num [Nat.choose] at pp
  have tt := sum_le_sum_of_subset sub (f := fun K => K.card.choose 3)
  rw [sum_union dis,sum_uniform A 3 sa (fun r => r.choose 3),
    sum_uniform B 4 sb (fun r => r.choose 3)] at tt
  norm_num [Nat.choose] at tt
  have part := joint_triple_partition D u v S hs
  dsimp [A,B] at pp tt
  exact ⟨pp,by omega⟩

#print axioms mixed_site_capacity
#print axioms mixed_resources
end ProximityGap.AffineMixedTransfer07h
