/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineFullPlanes

/-! # Counting anchored triangles of intersecting full cores -/
set_option autoImplicit false
namespace ProximityGap.AffineCoreTriangleCharge
open Finset AffineCoreExclusion AffineFullPlanes
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- The received-site intersection graph, with both orientations. -/
def edges (L : Finset (Finset I)) : Finset (Finset I × Finset I) :=
  (L.product L).filter fun e => e.1 ≠ e.2 ∧ (e.1 ∩ e.2).Nonempty

theorem edges_card (L : Finset (Finset I)) :
    (edges L).card = ∑ K ∈ L, (neighbors L K).card := by
  simp only [edges,neighbors,card_filter]
  rw [product_eq_sprod]
  exact sum_product L L _

/-- The intersection of distinct full cores is exactly their received anchor. -/
theorem intersection_singleton (D : I ↪ F) (u v : I → F) {K H : Finset I}
    (hk : IsCore D u v K) (hh : IsCore D u v H) (ne : K ≠ H)
    {a : I} (ha : a ∈ K ∩ H) : K ∩ H = {a} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨ha,fun i hi => ?_⟩
  by_contra ia
  apply ne
  apply core_eq D u v hk hh
  have sub : {i,a} ⊆ K ∩ H := insert_subset hi (singleton_subset_iff.mpr ha)
  simpa [ia] using card_le_card sub

/-- A triangle drawn across two distinct core lines cannot be joint. -/
theorem cross_triangle (D : I ↪ F) (u v : I → F) {K H : Finset I}
    (hk : IsCore D u v K) (hh : IsCore D u v H) (ne : K ≠ H)
    {a p q : I} (ha : a ∈ K ∩ H) (hp : p ∈ K.erase a) (hq : q ∈ H.erase a) :
    ¬Joint D u v {a,p,q} := by
  intro joint
  obtain ⟨M,hm,sub⟩ := (joint_iff_core D u v _).mp joint
  have ap : a ≠ p := (mem_erase.mp hp).1.symm
  have aq : a ≠ q := (mem_erase.mp hq).1.symm
  have ksub : {a,p} ⊆ K ∩ M := by
    apply insert_subset
    · exact mem_inter.mpr ⟨(mem_inter.mp ha).1,sub (by simp)⟩
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hp).2,sub (by simp)⟩)
  have hsub : {a,q} ⊆ H ∩ M := by
    apply insert_subset
    · exact mem_inter.mpr ⟨(mem_inter.mp ha).2,sub (by simp)⟩
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hq).2,sub (by simp)⟩)
  have km := core_eq D u v hk hm (by simpa [ap] using card_le_card ksub)
  have hm' := core_eq D u v hh hm (by simpa [aq] using card_le_card hsub)
  exact ne (km.trans hm'.symm)

/-- Every ordered edge of r-site full cores supplies (r-1)^2 anchored
triangles. Each nonjoint triple carries at most six ordered anchors. -/
theorem triangle_charge [Nonempty I] (D : I ↪ F) (u v : I → F)
    (S : Finset I) (L : Finset (Finset I)) (r : ℕ)
    (cores : ∀ K ∈ L, IsCore D u v K) (sizes : ∀ K ∈ L, K.card=r)
    (inside : ∀ K ∈ L, K ⊆ S) :
    (r-1)^2 * (edges L).card ≤ 6 * (triples D u v S).card := by
  classical
  have anchor (e : Finset I × Finset I) (he : e ∈ edges L) : ∃ a, a ∈ e.1 ∩ e.2 :=
    (mem_filter.mp he).2.2
  choose! a ha using anchor
  let src := (edges L).sigma fun e => (e.1.erase (a e)).product (e.2.erase (a e))
  let dst := (triples D u v S).sigma fun T => T.offDiag
  let out (x : (e : Finset I × Finset I) × (I × I)) : (T : Finset I) × (I × I) :=
    ⟨{a x.1,x.2.1,x.2.2},(a x.1,x.2.1)⟩
  have data (x : (e : Finset I × Finset I) × (I × I)) (hx : x ∈ src) :
      x.1.1 ∈ L ∧ x.1.2 ∈ L ∧ x.1.1 ≠ x.1.2 ∧
      a x.1 ∈ x.1.1 ∩ x.1.2 ∧ x.2.1 ∈ x.1.1.erase (a x.1) ∧
      x.2.2 ∈ x.1.2.erase (a x.1) := by
    obtain ⟨he,hp,hq⟩ := mem_sigma.mp hx |>.imp_right mem_product.mp
    obtain ⟨hL,ne,_⟩ := mem_filter.mp he
    exact ⟨(mem_product.mp hL).1,(mem_product.mp hL).2,ne,ha x.1 he,hp,hq⟩
  have distinct (x : (e : Finset I × Finset I) × (I × I)) (hx : x ∈ src) :
      a x.1 ≠ x.2.1 ∧ a x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2 := by
    obtain ⟨hk,hh,ne,aa,hp,hq⟩ := data x hx
    refine ⟨(mem_erase.mp hp).1.symm,(mem_erase.mp hq).1.symm,?_⟩
    intro eq
    have hi : x.2.1 ∈ x.1.1 ∩ x.1.2 :=
      mem_inter.mpr ⟨(mem_erase.mp hp).2,eq ▸ (mem_erase.mp hq).2⟩
    rw [intersection_singleton D u v (cores _ hk) (cores _ hh) ne aa] at hi
    exact (mem_erase.mp hp).1 (mem_singleton.mp hi)
  have memout (x : (e : Finset I × Finset I) × (I × I)) (hx : x ∈ src) : out x ∈ dst := by
    obtain ⟨hk,hh,ne,aa,hp,hq⟩ := data x hx
    obtain ⟨ap,aq,pq⟩ := distinct x hx
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,
      cross_triangle D u v (cores _ hk) (cores _ hh) ne aa hp hq⟩,?_⟩
    · apply insert_subset (inside _ hk (mem_inter.mp aa).1)
      apply insert_subset (inside _ hk (mem_erase.mp hp).2)
      exact singleton_subset_iff.mpr (inside _ hh (mem_erase.mp hq).2)
    · simp [out,ap,aq,pq]
    · exact mem_offDiag.mpr ⟨by simp [out],by simp [out],ap⟩
  have inj : Set.InjOn out (↑src : Set ((e : Finset I × Finset I) × (I × I))) := by
    intro x hx y hy eq
    have pair : (a x.1,x.2.1)=(a y.1,y.2.1) := congrArg (fun z => z.2) eq
    have aa : a x.1=a y.1 := congrArg Prod.fst pair
    have pp : x.2.1=y.2.1 := congrArg Prod.snd pair
    have tt : ({a x.1,x.2.1,x.2.2} : Finset I)={a y.1,y.2.1,y.2.2} := congrArg Sigma.fst eq
    have qq : x.2.2=y.2.2 := by
      have mem : x.2.2 ∈ ({a y.1,y.2.1,y.2.2} : Finset I) := tt ▸ (by simp)
      have ds := distinct x hx
      simpa only [mem_insert,mem_singleton,← aa,← pp,
        (Ne.symm ds.2.1), (Ne.symm ds.2.2),false_or] using mem
    obtain ⟨xk,xh,xne,xa,xp,xq⟩ := data x hx
    obtain ⟨yk,yh,yne,ya,yp,yq⟩ := data y hy
    have ke : x.1.1=y.1.1 := by
      apply core_eq D u v (cores _ xk) (cores _ yk)
      have sub : {a x.1,x.2.1} ⊆ x.1.1 ∩ y.1.1 := by
        apply insert_subset (mem_inter.mpr ⟨(mem_inter.mp xa).1,by simpa only [aa] using (mem_inter.mp ya).1⟩)
        exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp xp).2,by simpa only [pp] using (mem_erase.mp yp).2⟩)
      simpa [(distinct x hx).1] using card_le_card sub
    have he : x.1.2=y.1.2 := by
      apply core_eq D u v (cores _ xh) (cores _ yh)
      have sub : {a x.1,x.2.2} ⊆ x.1.2 ∩ y.1.2 := by
        apply insert_subset (mem_inter.mpr ⟨(mem_inter.mp xa).2,by simpa only [aa] using (mem_inter.mp ya).2⟩)
        exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp xq).2,by simpa only [qq] using (mem_erase.mp yq).2⟩)
      simpa [(distinct x hx).2.1] using card_le_card sub
    exact Sigma.ext (Prod.ext ke he) (heq_of_eq (Prod.ext pp qq))
  have cap := card_le_card_of_injOn out memout inj
  have src_count : src.card = (r-1)^2 * (edges L).card := by
    rw [card_sigma]
    have each (e : Finset I × Finset I) (he : e ∈ edges L) :
        ((e.1.erase (a e)).product (e.2.erase (a e))).card=(r-1)^2 := by
      have hL := mem_product.mp (mem_filter.mp he).1
      rw [product_eq_sprod,card_product,card_erase_of_mem (mem_inter.mp (ha e he)).1,
        card_erase_of_mem (mem_inter.mp (ha e he)).2,sizes _ hL.1,sizes _ hL.2,pow_two]
    rw [sum_congr rfl each]
    simp [Nat.mul_comm]
  have dst_count : dst.card = 6 * (triples D u v S).card := by
    rw [card_sigma]
    have each (T : Finset I) (hT : T ∈ triples D u v S) : T.offDiag.card=6 := by
      have sz := (mem_powersetCard.mp (mem_filter.mp hT).1).2
      rw [offDiag_card,sz]
    rw [sum_congr rfl each]
    simp [Nat.mul_comm]
  rwa [src_count,dst_count] at cap

/-- A joint triple in the union of two full cores is wholly in one core. -/
theorem joint_union_triple (D : I ↪ F) (u v : I → F) {K H T : Finset I}
    (hk : IsCore D u v K) (hh : IsCore D u v H) (ct : T.card=3)
    (sub : T ⊆ K ∪ H) (joint : Joint D u v T) : T ⊆ K ∨ T ⊆ H := by
  obtain ⟨M,hm,tm⟩ := (joint_iff_core D u v T).mp joint
  have eq : T=(T ∩ K) ∪ (T ∩ H) := by
    rw [← inter_union_distrib_left,inter_eq_left.mpr sub]
  have co := card_union_le (T ∩ K) (T ∩ H)
  rw [← eq,ct] at co
  have either : 2 ≤ (T ∩ K).card ∨ 2 ≤ (T ∩ H).card := by omega
  rcases either with left | right
  · left
    have le := card_le_card (inter_subset_inter tm (Subset.refl K))
    have mk := core_eq D u v hm hk (left.trans le)
    exact mk ▸ tm
  · right
    have le := card_le_card (inter_subset_inter tm (Subset.refl H))
    have mh := core_eq D u v hm hh (right.trans le)
    exact mh ▸ tm

/-- The two-core union contains its exact elementary supply of nonjoint triples. -/
theorem core_pair_density (D : I ↪ F) (u v : I → F) {K H S : Finset I} {r : ℕ}
    (hk : IsCore D u v K) (hh : IsCore D u v H) (ne : K ≠ H)
    (meet : (K ∩ H).Nonempty) (ck : K.card=r) (ch : H.card=r)
    (sub : K ∪ H ⊆ S) :
    (2*r-1).choose 3 ≤ (triples D u v S).card+2*r.choose 3 := by
  classical
  obtain ⟨a,ha⟩ := meet
  have ci : (K ∩ H).card=1 := by rw [intersection_singleton D u v hk hh ne ha]; simp
  have cu := card_union_add_card_inter K H
  rw [ck,ch,ci] at cu
  have cs : (K ∪ H).card=2*r-1 := by omega
  let Q := (K ∪ H).powersetCard 3
  let used := K.powersetCard 3 ∪ H.powersetCard 3
  have ud : Disjoint (K.powersetCard 3) (H.powersetCard 3) := by
    apply disjoint_left.mpr
    intro T ht ht'
    have st := subset_inter (mem_powersetCard.mp ht).1 (mem_powersetCard.mp ht').1
    have le := card_le_card st
    rw [(mem_powersetCard.mp ht).2,ci] at le
    omega
  have uc : used.card=2*r.choose 3 := by
    rw [card_union_of_disjoint ud,card_powersetCard,card_powersetCard,ck,ch]
    omega
  have us : used ⊆ Q := by
    intro T ht
    rcases mem_union.mp ht with h | h
    · exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp h).1.trans subset_union_left,
        (mem_powersetCard.mp h).2⟩
    · exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp h).1.trans subset_union_right,
        (mem_powersetCard.mp h).2⟩
  have ts : Q \ used ⊆ triples D u v S := by
    intro T ht
    obtain ⟨hq,hu⟩ := mem_sdiff.mp ht
    obtain ⟨tq,ct⟩ := mem_powersetCard.mp hq
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨tq.trans sub,ct⟩,fun joint => ?_⟩
    rcases joint_union_triple D u v hk hh ct tq joint with tk | th
    · exact hu (mem_union_left _ (mem_powersetCard.mpr ⟨tk,ct⟩))
    · exact hu (mem_union_right _ (mem_powersetCard.mpr ⟨th,ct⟩))
  have cap := card_le_card ts
  have part := card_sdiff_add_card_eq_card us
  rw [uc,show Q.card=(2*r-1).choose 3 by rw [card_powersetCard,cs]] at part
  omega

#print axioms triangle_charge
#print axioms core_pair_density
end ProximityGap.AffineCoreTriangleCharge
