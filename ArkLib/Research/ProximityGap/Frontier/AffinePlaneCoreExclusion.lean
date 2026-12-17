/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffinePlanePartition

/-! # Core exclusion for all geometric planes, including the vertical chart -/
set_option autoImplicit false
namespace ProximityGap.AffinePlaneCoreExclusion
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge AffinePlanePartition
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- A full core and one exterior site determine their plane. -/
theorem exterior_plane_pin (D : I ↪ F) (u v : I → F) {K : Finset I}
    (hk : IsCore D u v K) (ck : 2 ≤ K.card) {S T : Finset I}
    (hs : IsPlane D u v S) (ht : IsPlane D u v T) (ks : K ⊆ S) (kt : K ⊆ T)
    {i : I} (off : i ∉ K) (is : i ∈ S) (it : i ∈ T) : S=T := by
  apply plane_eq D u v hs ht (insert_subset is ks) (insert_subset it kt)
    (ck.trans (card_le_card (subset_insert i K)))
  intro joint
  obtain ⟨M,hm,sub⟩ := (joint_iff_core D u v (insert i K)).mp joint
  have km : K ⊆ M := (subset_insert i K).trans sub
  have eq := core_eq D u v hk hm (by rw [inter_eq_left.mpr km]; exact ck)
  exact off (eq.symm ▸ sub (mem_insert_self ..))

theorem neighbor_excluded_plane (D : I ↪ F) (u v : I → F) {K H : Finset I} {r : ℕ}
    (hr : 3 ≤ r) (hK : IsCore D u v K) (hH : IsCore D u v H)
    (sizeK : K.card = r) (sizeH : H.card = r) (ne : K ≠ H)
    (meet : (K ∩ H).Nonempty) {S : Finset I}
    (hf : IsPlane D u v S) (sub : K ⊆ S)
    (size : (S).card = r+1) {i : I}
    (hi : i ∈ S) (off : i ∉ K) : i ∉ H := by
  intro ih
  obtain ⟨j,hj⟩ := meet
  have ji : j ≠ i := fun eq => off (eq ▸ (mem_inter.mp hj).1)
  have two : 2 ≤ (H ∩ S).card := by
    have ss : {j,i} ⊆ H ∩ S := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hh
      · exact mem_inter.mpr ⟨(mem_inter.mp hj).2, sub (mem_inter.mp hj).1⟩
      · have : x=i := mem_singleton.mp hh
        subst x
        exact mem_inter.mpr ⟨ih,hi⟩
    simpa [ji] using card_le_card ss
  have hs := core_subset_plane D u v hH hf two
  have inter : (K ∩ H).card ≤ 1 := by
    by_contra! h
    exact ne (core_eq D u v hK hH (by omega))
  have bound := card_le_card (union_subset sub hs)
  have union := card_union_add_card_inter K H
  rw [sizeK,sizeH] at union
  rw [size] at bound
  omega

theorem exceptional_capacity_planes (D : I ↪ F) (u v : I → F) {K : Finset I} {r : ℕ}
    (hr : 3 ≤ r) (hK : IsCore D u v K) (sizeK : K.card = r)
    (L : Finset (Finset I))
    (cores : ∀ H ∈ L, IsCore D u v H ∧ H.card = r ∧ K ≠ H ∧ (K ∩ H).Nonempty)
    (Z : Finset (Finset I))
    (witness : ∀ S ∈ Z, IsPlane D u v S ∧ K ⊆ S ∧ S.card = r+1) :
    r * Z.card + (r-1) * L.card ≤ r * (Fintype.card I-r) := by
  classical
  have extras (z : Z) : ∃ i, i ∈ z.val ∧ i ∉ K := by
    by_contra! none
    have c := card_le_card none
    rw [(witness z.val z.property).2.2,sizeK] at c
    omega
  choose x hx using extras
  let X : Finset I := univ.image x
  have xinj : Function.Injective x := by
    intro z w eq
    apply Subtype.ext
    exact exterior_plane_pin D u v hK (by omega)
      (witness z.val z.property).1 (witness w.val w.property).1
      (witness z.val z.property).2.1 (witness w.val w.property).2.1
      (hx z).2 (hx z).1 (eq ▸ (hx w).1)
  have cardX : X.card = Z.card := by
    dsimp only [X]
    rw [card_image_of_injective _ xinj,card_univ,Fintype.card_coe]
  have dis : Disjoint K X := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨z,_,rfl⟩ := mem_image.mp hj
    exact (hx z).2 hi
  let A := univ \ (K ∪ X)
  have cardA : A.card = Fintype.card I-r-Z.card := by
    dsimp only [A]
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint dis,
      card_univ,sizeK,cardX]
    omega
  have total : r + Z.card ≤ Fintype.card I := by
    have h := card_le_card (subset_univ (K ∪ X))
    simpa only [card_union_of_disjoint dis,sizeK,cardX,card_univ] using h
  have anchor (H : L) : ∃ i, i ∈ K ∧ i ∈ H.val := by
    obtain ⟨i,hi⟩ := (cores H.val H.property).2.2.2
    exact ⟨i,(mem_inter.mp hi).1,(mem_inter.mp hi).2⟩
  choose a ha using anchor
  have single (H : L) : (H.val ∩ K).card = 1 := by
    have positive := card_pos.mpr (cores H.val H.property).2.2.2
    have upper : (K ∩ H.val).card ≤ 1 := by
      by_contra! more
      exact (cores H.val H.property).2.2.1
        (core_eq D u v hK (cores H.val H.property).1 (by omega))
    rw [inter_comm]
    omega
  have remain (H : L) : (A.filter fun i => i ∈ H.val).card = r-1 := by
    have seteq : A.filter (fun i => i ∈ H.val) = H.val \ K := by
      ext i
      simp only [mem_filter,mem_sdiff,A,mem_univ,true_and,mem_union]
      constructor
      · tauto
      · rintro ⟨hi,hik⟩
        have nix : i ∉ X := by
          intro hix
          obtain ⟨z,_,rfl⟩ := mem_image.mp hix
          exact neighbor_excluded_plane D u v hr hK (cores H.val H.property).1 sizeK
            (cores H.val H.property).2.1 (cores H.val H.property).2.2.1
            (cores H.val H.property).2.2.2 (witness z.val z.property).1
            (witness z.val z.property).2.1 (witness z.val z.property).2.2
            (hx z).1 (hx z).2 hi
        exact ⟨by tauto,hi⟩
    rw [seteq,card_sdiff, (cores H.val H.property).2.1,inter_comm K H.val,single H]
  have per_site (i : I) (hi : i ∈ A) :
      ((univ : Finset L).filter fun H => i ∈ H.val).card ≤ r := by
    rw [← sizeK]
    apply card_le_card_of_injOn (f := a)
    · intro H _
      exact (ha H).1
    · intro H hH G hG eq
      apply Subtype.ext
      apply core_eq D u v (cores H.val H.property).1 (cores G.val G.property).1
      have ia : i ≠ a H := by
        intro e
        apply (mem_sdiff.mp hi).2
        exact mem_union_left _ (e ▸ (ha H).1)
      have ss : {i,a H} ⊆ H.val ∩ G.val := by
        intro j hj
        rcases mem_insert.mp hj with rfl | hh
        · exact mem_inter.mpr ⟨(mem_filter.mp hH).2,(mem_filter.mp hG).2⟩
        · have je := mem_singleton.mp hh
          subst j
          exact mem_inter.mpr ⟨(ha H).2,eq ▸ (ha G).2⟩
      simpa [ia] using card_le_card ss
  have count : (r-1)*L.card ≤ r*A.card := by
    calc
      _ = ∑ H : L, (A.filter fun i => i ∈ H.val).card := by
        simp only [remain,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
      _ = ∑ i ∈ A, ((univ : Finset L).filter fun H => i ∈ H.val).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ ∑ _i ∈ A, r := sum_le_sum per_site
      _ = _ := by simp [Nat.mul_comm]
  rw [cardA] at count
  have split : r * (Fintype.card I-r) = r * (Fintype.card I-r-Z.card) + r*Z.card := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

#print axioms neighbor_excluded_plane
#print axioms exceptional_capacity_planes
end ProximityGap.AffinePlaneCoreExclusion
